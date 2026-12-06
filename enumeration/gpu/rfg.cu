// rfg: GPU prime counter for F(p), p prime: ratio first-gap prefixes plus the peak-ratio rule. Produced F(197), F(199).
// Computes, per prime p: F(p) = sum_w hist[w] (p-1)/w exactly (every bin must be integral), the number of canonical atoms
// and the node count. The canonical set is the peak-ratio set E = {T : 1 in W(T)} (winners among the labels of maximal
// multiplicity), different from the ratio rule of zsg; agreement with values.csv is therefore an independent check.
// Relies on: PROOFS.md Lemmas 2, 3 (zero-sum-free DFS), Lemma 20 (peak-ratio rule with first-gap split, R1-R6), Lemma 21
// (prefix DP and job roots, R7/R7', R8, R9), Lemma 22 (candidate filters P1/P2, P1', Q0/Q1), Lemma 23 (Z1, T1) and
// Lemma 24 (value-preserving rewrites W1-W8; source comments tagged "rewrite:"). In comments, R1-R9 refer to Lemmas 20-21.
// Structure: host prefix DP and job list (rfg_host.inc), GPU warp DFS over tails (kern3, as in zsg), per-lane tail-key
// cache, hash join on the host; every overflow or inconsistency dies with FATAL and prints no value.
//
// Usage: rfg P | rfg LO HI      (primes only; other m are skipped)
// Output per prime: m=P F=... canon=... nodes=... t=...s rule=peak-ratio gpu=...s prep=...s W=... (+ prep statistics)
// Build (production flags): nvcc -O3 -std=c++17 -arch=sm_87 -DRFG -DMINB=5 -o rfg rfg.cu   (sm_120 on the RTX 5070 Ti)
// Env: RFG_RT=1 / RFG_PT=1 per-round and prep timings; RFG_HOST=1 host DFS only; RFG_DETAIL=1 per-(k,|U|,w) histogram.
#ifndef DEADEND
#define DEADEND 1
#endif
#ifndef DE_K
#define DE_K 3
#endif
#ifndef OVSP
#define OVSP
#endif
#ifndef PGATHER
#define PGATHER
#endif
#ifndef TAILDUMP
#define TAILDUMP
#endif
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <chrono>
#include <algorithm>
#include <cuda_runtime.h>

typedef unsigned __int128 u128;
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { fprintf(stderr, "CUDA %s at %s:%d\n", cudaGetErrorString(e_), __FILE__, __LINE__); exit(2); } } while (0)

static const int NMAX = 64;
#ifndef DEPTHV
#define DEPTHV 40
#endif
static const int DEPTH = DEPTHV;
#ifndef TPB
#define TPB 128
#endif

template <int W> struct Bs {
    uint64_t w[W];
    __host__ __device__ __forceinline__ void zero() { for (int i = 0; i < W; i++) w[i] = 0; }
    // register-friendly: no runtime-indexed array access (which would force the struct into local memory)
    __host__ __device__ __forceinline__ bool has(int i) const {
        // rewrite: binary-tree word select (ceil(log2 W) levels of selects instead of W compares + W selects);
        // q >= W (or i < 0, q huge) returns 0 as before
        const unsigned q = (unsigned)i >> 6; uint64_t v[W];
#pragma unroll
        for (int j = 0; j < W; j++) v[j] = w[j];
#pragma unroll
        for (int st = 1; st < W; st <<= 1) {
            const bool on = q & st;
#pragma unroll
            for (int j = 0; j + st < W; j += 2 * st) v[j] = on ? v[j + st] : v[j];
        }
        return (q < (unsigned)W) & (unsigned)((v[0] >> (i & 63)) & 1);
    }
    __host__ __device__ __forceinline__ void set(int i) {
        const int q = i >> 6; const uint64_t b = 1ull << (i & 63);
#pragma unroll
        for (int j = 0; j < W; j++) w[j] |= (j == q) ? b : 0ull;
    }
    __host__ __device__ __forceinline__ void clr(int i) {
        const int q = i >> 6; const uint64_t b = 1ull << (i & 63);
#pragma unroll
        for (int j = 0; j < W; j++) w[j] &= (j == q) ? ~b : ~0ull;
    }
    __host__ __device__ __forceinline__ bool meets(const Bs& o) const { uint64_t a = 0; for (int i = 0; i < W; i++) a |= w[i] & o.w[i]; return a != 0; }
    __host__ __device__ __forceinline__ bool empty() const { uint64_t a = 0; for (int i = 0; i < W; i++) a |= w[i]; return a == 0; }
};

// Helpers. shlc(a, s) = a << s for s < 64, 0 for s >= 64 (PTX shl.b64 clamps the amount; s is unsigned).
__host__ __device__ __forceinline__ uint64_t shlc(uint64_t a, unsigned s) {
#ifdef __CUDA_ARCH__
    uint64_t r; asm("shl.b64 %0, %1, %2;" : "=l"(r) : "l"(a), "r"(s)); return r;
#else
    return s >= 64 ? 0ull : a << s;
#endif
}
// {x : x >= lo} restricted to word i (lo may be < 0 or > 64W)
__host__ __device__ __forceinline__ uint64_t gemask(int lo, int i) { const int d = lo - i * 64; return shlc(~0ull, (unsigned)(d < 0 ? 0 : d)); }
// word q of a (0 <= q < W), binary-tree select
template <int W> __host__ __device__ __forceinline__ uint64_t wpick(const uint64_t (&w)[W], unsigned q) {
    uint64_t v[W];
#pragma unroll
    for (int j = 0; j < W; j++) v[j] = w[j];
#pragma unroll
    for (int st = 1; st < W; st <<= 1) {
        const bool on = q & st;
#pragma unroll
        for (int j = 0; j + st < W; j += 2 * st) v[j] = on ? v[j + st] : v[j];
    }
    return v[0];
}
// TOP32 (lemma T1): for W = 4 and m <= 224 every set lies in [0, 224), so bits 224..255 (the high half of word 3)
// are 0. TR() clears them on values loaded from memory: an identity on valid data that lets the compiler drop the
// work on that half (the same instructions at 139 as at 197/199: TR is data-independent). The host dies if W = 4, m > 224.
#define TOP32 1
template <int W> __host__ __device__ __forceinline__ Bs<W> TR(const Bs<W>& b) {
    Bs<W> o = b;
    if (TOP32 && W == 4) o.w[W - 1] &= 0xffffffffull;
    return o;
}
// {x - s mod m : x in a}
template <int W> __host__ __device__ __forceinline__ uint64_t wsel(const Bs<W>& a, int k) { // a.w[k] or 0 if out of range
    uint64_t v = 0;
#pragma unroll
    for (int j = 0; j < W; j++) v = (j == k) ? a.w[j] : v;
    return v;
}
// barrel shifter: word moves in log2(W) conditional stages with constant indices, then one bit funnel
template <int W> __host__ __device__ __forceinline__ void shr_b(uint64_t (&v)[W], int s) {
    const int q = s >> 6, r = s & 63;
#pragma unroll
    for (int st = 1; st < W; st <<= 1) {
        const bool on = q & st;
#pragma unroll
        for (int i = 0; i < W; i++) { uint64_t src = (i + st < W) ? v[i + st] : 0ull; v[i] = on ? src : v[i]; }
    }
    if (q >= W) {
#pragma unroll
        for (int i = 0; i < W; i++) v[i] = 0;
    }
    if (r) {
#pragma unroll
        for (int i = 0; i < W; i++) { uint64_t nx = (i + 1 < W) ? v[i + 1] : 0ull; v[i] = (v[i] >> r) | (nx << (64 - r)); }
    }
}
template <int W> __host__ __device__ __forceinline__ void shl_b(uint64_t (&v)[W], int s) {
    const int q = s >> 6, r = s & 63;
#pragma unroll
    for (int st = 1; st < W; st <<= 1) {
        const bool on = q & st;
#pragma unroll
        for (int i = W - 1; i >= 0; i--) { uint64_t src = (i - st >= 0) ? v[i - st] : 0ull; v[i] = on ? src : v[i]; }
    }
    if (q >= W) {
#pragma unroll
        for (int i = 0; i < W; i++) v[i] = 0;
    }
    if (r) {
#pragma unroll
        for (int i = W - 1; i >= 0; i--) { uint64_t pv = (i - 1 >= 0) ? v[i - 1] : 0ull; v[i] = (v[i] << r) | (pv >> (64 - r)); }
    }
}
// rewrite: barrel on 2W 32-bit words, then one funnel shift per 32-bit word (shift 0 needs no branch).
// Needs 0 <= s <= m - 1 and m < 64W (prime m), so both word shifts s >> 5 and (m - s) >> 5 are <= 2W - 1 and the stages
// st = 1, 2, 4 (< 2W) cover them. rot_down is called with s = b in [1, m-1].
__host__ __device__ __forceinline__ uint32_t fsr32(uint32_t lo, uint32_t hi, int r) {
#ifdef __CUDA_ARCH__
    return __funnelshift_r(lo, hi, r);
#else
    return (uint32_t)((((uint64_t)hi << 32) | lo) >> (r & 31));
#endif
}
__host__ __device__ __forceinline__ uint32_t fsl32(uint32_t lo, uint32_t hi, int r) {
#ifdef __CUDA_ARCH__
    return __funnelshift_l(lo, hi, r);
#else
    return (uint32_t)(((((uint64_t)hi << 32) | lo) << (r & 31)) >> 32);
#endif
}
template <int W> __host__ __device__ __forceinline__ Bs<W> rot_down(const Bs<W>& a, int s, int m, const Bs<W>& mask_) {
    constexpr int N = 2 * W; const Bs<W> mask = TR(mask_);
    uint32_t x[N], y[N];
#pragma unroll
    for (int i = 0; i < W; i++) { x[2 * i] = y[2 * i] = (uint32_t)a.w[i]; x[2 * i + 1] = y[2 * i + 1] = (uint32_t)(a.w[i] >> 32); }
    const int t = m - s, qx = s >> 5, rx = s & 31, qy = t >> 5, ry = t & 31;
#pragma unroll
    for (int st = 1; st < N; st <<= 1) {
        const bool ox = qx & st, oy = qy & st;
#pragma unroll
        for (int i = 0; i < N; i++) { const uint32_t src = (i + st < N) ? x[i + st] : 0u; x[i] = ox ? src : x[i]; }
#pragma unroll
        for (int i = N - 1; i >= 0; i--) { const uint32_t src = (i - st >= 0) ? y[i - st] : 0u; y[i] = oy ? src : y[i]; }
    }
#pragma unroll
    for (int i = 0; i < N; i++) x[i] = fsr32(x[i], (i + 1 < N) ? x[i + 1] : 0u, rx);
#pragma unroll
    for (int i = N - 1; i >= 0; i--) y[i] = fsl32((i - 1 >= 0) ? y[i - 1] : 0u, y[i], ry);
    Bs<W> o;
#pragma unroll
    for (int i = 0; i < W; i++) o.w[i] = ((((uint64_t)(x[2 * i + 1] | y[2 * i + 1])) << 32) | (x[2 * i] | y[2 * i])) & mask.w[i];
    return o;
}

template <int W> struct Nd {
    Bs<W> n, ustar, forb;   // supp unused; forb = OK-fail mask of the current peak set (lemma Q1)
    uint16_t sigma, last, mlast, k, r, len; uint8_t root, pad;
};

template <int W> struct RJob; template <int W> struct HSlot;
template <int W> struct Ctx {
    int m, d, ratio;
    const RJob<W>* jobs; const Bs<W>* qq; const Bs<W>* ilt; const uint8_t* inv8; HSlot<W>* ht; unsigned int hmask; unsigned int minv; const unsigned long long* zt;
    Bs<W> mask, allowed, cls, inz;
    const Bs<W>* q;       // q[r*m + x]
    const uint16_t* comp; // comp[r*m + x]
};

#ifdef __CUDA_ARCH__
#define CLZ(x) __clzll((long long)(x))
#define __CLZ32(x) __clz((int)(x))
#else
#define CLZ(x) __builtin_clzll(x)
#define __CLZ32(x) __builtin_clz(x)
#endif
#ifdef __CUDA_ARCH__
#define POPC(x) __popcll(x)
#define CTZ(x) (__ffsll((long long)(x)) - 1)
#define CTZ32(x) (__ffs((int)(x)) - 1)
#else
#define POPC(x) __builtin_popcountll(x)
#define CTZ(x) __builtin_ctzll(x)
#define CTZ32(x) __builtin_ctz(x)
#endif

// ---------------- rfg: first-gap prefixes + peak-ratio rule (PROOFS.md R1-R7) ----------------
// One DFS root per (prefix mass u, job (k, a)): every lane of a warp does the same fixed work per child (no job loop).
// Node fields reused: n = forbidden labels (0 and -subset sums), ustar = T (tail labels at mult k), k = e(T, a) internal,
// r = job index, last/mlast/sigma as in zsg; supp/forb unused.
template <int W> struct RJob { int k, a, u, pad; unsigned long long pc0; Bs<W> cbad, R; };
template <int W> struct HSlot { unsigned int st, job, e, pad; unsigned long long key[W]; unsigned long long cnt; };
template <int W> struct HC { Bs<W> key; unsigned int job, ek; unsigned long long cnt; };   // rewrite: per-lane tail-key cache
#define HC_BYTES(W) ((size_t)WPB * 32 * sizeof(HC<W>))
template <int W> __host__ __device__ __forceinline__ int lowbitB(const Bs<W>& b) {
    unsigned nz = 0;
#pragma unroll
    for (int i = 0; i < W; i++) nz |= (b.w[i] != 0 ? 1u : 0u) << i;
    const int q = CTZ32(nz | (1u << W));   // = W iff b is empty
    const uint64_t v = wpick<W>(b.w, (unsigned)q);
    return q < W ? q * 64 + CTZ(v) : -1;   // the loop below is the I_NOSEL path (dead code after this return)
    int r = -1;
#pragma unroll
    for (int i = W - 1; i >= 0; i--) if (b.w[i]) r = i * 64 + CTZ(b.w[i]);
    return r;
}
template <int W> __host__ __device__ __forceinline__ int popB(const Bs<W>& b) { int r = 0; for (int i = 0; i < W; i++) r += POPC(b.w[i]); return r; }
// device-safe version of leafN (builtins differ)
#define QL(c, idx) (c.q[idx])
template <int W> __host__ __device__ __forceinline__ int leafN2(const Ctx<W>& c, const Nd<W>& s) {
    int m = c.m, g = m - s.sigma, last = s.last;
    if (g < last || !c.allowed.has(g)) return 0;
    if (s.root && g == c.d) return 0;
    int r = s.r; Bs<W> ustar = s.ustar, supp = s.supp;
    if (g == last) {
        if (c.cls.has(g)) {
            int cm = s.mlast + 1;
            if (cm > s.k) return 0;
            if (cm == s.k) { if (supp.meets(QL(c, r * m + g))) return 0; ustar.set(g); }
        }
    } else {
        if (c.inz.has(g)) { if (r == 0) r = g; else if (s.forb.has(g)) return 0; }
        if (c.cls.has(g) && s.k == 1) { if (s.supp.meets(QL(c, r * m + g))) return 0; ustar.set(g); }
        supp.set(g);
    }
    int n = 0;
    if (!c.ratio) { for (int i = 0; i < W; i++) n += POPC(ustar.w[i]); }
    else if (r == 0) n = 1;
    else {
        for (int wi = 0; wi < W; wi++) { uint64_t w = ustar.w[wi]; while (w) { int x = wi * 64 + CTZ(w); w &= w - 1; if (supp.has(c.comp[r * m + x])) n++; } }
    }
    return n;
}

// x mod m for 0 <= x < 2^16 (Barrett, minv = ceil(2^32 / m), m <= 255: exact since x * (minv*m - 2^32) / (m 2^32) < 1/m)
template <int W> __host__ __device__ __forceinline__ int mmod(const Ctx<W>& c, int x) {
#ifdef __CUDA_ARCH__
    const int q = (int)__umulhi((unsigned int)x, c.minv);
#else
    const int q = (int)(((unsigned long long)(unsigned int)x * c.minv) >> 32);
#endif
    return x - q * c.m;
}
// x reaches multiplicity k (enters T) in a job with ratio a (0: a = min T, fixed at the first arrival): ok test (R5), e increment
template <int W> __host__ __device__ __forceinline__ bool rfg_ok(const Ctx<W>& c, int a, const Bs<W>* cbad, const Bs<W>& T, int x, int& de) {
    if (a) { if (TR(*cbad).has(x)) return false; }
    else { a = T.empty() ? x : lowbitB(T); if ((int)c.inv8[x] < a) return false; }
    if (T.meets(TR(c.qq[a * c.m + x]))) return false;
    const int y1 = mmod(c, a * x), y2 = mmod(c, x * (int)c.inv8[a]);
    de = (T.has(y1) ? 1 : 0) + (T.has(y2) ? 1 : 0);
    return true;
}
template <int W> __host__ __device__ __forceinline__ Bs<W> rfg_cands(const Ctx<W>& c, const Nd<W>& s, int lo) {
    Bs<W> o; const Bs<W> mask = TR(c.mask);
#pragma unroll
    for (int i = 0; i < W; i++) {
        const uint64_t ge = gemask(lo, i);
        o.w[i] = mask.w[i] & ~s.n.w[i] & ge;
    }
    return o;
}
// Merged a = 0 root of mass u (RJob.k == 0; lemma R9): node fields len = M (max tail multiplicity), ustar = T (labels at mult M),
// k = e(T, a), pad = 1 iff job (u, M, 0) is dead (or absent). zt[(u*(p+2)+k)*2] = pc0(u,k), [+1] = sum_{k' >= k} pc0(u,k').
template <int W> __host__ __device__ __forceinline__ unsigned long long zpc(const Ctx<W>& c, int u, int k) { return c.zt[((size_t)u * (c.m + 2) + k) * 2]; }
template <int W> __host__ __device__ __forceinline__ unsigned long long zsuf(const Ctx<W>& c, int u, int k) { return c.zt[((size_t)u * (c.m + 2) + k) * 2 + 1]; }
// (lemma Z1): for a merged root job J (k = 0), J.pad = zk(u) = max {k : pc0(u, k) != 0};
// zsuf(u, k) = 0 iff k > zk(u) for every k >= 1 (host-checked). ZS0(c, J, k) == (zsuf(c, J.u, k) == 0), with no table load.
#define ZS0(c, J, k) ((int)(k) > (J).pad)
// label x arrives at multiplicity ml in merged state (M, T, e, dead); returns false iff no a = 0 job of mass u stays alive
template <int W> __host__ __device__ __forceinline__ bool zstep(const Ctx<W>& c, const RJob<W>& J, int x, int ml, int& M, Bs<W>& T, int& e, int& dead, Bs<W>& bad) {
    const int u = J.u;
    if (ml > M) {
        if (ZS0(c, J, ml)) return false;
        M = ml; T.zero(); e = 0; dead = zpc(c, u, ml) ? 0 : 1; bad.zero();
        if (!dead) { int de; if (rfg_ok(c, 0, (const Bs<W>*)nullptr, T, x, de)) { T.set(x); const Bs<W> q = TR(c.qq[x * c.m + x]), l = TR(c.ilt[x]); for (int i = 0; i < W; i++) bad.w[i] = q.w[i] | l.w[i]; } else dead = 1; }
    } else if (ml == M && !dead) {
        int de; if (rfg_ok(c, 0, (const Bs<W>*)nullptr, T, x, de)) { const Bs<W> q = TR(c.qq[lowbitB(T) * c.m + x]); T.set(x); e += de; for (int i = 0; i < W; i++) bad.w[i] |= q.w[i]; } else dead = 1;
    }
    return !dead || !ZS0(c, J, M + 1);
}
#define FC(i)
template <int W> __host__ __device__ __forceinline__ bool child_rfg(const Ctx<W>& c, const Nd<W>& s, int b, Nd<W>& t) {
    const RJob<W>& J = c.jobs[s.r];
    FC(0);
    const int m = c.m, K = J.k;
    // rewrite: the n update first, so the T/forb copies are not live across the rotation (spills 48 -> 20 B)
    { const Bs<W> n0 = TR(s.n); Bs<W> rn = rot_down(n0, b, m, c.mask);
#pragma unroll
      for (int i = 0; i < W; i++) t.n.w[i] = n0.w[i] | rn.w[i]; }
    t.sigma = s.sigma; t.last = s.last; t.mlast = s.mlast; t.k = s.k; t.r = s.r; t.len = s.len; t.root = 0; t.pad = s.pad;
    t.ustar = TR(s.ustar); t.forb = TR(s.forb);
    int ml;
    if (b == s.last) ml = s.mlast + 1; else { ml = 1; t.last = b; }
    t.mlast = ml;
    int lo;
    if (K == 0) {   // merged a = 0 root
        int M = s.len, e = s.k, dead = s.pad; Bs<W> T = t.ustar, bad = t.forb;
        if (!zstep(c, J, b, ml, M, T, e, dead, bad)) { FC(1); return false; }
        t.len = M; t.k = e; t.pad = dead; t.ustar = T; t.forb = bad;
        lo = b + (ZS0(c, J, ml + 1) ? 1 : 0);
    } else {
        if (ml > K) { FC(2); return false; }
        if (ml == K) { int de; if (!rfg_ok(c, J.a, &J.cbad, t.ustar, b, de)) { FC(3); return false; } t.ustar.set(b); t.k = s.k + de;
            if (J.a) { const Bs<W> q = TR(c.qq[J.a * m + b]); for (int i = 0; i < W; i++) t.forb.w[i] |= q.w[i]; } }
        lo = b + (ml == K ? 1 : 0);
    }
    const int sg = s.sigma + b; t.sigma = sg >= m ? sg - m : sg;
    if (m - (int)t.sigma < lo && rfg_cands(c, t, lo).empty()) { FC(K == 0 ? 4 : 5); return false; }   // dead end: no leaf position, no child
    return true;
}
#ifndef DE_RK
#define DE_RK 2   // rewrite: 2 (was 3): 4.48 s vs 4.53 s at 113, 18.17 vs 18.36 s at 127 (W=4)
#endif
template <int W> __host__ __device__ __forceinline__ Bs<W> cands_rfg(const Ctx<W>& c, const Nd<W>& s) {
    const RJob<W>& J = c.jobs[s.r];
    const bool full = J.k == 0 ? ZS0(c, J, s.mlast + 1) : (int)s.mlast == J.k;
    Bs<W> cc = rfg_cands(c, s, s.last + (full ? 1 : 0));
    // OK-fail prefilter (lemma Q1, PROOFS.md): s.forb is a set of labels x with rfg_ok(T, x) false.
    // A child b with ml(b) = peak (K, or M for a live merged root with no higher suffix) and b in forb is rejected by child_rfg.
    {
        int pk = -1;
        if (J.k == 0) { if (!s.pad && s.len > 0 && ZS0(c, J, s.len + 1)) pk = s.len; }
        else if (J.a) pk = J.k;
        if (pk == 1) {
#pragma unroll
            for (int i = 0; i < W; i++) cc.w[i] &= ~s.forb.w[i];
        }
        // b == last has ml = mlast + 1: drop it if that is the peak and last is in forb (pk == 1: last was already cleared by the forb mask above)
        if (pk > 1 && (int)s.mlast + 1 == pk && s.forb.has(s.last)) cc.clr(s.last);
    }
#if DE_RK > 0
    // Dead-end prefilter (lemma P1, PROOFS.md; with Q1 see P1' in PROOFS.md): the DE_RK largest candidates x_0 > x_1 > ... get child_rfg's
    // dead-end test here. For b = x_j the child's candidates are {x_i : i <= j, x_i >= lo'(b), (x_i + b) mod m not in n}
    // (every x >= b outside n is some x_i, i <= j), and its leaf position exists iff m - sigma' >= lo'(b).
    const int m = c.m, L = s.last;
    const bool fullL = J.k == 0 ? ZS0(c, J, s.mlast + 2) : (int)s.mlast + 1 == J.k;   // b == last: ml = mlast + 1
    const bool full1 = J.k == 0 ? ZS0(c, J, 2) : J.k == 1;                               // b != last: ml = 1
    int x[DE_RK]; bool dl[DE_RK];
    // rewrite: the DE_RK largest candidates via a nonzero-word mask: only the current top word is picked and cleared
    {
        unsigned nz = 0;
#pragma unroll
        for (int i = 0; i < W; i++) nz |= (cc.w[i] != 0 ? 1u : 0u) << i;
        int q = 31 - __CLZ32(nz | 1u);                       // top nonzero word (0 if cc is empty)
        uint64_t v = wpick<W>(cc.w, (unsigned)q);
#pragma unroll
        for (int j = 0; j < DE_RK; j++) {
            if (j > 0 && v == 0) { nz &= ~(1u << q); q = 31 - __CLZ32(nz | 1u); v = nz ? wpick<W>(cc.w, (unsigned)q) : 0ull; }
            x[j] = v ? q * 64 + 63 - CLZ(v) : -1;
            v &= v ? ~(1ull << (63 - CLZ(v))) : ~0ull;
        }
    }
#pragma unroll
    for (int j = 0; j < DE_RK; j++) {
        const int b = x[j];
        const int lo = b + ((b == L ? fullL : full1) ? 1 : 0);
        int sg = (int)s.sigma + b; sg = sg >= m ? sg - m : sg;
        bool live = (b < 0) | (m - sg >= lo);
#pragma unroll
        for (int i = 0; i <= j; i++) { int t = b + x[i]; t = t >= m ? t - m : t; live |= (x[i] >= lo) & !s.n.has(t); }
        const int q = b >> 6; const uint64_t bit = live ? 0ull : (1ull << (b & 63));
#pragma unroll
        for (int i = 0; i < W; i++) cc.w[i] &= (i == q) ? ~bit : ~0ull;
    }
#endif
    return cc;
}
// leaf: 0 none; 1 a=0: weight w with count pc, plus p1 at weight 1 (merged root: jobs k > M with empty T); 2 a>=2 job, tail key
template <int W> __host__ __device__ __forceinline__ int leaf_rfg(const Ctx<W>& c, const Nd<W>& s, int& w, unsigned long long& pc, unsigned long long& p1, Bs<W>& key, int& ek, int& nT, int& Kw) {
    const RJob<W>& J = c.jobs[s.r];
    const int m = c.m, K = J.k, g = m - s.sigma;
    if (g >= m || g < (int)s.last) return 0;
    const int ac = g == (int)s.last ? s.mlast + 1 : 1;
    if (K == 0) {
        int M = s.len, e = s.k, dead = s.pad; Bs<W> T = s.ustar, bad = s.forb;
        if (!zstep(c, J, g, ac, M, T, e, dead, bad)) return 0;
        p1 = zsuf(c, J.u, M + 1); pc = 0; w = 1; nT = 0; Kw = M;
        if (!dead) { pc = zpc(c, J.u, M); nT = popB(T); const int a = lowbitB(T); w = 1 + e + (T.has(c.inv8[a]) ? 1 : 0); }
        return 1;
    }
    if (K < ac) return 0;
    Bs<W> T = s.ustar; int e = s.k;
    if (K == ac) { int de; if (!rfg_ok(c, J.a, &J.cbad, T, g, de)) return 0; T.set(g); e += de; }
    nT = popB(T); Kw = K;
    if (J.a) { for (int i = 0; i < W; i++) key.w[i] = T.w[i] & J.R.w[i]; ek = e | (nT << 16); return 2; }
    if (T.empty()) w = 1; else { const int a = lowbitB(T); w = 1 + e + (T.has(c.inv8[a]) ? 1 : 0); }
    pc = J.pc0; p1 = 0;
    return 1;
}
__device__ unsigned int g_hused;
#ifdef __CUDA_ARCH__
template <int W> __device__ __forceinline__ void hins(HSlot<W>* ht, unsigned int hmask, unsigned int job, unsigned int ek, const Bs<W>& k, unsigned long long v, bool& fail) {
    unsigned long long h = 0x9E3779B97F4A7C15ull * (job + 1) ^ (0xC2B2AE3D27D4EB4Full * (ek + 7));
    for (int i = 0; i < W; i++) { h ^= k.w[i]; h *= 0xff51afd7ed558ccdull; h ^= h >> 33; }
    unsigned int i = (unsigned int)h & hmask;
    for (unsigned int probe = 0; probe <= hmask; probe++, i = (i + 1) & hmask) {
        HSlot<W>* s = &ht[i];
        unsigned int st = *(volatile unsigned int*)&s->st;
        if (st == 0) {
            st = atomicCAS(&s->st, 0u, 1u);
            if (st == 0) {
                s->job = job; s->e = ek; for (int j = 0; j < W; j++) s->key[j] = k.w[j];
                __threadfence(); atomicExch(&s->st, 2u); atomicAdd(&s->cnt, v); atomicAdd(&g_hused, 1u); return;
            }
        }
        while (st == 1) st = *(volatile unsigned int*)&s->st;
        __threadfence();
        bool eq = *(volatile unsigned int*)&s->job == job && *(volatile unsigned int*)&s->e == ek;
        for (int j = 0; j < W; j++) eq = eq && ((volatile unsigned long long*)s->key)[j] == k.w[j];
        if (eq) { atomicAdd(&s->cnt, v); return; }
    }
    fail = true;
}
#endif
template <int W> __host__ __device__ __forceinline__ bool child(const Ctx<W>& c, const Nd<W>& s, int b, Nd<W>& t) {
    return child_rfg(c, s, b, t);
}

template <int W> __host__ __device__ __forceinline__ Bs<W> cands0(const Ctx<W>& c, const Nd<W>& s) {
    int lo = s.last + 1; Bs<W> o;
    for (int i = 0; i < W; i++) {
        int base = i * 64;
        uint64_t ge = lo <= base ? ~0ull : (lo >= base + 64 ? 0ull : (~0ull << (lo - base)));
        o.w[i] = c.allowed.w[i] & ~s.n.w[i] & ~s.forb.w[i] & ge;
    }
    if (!s.root && !s.n.has(s.last)) o.set(s.last);
    return o;
}

#ifdef DEADEND
// ---- dead-end test (PROOFS.md Lemma 9). DEADEND=1: drop candidate b when the child S*b has no own leaf and
// no candidate (depth-1 lookahead); DEADEND=2: also require that some grandchild S*b*x has a leaf or a candidate.
// Only s.n, s.sigma, the unfiltered candidate set cc and c.allowed are read. Nodes with more than DE_THR candidates
// are left unfiltered.
#ifndef DE_THR
#define DE_THR 12
#endif
static unsigned long long de_tests = 0, de_calls = 0, de_in = 0, de_out = 0;
#ifndef __CUDA_ARCH__
#define DECNT(x, v) (x += (v))
#else
#define DECNT(x, v)
#endif
// x in [0, 3m): is x mod m outside N ?
template <int W> __host__ __device__ __forceinline__ bool de_free(const Nd<W>& s, int x, int m) {
    DECNT(de_tests, 1);
    x = x >= m ? x - m : x; x = x >= m ? x - m : x;
    return !s.n.has(x);
}
template <int W> __host__ __device__ __forceinline__ Bs<W> de_filter(const Ctx<W>& c, const Nd<W>& s, const Bs<W>& cc) {
    const int m = c.m, g = m - s.sigma;
    int pc = 0;
#pragma unroll
    for (int i = 0; i < W; i++) pc += POPC(cc.w[i]);
    if (pc == 0 || pc > DE_THR) return cc;
    DECNT(de_calls, 1); DECNT(de_in, pc);
    Bs<W> o = cc;
#pragma unroll
    for (int wi = 0; wi < W; wi++) {
        uint64_t w = cc.w[wi];
        while (w) {
            const int lb = CTZ(w), b = wi * 64 + lb;
            int gb = g - b; gb = gb < 0 ? gb + m : gb;            // -sigma(S*b)
            bool live = gb >= b && c.allowed.has(gb);             // necessary for leafN2(S*b) != 0
            if (!live) {
#pragma unroll
                for (int wj = wi; wj < W; wj++) {
                    uint64_t w2 = wj == wi ? w : cc.w[wj];        // candidates x >= b (x = b included)
                    while (w2 && !live) {
                        const int x = wj * 64 + CTZ(w2); w2 &= w2 - 1;
                        if (!de_free(s, b + x, m)) continue;      // x is not a candidate of S*b
#if DEADEND >= 2
                        int gx = gb - x; gx = gx < 0 ? gx + m : gx;   // -sigma(S*b*x)
                        if (gx >= x && c.allowed.has(gx)) { live = true; break; }
                        if (!de_free(s, x + x, m) || !de_free(s, b + x + x, m)) {
                            // x itself is not a candidate of S*b*x; try y > x
                        } else { live = true; break; }
#pragma unroll
                        for (int wk = wj; wk < W; wk++) {
                            uint64_t w3 = wk == wj ? w2 : cc.w[wk];   // candidates y > x
                            while (w3 && !live) {
                                const int y = wk * 64 + CTZ(w3); w3 &= w3 - 1;
                                if (de_free(s, b + y, m) && de_free(s, x + y, m) && de_free(s, b + x + y, m)) live = true;
                            }
                        }
#else
                        live = true;
#endif
                    }
                }
            }
            if (!live) o.w[wi] &= ~(1ull << lb);
            w &= w - 1;
        }
    }
#ifndef __CUDA_ARCH__
    for (int i = 0; i < W; i++) de_out += POPC(o.w[i]);
#endif
    return o;
}
// Fixed-cost variant (DE_K = K): only the K largest candidates x_0 > x_1 > ... are tested. For x_j the candidates
// >= x_j are exactly x_0..x_j, so the j+1 pair tests are the complete depth-1 test for x_j. Straight-line code.
#ifdef DE_K
template <int W> __host__ __device__ __forceinline__ Bs<W> de_filter_k(const Ctx<W>& c, const Nd<W>& s, const Bs<W>& cc) {
    const int m = c.m, g = m - s.sigma;
    Bs<W> rem = cc, o = cc; int x[DE_K];
#pragma unroll
    for (int j = 0; j < DE_K; j++) {
        int xx = -1;
#pragma unroll
        for (int i = 0; i < W; i++) xx = rem.w[i] ? i * 64 + 63 - CLZ(rem.w[i]) : xx;
        x[j] = xx;
        const int q = xx >> 6; const uint64_t bit = 1ull << (xx & 63);
#pragma unroll
        for (int i = 0; i < W; i++) rem.w[i] &= (i == q) ? ~bit : ~0ull;
    }
#pragma unroll
    for (int j = 0; j < DE_K; j++) {
        const int b = x[j];
        int gb = g - b; gb = gb < 0 ? gb + m : gb;
        bool live = (b < 0) | (gb >= b);                          // necessary for an own leaf (allowed(g) not tested)
#pragma unroll
        for (int i = 0; i <= j; i++) { int t = b + x[i]; t = t >= m ? t - m : t; live |= !s.n.has(t); }   // b < 0: live already
        const int q = b >> 6; const uint64_t bit = live ? 0ull : (1ull << (b & 63));
#pragma unroll
        for (int i = 0; i < W; i++) o.w[i] &= (i == q) ? ~bit : ~0ull;
    }
    return o;
}
template <int W> __host__ __device__ __forceinline__ Bs<W> cands1(const Ctx<W>& c, const Nd<W>& s) { Bs<W> cc = cands0(c, s); return cc.empty() ? cc : de_filter_k(c, s, cc); }
#else
template <int W> __host__ __device__ __forceinline__ Bs<W> cands1(const Ctx<W>& c, const Nd<W>& s) { return de_filter(c, s, cands0(c, s)); }
#endif
#else
template <int W> __host__ __device__ __forceinline__ Bs<W> cands1(const Ctx<W>& c, const Nd<W>& s) { return cands0(c, s); }
#endif
template <int W> __host__ __device__ __forceinline__ Bs<W> cands(const Ctx<W>& c, const Nd<W>& s) {
    return cands_rfg(c, s);
    Bs<W> o = cands1(c, s);
    return o;
}

__device__ unsigned int g_fail;   // set when a frame could not be stored (out queue full): the run is invalid
// ---------------- GPU kernel ----------------
// Work item = Frame: a node whose own leaf is already counted, plus its not-yet-visited candidate children.
// Each thread pulls items from `in`; after BUDGET nodes on one item (or at stack depth DEPTH) it writes the
// unexplored part of its stack to `out` (each frame exactly once) and moves on. The host repeats rounds until
// `out` is empty. Every node is visited and counted exactly once.
template <int W> struct Frame { Nd<W> nd; Bs<W> c; };

// ---------------- GPU kernel v2: register-resident current node, compact undo stack ----------------
template <int W> struct Ent { Bs<W> n, forb, c; uint64_t pack; uint32_t undo; };
template <int W> __device__ __forceinline__ uint64_t packs(const Nd<W>& s) {
    return (uint64_t)s.sigma | ((uint64_t)s.last << 9) | ((uint64_t)s.mlast << 18) | ((uint64_t)s.r << 27) | ((uint64_t)s.len << 36) | ((uint64_t)s.root << 45) | ((uint64_t)s.k << 46);
}
template <int W> __device__ __forceinline__ void unpacks(Nd<W>& s, uint64_t p) {
    s.sigma = p & 511; s.last = (p >> 9) & 511; s.mlast = (p >> 18) & 511; s.r = (p >> 27) & 511; s.len = (p >> 36) & 511; s.root = (p >> 45) & 1; s.k = (p >> 46) & 511;
}
template <int W> __device__ __forceinline__ void undo_bits(Nd<W>& s, uint32_t u) {
    int b = u & 511;
    if (u & 512) s.supp.clr(b);
    if (u & 1024) s.ustar.clr(b);
}

// ---------------- GPU kernel v3: warp-cooperative DFS ----------------
// Each warp owns a LIFO stack of Frames in shared memory. A step hands the 32 lanes up to 32 (frame, candidate)
// pairs taken from the top frames (lowest candidates first); each lane builds one child, counts its leaf, and the
// children with candidates are pushed back (ballot/popc). Consumed frames are popped first. After `budget` warp
// nodes the remaining stack is written to `out` for the next round (each frame exactly once); frames that do not fit
// on the stack also go to `out`. So every node is still visited and counted exactly once.
#ifndef SPILL
#define SPILL 16384
#endif
#ifndef MAXP
#define MAXP 32
#endif
#ifndef WCAP
#define WCAP 32
#endif
#if defined(PGATHER) && (!defined(OVSP) || WCAP > 32 || MAXP != 32)
#error "PGATHER requires OVSP, WCAP <= 32 and MAXP == 32"
#endif
#if WCAP % 2
#error "WCAP must be even (spill moves half the stack)"
#endif
#ifndef WPB
#define WPB 4
#endif
// rewrite: branch-free nth_bit (no per-lane loop of up to 31 iterations in the gather; __fns measured slower).
// Word by running popcount, then half word, then a 16/8/4/2/1 popcount bisection. Returns -1 if n >= popcount.
__device__ __forceinline__ int nth32(uint32_t v, int n) {
    int pos = 0, c;
    c = __popc(v & 0xffffu); if (n >= c) { n -= c; v >>= 16; pos += 16; }
    c = __popc(v & 0xffu);   if (n >= c) { n -= c; v >>= 8;  pos += 8; }
    c = __popc(v & 0xfu);    if (n >= c) { n -= c; v >>= 4;  pos += 4; }
    c = __popc(v & 0x3u);    if (n >= c) { n -= c; v >>= 2;  pos += 2; }
    c = (int)(v & 1u);       if (n >= c) { pos += 1; }
    return pos;
}
template <int W> __device__ __forceinline__ int nth_bit(const Bs<W>& c, int n) {
    uint64_t v = 0; int base = -1;
#pragma unroll
    for (int i = 0; i < W; i++) {
        const int pc = __popcll(c.w[i]);
        const bool here = base < 0 && n < pc;
        v = here ? c.w[i] : v; base = here ? i * 64 : base;
        n -= (base < 0) ? pc : 0;
    }
    const uint32_t lo = (uint32_t)v; const int pl = __popc(lo);
    const bool hi = n >= pl;
    const int r = nth32(hi ? (uint32_t)(v >> 32) : lo, hi ? n - pl : n);
    return base < 0 ? -1 : base + (hi ? 32 : 0) + r;
}
template <int W> __device__ __forceinline__ int popcB(const Bs<W>& c) { int p = 0; for (int i = 0; i < W; i++) p += __popcll(c.w[i]); return p; }

#define PH(i)
#define CADD(x, v)
template <int W>
#ifndef MINB
#define MINB 1
#endif
__global__ void __launch_bounds__(WPB * 32, MINB) kern3(Ctx<W> c, const Frame<W>* in, unsigned int nin, unsigned int* next,
                                                  Frame<W>* out, unsigned int* nout, unsigned int outcap, unsigned int budget,
                                                  unsigned long long* hist, unsigned long long* nodes_out, Frame<W>* spill) {
    extern __shared__ __align__(16) unsigned char smem[];
    __shared__ unsigned long long sh[NMAX];
    __shared__ unsigned long long shn;
    for (int i = threadIdx.x; i < NMAX; i += blockDim.x) sh[i] = 0;
    if (threadIdx.x == 0) shn = 0;
    __syncthreads();
    const int lane = threadIdx.x & 31, wid = threadIdx.x >> 5;
    typedef unsigned int CPT;
    Frame<W>* stk = reinterpret_cast<Frame<W>*>(smem) + wid * WCAP;
    Frame<W>* spl = spill + (size_t)(blockIdx.x * WPB + wid) * SPILL;   // this warp's global spill stack (older frames)
    int sdepth = 0;
    int top = 0;
    unsigned long long nodes = 0, hl[4] = {0, 0, 0, 0}, wnodes = 0;
    bool fail = false;
    // rewrite: the per-lane tail-key cache lives in shared memory after the frame stacks (it held ~12 registers for
    // the whole loop while only ~3% of nodes use it); same semantics as the register version
    HC<W>& hc = reinterpret_cast<HC<W>*>(smem + (size_t)WPB * WCAP * sizeof(Frame<W>))[threadIdx.x];
    hc.job = 0; hc.ek = 0; hc.key.zero(); hc.cnt = 0;
#define cjob hc.job
#define cek hc.ek
#define ckey hc.key
#define ccnt hc.cnt
    while (true) {
        PH(5)
        if (top == 0 && sdepth > 0) {
            const int h = min(sdepth, WCAP / 2);
            const CPT* src = reinterpret_cast<const CPT*>(&spl[sdepth - h]);
            CPT* dst = reinterpret_cast<CPT*>(stk);
            for (int i = lane; i < (int)(h * sizeof(Frame<W>) / sizeof(CPT)); i += 32) dst[i] = src[i];
            __syncwarp();
            sdepth -= h; top = h;
        }
        if (top == 0) {
            unsigned int t = 0;
#ifndef GRAB
#define GRAB 1
#endif
            if (lane == 0) t = atomicAdd(next, (unsigned int)GRAB);
            t = __shfl_sync(0xffffffffu, t, 0);
            if (t >= nin) break;
            const int ng = (int)min((unsigned int)GRAB, nin - t);   // items [t, t+ng) belong to this warp alone
            // cooperative copy of ng frames
            const CPT* src = reinterpret_cast<const CPT*>(&in[t]);
            CPT* dst = reinterpret_cast<CPT*>(&stk[0]);
            for (int i = lane; i < (int)(ng * sizeof(Frame<W>) / sizeof(CPT)); i += 32) dst[i] = src[i];
            __syncwarp();
            top = ng; wnodes = 0;
            if (lane == 0) { for (int i = 0; i < ng; i++) CADD(g_in, popcB(stk[i].c)); }
        }
#ifndef HALFAT
#define HALFAT WCAP
#endif
        if (top >= HALFAT && sdepth + WCAP / 2 <= SPILL) {   // full shared stack: move its bottom half to the spill stack
            const int h = WCAP / 2;
            {
                const CPT* src = reinterpret_cast<const CPT*>(stk);
                CPT* dst = reinterpret_cast<CPT*>(&spl[sdepth]);
                for (int i = lane; i < (int)(h * sizeof(Frame<W>) / sizeof(CPT)); i += 32) dst[i] = src[i];
            }
            __syncwarp();
            {
                const CPT* src = reinterpret_cast<const CPT*>(&stk[h]);
                CPT* dst = reinterpret_cast<CPT*>(stk);
                for (int i = lane; i < (int)((WCAP - h) * sizeof(Frame<W>) / sizeof(CPT)); i += 32) dst[i] = src[i];
            }
            __syncwarp();
            sdepth += h; top -= h;
        }
#ifdef TAILDUMP
        // hand work on only when this round's input is used up (idle warps exist), or when stack and spill are full
        bool dump_now = top == WCAP;
        if (!dump_now && wnodes >= budget) {
            unsigned int nx = 0;
            if (lane == 0) nx = *(volatile unsigned int*)next;
            nx = __shfl_sync(0xffffffffu, nx, 0);
            dump_now = nx >= nin;
        }
        if (dump_now) {
#else
        if (wnodes >= budget || top == WCAP) {   // budget spent (or stack and spill full): hand everything to the next round
#endif
            unsigned int base = 0, got = 0;
            const unsigned int need = top + sdepth;
            if (lane == 0) {
                unsigned int old = *(volatile unsigned int*)nout;
                while (old + need <= outcap - outcap / 4) { unsigned int prev = atomicCAS(nout, old, old + need); if (prev == old) { got = 1; break; } old = prev; }
                base = old;
            }
            got = __shfl_sync(0xffffffffu, got, 0); base = __shfl_sync(0xffffffffu, base, 0);
            if (got) {
                if (lane == 0) { unsigned long long q = 0; for (int i = 0; i < top; i++) q += popcB(stk[i].c); for (int i = 0; i < sdepth; i++) q += popcB(spl[i].c); CADD(g_dump, q); }
                __syncwarp();
                const CPT* src = reinterpret_cast<const CPT*>(spl);
                CPT* dst = reinterpret_cast<CPT*>(&out[base]);
                for (int i = lane; i < (int)(sdepth * sizeof(Frame<W>) / sizeof(CPT)); i += 32) dst[i] = src[i];
                src = reinterpret_cast<const CPT*>(stk);
                dst = reinterpret_cast<CPT*>(&out[base + sdepth]);
                for (int i = lane; i < (int)(top * sizeof(Frame<W>) / sizeof(CPT)); i += 32) dst[i] = src[i];
                __syncwarp();
                top = 0; sdepth = 0; continue;
            }
            if (lane == 0) CADD(g_ovf, 1ull << 32);
            wnodes = 0;
        }
        PH(0)
        // gather up to 32 pairs from the top frames
        int my_e = -1, my_b = -1, taken = 0, e = top - 1, lowcons = top;
#ifdef OVSP
        const int maxp = MAXP;   // always a full gather: pushes that do not fit on the shared stack go to the spill stack
#else
        const int maxp = max(1, min(MAXP, WCAP - top)); // pushes fit in free space (except when the stack is full)
#endif
#ifdef PGATHER
        // parallel gather (needs WCAP <= 32, MAXP == 32): lane l owns frame top-1-l; a prefix sum of the candidate
        // counts gives each frame its first pair index; lane j takes pair j (frame order from the top, lowest bits first)
        {
            const int fi = top - 1 - lane;
            int cnt = 0; Bs<W> cf;
            if (fi >= 0) { cf = TR(stk[fi].c); cnt = popcB(cf); if (cnt == 0) fail = true; }   // invariant: stacked frames are nonempty
            int incl = cnt;
#pragma unroll
            for (int o = 1; o < 32; o <<= 1) { int v = __shfl_up_sync(0xffffffffu, incl, o); if (lane >= o) incl += v; }
            const int start = incl - cnt;
            unsigned int B = (fi >= 0 && start < 32) ? (1u << start) : 0u;
#if __CUDA_ARCH__ >= 800
            B = __reduce_or_sync(0xffffffffu, B);   // rewrite: one REDUX instead of 5 shuffles (sm_80+)
#else
#pragma unroll
            for (int o = 16; o >= 1; o >>= 1) B |= __shfl_xor_sync(0xffffffffu, B, o);   // sm_75: the same warp OR (Lemma 24 W7)
#endif
            taken = min(32, __shfl_sync(0xffffffffu, incl, 31));
            int f = __popc(B & ((2u << lane) - 1u)) - 1;
            if (lane >= taken) f = 0;
            const int sf = __shfl_sync(0xffffffffu, start, f);
            if (lane < taken) { my_e = top - 1 - f; my_b = nth_bit(TR(stk[my_e].c), lane - sf); }
            __syncwarp();
            const bool full = fi >= 0 && start + cnt <= 32;
            if (fi >= 0 && !full && start < 32) {   // the one partially consumed frame: drop its 32 - start lowest candidates
                // rewrite: keep the bits >= the (32 - start)-th set bit (0-based); it exists since start + cnt > 32
                const int pos = nth_bit(cf, 32 - start);
#pragma unroll
                for (int i = 0; i < W; i++) cf.w[i] &= gemask(pos, i);
                stk[fi].c = cf;
            }
            lowcons = top - __popc(__ballot_sync(0xffffffffu, full));
            e = lowcons - 1;
        }
#else
        while (taken < maxp && e >= 0) {
            Bs<W> ce = stk[e].c;               // all lanes read the same frame (broadcast)
            int cnt = popcB(ce);
            int take = min(cnt, maxp - taken);
            if (lane >= taken && lane < taken + take) { my_e = e; my_b = nth_bit(ce, lane - taken); }
            if (take == cnt) { lowcons = e; e--; }
            else {
                int blast = __shfl_sync(0xffffffffu, my_b, taken + take - 1);
                if (lane == 0) { for (int i = 0; i < W; i++) { int lo = i * 64; if (blast >= lo + 63) stk[e].c.w[i] = 0; else if (blast >= lo) stk[e].c.w[i] &= ~((2ull << (blast - lo)) - 1); } }
            }
            taken += take;
        }
        __syncwarp();
#endif
        // expand
        Nd<W> t; Bs<W> cc; bool push = false;
        PH(1)
        const bool okc = my_e >= 0 && child(c, stk[my_e].nd, my_b, t);
        PH(2)
        if (okc) {
            {
                nodes++;
                {
                    int w, ek, nT, Kw; Bs<W> key; unsigned long long pc, p1;
                    const int lt = leaf_rfg(c, t, w, pc, p1, key, ek, nT, Kw);
                    if (lt == 1) { hl[0] += p1; if (w <= 4) hl[w - 1] += pc; else if (w < NMAX) atomicAdd(&sh[w], pc); else fail = true; }
                    else if (lt == 2) {   // one-entry per-lane cache of the last tail key: flush on change (fix for hot-key atomics)
                        bool same = ccnt && cjob == t.r && cek == (unsigned int)ek;
                        for (int i = 0; i < W; i++) same = same && ckey.w[i] == key.w[i];
                        if (same) ccnt++;
                        else {
                            if (ccnt) hins(c.ht, c.hmask, cjob, cek, ckey, ccnt, fail); cjob = t.r; cek = ek; ckey = key; ccnt = 1; }
                    }
                }
            }
        }
        PH(3)
        if (okc) { cc = cands(c, t); push = !cc.empty(); }
        PH(4)
        wnodes += __popc(__ballot_sync(0xffffffffu, my_e >= 0));
        if (my_e >= 0) CADD(g_pairs, 1);
        if (push) CADD(g_push, popcB(cc));
        __syncwarp();
        // pop consumed frames, push children
        top = lowcons;
        unsigned int pm = __ballot_sync(0xffffffffu, push);
        int rank = __popc(pm & ((1u << lane) - 1)), npush = __popc(pm);
#ifdef OVSP
        const int nov = max(0, top + npush - WCAP);
        const bool tosp = sdepth + nov <= SPILL;   // warp-uniform: all overflow children fit on the spill stack
#else
        const int nov = 0; const bool tosp = false;
#endif
        if (push) {
            int pos = top + rank;
            if (pos < WCAP) { stk[pos].nd = t; stk[pos].c = cc; }
            else if (tosp) { spl[sdepth + pos - WCAP].nd = t; spl[sdepth + pos - WCAP].c = cc; }
            else {
                CADD(g_ovf, 1);
                unsigned int old = *(volatile unsigned int*)nout, got = 0;
                while (old + 1 <= outcap) { unsigned int prev = atomicCAS(nout, old, old + 1); if (prev == old) { got = 1; break; } old = prev; }
                if (got) { out[old].nd = t; out[old].c = cc; } else fail = true;
            }
        }
        if (tosp) sdepth += nov;
        top = min(WCAP, top + npush);
        __syncwarp();
    }
    if (ccnt) hins(c.ht, c.hmask, cjob, cek, ckey, ccnt, fail);
#undef cjob
#undef cek
#undef ckey
#undef ccnt
    if (fail) atomicOr(&g_fail, 1u);
    atomicAdd(&shn, nodes);
    for (int i = 0; i < 4; i++) if (hl[i]) atomicAdd(&sh[i + 1], hl[i]);
    __syncthreads();
    for (int i = threadIdx.x; i < NMAX; i += blockDim.x) if (sh[i]) atomicAdd(&hist[i], sh[i]);
    if (threadIdx.x == 0) atomicAdd(nodes_out, shn);
}

// candidate set of a stacked node restricted to [lo, m); lo = 255 means none left
template <int W> __device__ __forceinline__ Bs<W> candsFrom(const Ctx<W>& c, const Nd<W>& s, int lo) {
    Bs<W> o = cands(c, s);
#pragma unroll
    for (int i = 0; i < W; i++) { int base = i * 64; o.w[i] &= lo <= base ? ~0ull : (lo >= base + 64 ? 0ull : (~0ull << (lo - base))); }
    return o;
}
// ---------------- host ----------------
static int gcdi(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }
static std::string u128s(u128 x) { if (!x) return "0"; std::string s; while (x) { s += char('0' + int(x % 10)); x /= 10; } std::reverse(s.begin(), s.end()); return s; }

// leaf of one node into the per-N histogram (host side)
template <int W> void hleaf(const Ctx<W>& c, const Nd<W>& s, std::vector<unsigned long long>& h) {
    int n = leafN2(c, s); if (n) h[n]++;
}
template <int W> void host_dfs(const Ctx<W>& c, const Nd<W>& s, std::vector<unsigned long long>& h, unsigned long long& nodes) {
    nodes++; hleaf(c, s, h);
    Bs<W> cc = cands(c, s);
    for (int wi = 0; wi < W; wi++) { uint64_t w = cc.w[wi]; while (w) { int b = wi * 64 + __builtin_ctzll(w); w &= w - 1; Nd<W> t; if (child(c, s, b, t)) host_dfs(c, t, h, nodes); } }
}

template <int W> void run_pivot(int m, int d, bool ratio, size_t ntasks, std::vector<unsigned long long>& h, unsigned long long& nodes, double& gpu_s) {
    int mm = m / d;
    Ctx<W> c; memset(&c, 0, sizeof(c)); c.m = m; c.d = d; c.ratio = ratio;
    for (int i = 0; i < m; i++) c.mask.set(i);
    for (int x = 1; x < m; x++) { int g = gcdi(x, m); if (g >= d) c.allowed.set(x); if (g == d) c.cls.set(x); if (x % d == 0) c.inz.set(x); }
    std::vector<Bs<W>> q((size_t)(m + 1) * m); for (auto& b : q) b.zero();
    std::vector<uint16_t> comp((size_t)(m + 1) * m, 0);
    for (int x = d; x < m; x += d) {
        for (int j = 1; j < mm; j++) comp[(size_t)j * d * m + x] = d * ((j * (x / d)) % mm);
        if (!ratio) continue;
        Bs<W> a; a.zero();
        for (int j = 2; j <= mm; j++) { if (j * d <= m) q[(size_t)j * d * m + x] = a; if (j < mm) a.set(d * ((j * (x / d)) % mm)); }
    }
    c.q = q.data(); c.comp = comp.data();
    // frontier
    std::vector<Nd<W>> front;
    for (int k = 1; k < mm; k++) {
        Nd<W> s; memset(&s, 0, sizeof(s));
        s.n.set(0); for (int j = 1; j <= k; j++) s.n.set((m - (j * d) % m) % m);
        s.supp.set(d); s.ustar = s.supp; s.sigma = (k * d) % m; s.last = d; s.mlast = k; s.k = k; s.r = 0; s.len = k; s.root = 1;
        front.push_back(s);
    }
    if (getenv("ZSG_HOST")) { for (auto& s : front) host_dfs(c, s, h, nodes); return; }
    while (!front.empty() && front.size() < ntasks) {
        std::vector<Nd<W>> nf;
        for (auto& s : front) {
            nodes++; hleaf(c, s, h);
            Bs<W> cc = cands(c, s);
            for (int wi = 0; wi < W; wi++) { uint64_t w = cc.w[wi]; while (w) { int b = wi * 64 + __builtin_ctzll(w); w &= w - 1; Nd<W> t; if (child(c, s, b, t)) nf.push_back(t); } }
        }
        front.swap(nf);
    }
    if (front.empty()) return;
    // initial work items: frontier nodes with their leaf counted here
    std::vector<Frame<W>> items; items.reserve(front.size());
    for (auto& s : front) { nodes++; hleaf(c, s, h); Frame<W> f; f.nd = s; f.c = cands(c, s); if (!f.c.empty()) items.push_back(f); }
    Ctx<W> dc = c;
    Bs<W>* dq; uint16_t* dcomp; Frame<W>* dbuf[2]; unsigned int *dnext, *dnout; unsigned long long *dh, *dn;
    // queue capacity: ZSG_CAP if set, else ~60% of free device memory over the two ping-pong buffers (spill allocated later
    // is ~blocks*WPB*SPILL frames; keep 25% of free memory for it and the rest)
    size_t fr = 0, tm = 0; CK(cudaMemGetInfo(&fr, &tm));
    unsigned long long capm = (unsigned long long)(fr * 0.30) / sizeof(Frame<W>);
    if (capm > 0xF0000000ull) capm = 0xF0000000ull;
    const unsigned int CAP = std::max<unsigned int>(getenv("ZSG_CAP") ? (unsigned int)atoll(getenv("ZSG_CAP")) : (unsigned int)capm, (unsigned int)items.size() + (1u << 20));
    if (getenv("ZSG_VERBOSE")) fprintf(stderr, "CAP=%u frames (%.2f GB per buffer)\n", CAP, CAP * (double)sizeof(Frame<W>) / 1e9);
    CK(cudaMalloc(&dq, q.size() * sizeof(Bs<W>))); CK(cudaMemcpy(dq, q.data(), q.size() * sizeof(Bs<W>), cudaMemcpyHostToDevice));
    CK(cudaMalloc(&dcomp, comp.size() * 2)); CK(cudaMemcpy(dcomp, comp.data(), comp.size() * 2, cudaMemcpyHostToDevice));
    for (int i = 0; i < 2; i++) CK(cudaMalloc(&dbuf[i], (size_t)CAP * sizeof(Frame<W>)));
    CK(cudaMemcpy(dbuf[0], items.data(), items.size() * sizeof(Frame<W>), cudaMemcpyHostToDevice));
    CK(cudaMalloc(&dnext, 4)); CK(cudaMalloc(&dnout, 4)); CK(cudaMalloc(&dh, NMAX * 8)); CK(cudaMalloc(&dn, 8));
    CK(cudaMemset(dh, 0, NMAX * 8)); CK(cudaMemset(dn, 0, 8));
    dc.q = dq; dc.comp = dcomp;
    int dev; CK(cudaGetDevice(&dev)); cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, dev));
    int threads = TPB; int blocks = p.multiProcessorCount * (getenv("ZSG_BPS") ? atoi(getenv("ZSG_BPS")) : 8);
    unsigned int nin = items.size(), budget = getenv("ZSG_BUDGET") ? atoi(getenv("ZSG_BUDGET")) : 1024;
    int cur = 0, rounds = 0;
    auto t0 = std::chrono::steady_clock::now();
    while (nin > 0) {
        CK(cudaMemset(dnext, 0, 4)); CK(cudaMemset(dnout, 0, 4));
        unsigned int tt = (unsigned int)blocks * threads;
        unsigned int bud = nin >= 4 * tt ? budget : std::max(32u, (unsigned int)((unsigned long long)budget * nin / (4ull * tt)));
        {
            size_t smb = (size_t)WPB * WCAP * sizeof(Frame<W>);
            static bool attr = false; if (!attr) { CK(cudaFuncSetAttribute(kern3<W>, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)smb)); attr = true; }
            // v4: launch only the blocks that can be resident at once (others would start only after the input is
            // exhausted and exit at once), so every spill stack belongs to a running warp
            static int occ = 0; if (!occ) { CK(cudaOccupancyMaxActiveBlocksPerMultiprocessor(&occ, kern3<W>, WPB * 32, smb)); if (occ < 1) occ = 1;
                if (getenv("ZSG_VERBOSE")) fprintf(stderr, "resident blocks/SM=%d SPILL=%d\n", occ, SPILL); }
            int b3 = p.multiProcessorCount * (getenv("ZSG_BPS") ? atoi(getenv("ZSG_BPS")) : occ);
            static Frame<W>* dspill = nullptr; static int spill_blocks = 0;
            if (spill_blocks < b3) { if (dspill) CK(cudaFree(dspill)); CK(cudaMalloc(&dspill, (size_t)b3 * WPB * SPILL * sizeof(Frame<W>))); spill_blocks = b3; }
            kern3<W><<<b3, WPB * 32, smb>>>(dc, dbuf[cur], nin, dnext, dbuf[1 - cur], dnout, CAP, bud * 32, dh, dn, dspill);
        }
        CK(cudaGetLastError()); CK(cudaDeviceSynchronize());
        CK(cudaMemcpy(&nin, dnout, 4, cudaMemcpyDeviceToHost));
        cur = 1 - cur; rounds++;
        { unsigned int gf = 0; CK(cudaMemcpyFromSymbol(&gf, g_fail, 4)); if (gf) { fprintf(stderr, "FATAL: frame dropped, out queue full (m=%d d=%d round %d); aborting early\n", m, d, rounds); exit(3); } }
        if (getenv("ZSG_VERBOSE")) { static auto tp = std::chrono::steady_clock::now(); auto tn = std::chrono::steady_clock::now(); fprintf(stderr, "  d=%d round %d next_items=%u dt=%.3f\n", d, rounds, nin, std::chrono::duration<double>(tn - tp).count()); tp = tn; }
    }
    gpu_s += std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::vector<unsigned long long> gh(NMAX); unsigned long long gn;
    CK(cudaMemcpy(gh.data(), dh, NMAX * 8, cudaMemcpyDeviceToHost)); CK(cudaMemcpy(&gn, dn, 8, cudaMemcpyDeviceToHost));
    { unsigned int gf = 0; CK(cudaMemcpyFromSymbol(&gf, g_fail, 4)); if (gf || (gn >> 62)) { fprintf(stderr, "FATAL: frame dropped, out queue full (m=%d d=%d); rerun with a larger ZSG_CAP or smaller budget\n", m, d); exit(3); } }
    for (int i = 0; i < NMAX; i++) h[i] += gh[i];
    nodes += gn;
    cudaFree(dq); cudaFree(dcomp); cudaFree(dbuf[0]); cudaFree(dbuf[1]); cudaFree(dnext); cudaFree(dnout); cudaFree(dh); cudaFree(dn);
}

#include "rfg_host.inc"
