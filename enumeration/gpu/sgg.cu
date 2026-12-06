// sgg: GPU subgroup-chain memo counter for F(m) = number of minimal zero-sum sequences over Z_m avoiding 0.
// Computes F(m) with the same levels and keys as the CPU memo cpu/src/bin/sgmemo.rs (for prime m it falls back to the
// orbit-reduced DFS). Relies on: PROOFS.md Lemmas 2, 3, 5, 6 (level 0), Lemma 10 (subgroup-chain memo: S1, S2, S4, S5,
// slicing), Lemmas 12-15 (GPU memo: level-0 dead-end filter, parent-side leaves, inline dense keys, bookkeeping B1-B9),
// Lemma 16 (sm < 90 slot claim) and Lemma 17 (full key table: the g_full patches P1/P2).
// Level 0: Lemma-6 ratio-rule DFS on Z_m minus pZ_m (warp-cooperative kernel as gpu/zsg.cu kern3); a node with
//   sigma in pZ_m emits key (N cap H, sigma) canonicalised under U(Z_{m/p}), weight phi(m/d) D / N(node).
// Level i >= 1: plain DFS from every key (roots read straight from the hash table), alphabet H_i minus H_{i+1};
//   emits keys for level i+1; the last level only sums weights at leaves.
// Keys: open-addressing GPU hash table, 128-bit key, 2 x u64 weight with carry. Slots are claimed with a 128-bit CAS on
//   sm >= 90 and with the two-step 64-bit protocol on sm < 90 (#if on __CUDA_ARCH__), so one source builds for sm_87
//   (Jetson AGX Orin) and sm_120 (RTX 5070 Ti). Slices by key hash.
// Every overflow sets g_fail (fatal: no value) or g_full (the slice is discarded and redone with more slices; a full table
//   stops inserting at once and the DFS abandons the pass, which never changes a counted value).
// Usage: sgg M | sgg LO HI [--slices S] [--tasks N] [-v] [--only]      (--only: composite m only)
// Output per m: m=M F=... nodes=... t=...s       Env: SGG_PROG=S progress line period (default 60 s).
// Build: nvcc -O3 -std=c++17 -arch=sm_120 -o sgg sgg.cu    (or -arch=sm_87)
#include <unistd.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <chrono>
#include <algorithm>
#include <cuda_runtime.h>

typedef unsigned long long u64;
typedef unsigned int u32;
typedef unsigned __int128 u128;
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { fprintf(stderr, "CUDA %s at %s:%d\n", cudaGetErrorString(e_), __FILE__, __LINE__); exit(2); } } while (0)

static const u64 DSC = 5342931457063200ull;   // lcm(1..40): common denominator of the weights 1/N
#define NMAXW 41

#ifndef SPILL
#define SPILL 8192       // per-warp global spill stack (frames)
#endif
#ifndef OUTCAP
#define OUTCAP (1u << 20)   // out queue (frames): tail dumps and pushes that fit neither stack nor spill
#endif
#ifndef WCAP
#define WCAP 32
#endif
#define DMAX 256                 // > depth of any DFS frame below its root (zero-sum-free length < m <= 240)
#define RTH (SPILL - DMAX)       // B9: wide gathers only while stack + spill <= RTH
static_assert(RTH >= 64, "SPILL too small for DMAX");
#ifndef WPB
#define WPB 4
#endif

#ifdef __CUDA_ARCH__
#define POPC(x) __popcll(x)
#define CTZ(x) (__ffsll((long long)(x)) - 1)
#else
#define POPC(x) __builtin_popcountll(x)
#define CTZ(x) __builtin_ctzll(x)
#endif

// ------------------------------------------------------------------ bitsets (from gpu/zsg.cu)
template <int W> struct Bs {
    u64 w[W];
    __host__ __device__ __forceinline__ void zero() { for (int i = 0; i < W; i++) w[i] = 0; }
    __host__ __device__ __forceinline__ bool has(int i) const {
        u64 v = 0; const int q = i >> 6;
#pragma unroll
        for (int j = 0; j < W; j++) v = (j == q) ? w[j] : v;
        return (v >> (i & 63)) & 1;
    }
    __host__ __device__ __forceinline__ void set(int i) {
        const int q = i >> 6; const u64 b = 1ull << (i & 63);
#pragma unroll
        for (int j = 0; j < W; j++) w[j] |= (j == q) ? b : 0ull;
    }
    __host__ __device__ __forceinline__ bool meets(const Bs& o) const { u64 a = 0; for (int i = 0; i < W; i++) a |= w[i] & o.w[i]; return a != 0; }
    __host__ __device__ __forceinline__ bool empty() const { u64 a = 0; for (int i = 0; i < W; i++) a |= w[i]; return a == 0; }
};
template <int W> __host__ __device__ __forceinline__ void shr_b(u64 (&v)[W], int s) {
    const int q = s >> 6, r = s & 63;
#pragma unroll
    for (int st = 1; st < W; st <<= 1) {
        const bool on = q & st;
#pragma unroll
        for (int i = 0; i < W; i++) { u64 src = (i + st < W) ? v[i + st] : 0ull; v[i] = on ? src : v[i]; }
    }
    if (q >= W) {
#pragma unroll
        for (int i = 0; i < W; i++) v[i] = 0;
    }
    if (r) {
#pragma unroll
        for (int i = 0; i < W; i++) { u64 nx = (i + 1 < W) ? v[i + 1] : 0ull; v[i] = (v[i] >> r) | (nx << (64 - r)); }
    }
}
template <int W> __host__ __device__ __forceinline__ void shl_b(u64 (&v)[W], int s) {
    const int q = s >> 6, r = s & 63;
#pragma unroll
    for (int st = 1; st < W; st <<= 1) {
        const bool on = q & st;
#pragma unroll
        for (int i = W - 1; i >= 0; i--) { u64 src = (i - st >= 0) ? v[i - st] : 0ull; v[i] = on ? src : v[i]; }
    }
    if (q >= W) {
#pragma unroll
        for (int i = 0; i < W; i++) v[i] = 0;
    }
    if (r) {
#pragma unroll
        for (int i = W - 1; i >= 0; i--) { u64 pv = (i - 1 >= 0) ? v[i - 1] : 0ull; v[i] = (v[i] << r) | (pv >> (64 - r)); }
    }
}
// {x - s mod m : x in a}
template <int W> __host__ __device__ __forceinline__ Bs<W> rot_down(const Bs<W>& a, int s, int m, const Bs<W>& mask) {
    u64 x[W], y[W];
#pragma unroll
    for (int i = 0; i < W; i++) { x[i] = a.w[i]; y[i] = a.w[i]; }
    shr_b<W>(x, s); shl_b<W>(y, m - s);
    Bs<W> o;
#pragma unroll
    for (int i = 0; i < W; i++) o.w[i] = (x[i] | y[i]) & mask.w[i];
    return o;
}
template <int W> __host__ __device__ __forceinline__ int popcB(const Bs<W>& c) { int p = 0; for (int i = 0; i < W; i++) p += POPC(c.w[i]); return p; }
template <int W> __host__ __device__ __forceinline__ u64 geword(int lo, int i) { int base = i * 64; return lo <= base ? ~0ull : (lo >= base + 64 ? 0ull : (~0ull << (lo - base))); }

// ------------------------------------------------------------------ fail flags, 128-bit helpers
__device__ u32 g_fail;   // fatal: frame dropped, table probe exhausted, weight index out of range, bad key
__device__ u32 g_full;
__device__ u64 g_prog;   // g_full patch P2: nodes visited so far (progress only, coarse)   // a key table passed its load limit: the run (slice) is discarded and redone with more slices
__host__ __device__ __forceinline__ void add128(u64& lo, u64& hi, u64 a0, u64 a1) { u64 t = lo + a0; hi += a1 + (t < lo); lo = t; }
__device__ __forceinline__ void ld128(const void* p, u64& lo, u64& hi) {
    asm volatile("{.reg .b128 t; ld.relaxed.gpu.global.b128 t, [%2]; mov.b128 {%0, %1}, t;}" : "=l"(lo), "=l"(hi) : "l"(p));
}
// ---- inline evaluation of dense keys (PROOFS.md Lemma 14): G_n(V, c) = leaves of the plain DFS over
// Z_n \ {0} from (V, c, last = 0) (Lemma 10 S3). Children lie outside V, so for |Z_n \ V| = k <= KINL the tree has
// depth <= k (prefix sums are distinct elements of Z_n \ V) and is evaluated in the lane. Returns G; sets ovf if the
// explicit stack would overflow (cannot happen by the depth bound; checked anyway).
#ifndef KINL
#define KINL 2
#endif
__device__ __forceinline__ u32 small_G(u64 v0, u64 v1, int c, int n, bool& ovf) {
    Bs<2> mask; mask.w[0] = n >= 64 ? ~0ull : ((1ull << n) - 1); mask.w[1] = n > 64 ? ((1ull << (n - 64)) - 1) : 0ull;
    Bs<2> N[KINL + 1], C[KINL + 1]; int S[KINL + 1];
    N[0].w[0] = v0; N[0].w[1] = v1; S[0] = c;
    C[0].w[0] = ~v0 & mask.w[0] & ~1ull; C[0].w[1] = ~v1 & mask.w[1];
    u32 cnt = 1;   // the root: E = {-c}
    int sp = 0;
    while (sp >= 0) {
        Bs<2>& cf = C[sp];
        int b;
        if (cf.w[0]) { b = CTZ(cf.w[0]); cf.w[0] &= cf.w[0] - 1; }
        else if (cf.w[1]) { b = 64 + CTZ(cf.w[1]); cf.w[1] &= cf.w[1] - 1; }
        else { sp--; continue; }
        Bs<2> rn = rot_down<2>(N[sp], b, n, mask);
        Bs<2> nn; nn.w[0] = N[sp].w[0] | rn.w[0]; nn.w[1] = N[sp].w[1] | rn.w[1];
        int s2 = S[sp] + b; s2 = s2 >= n ? s2 - n : s2;
        if (n - s2 >= b) cnt++;
        Bs<2> cc; cc.w[0] = ~nn.w[0] & mask.w[0] & geword<2>(b, 0); cc.w[1] = ~nn.w[1] & mask.w[1] & geword<2>(b, 1);
        if (!cc.empty()) {
            if (sp + 1 > KINL) { ovf = true; return 0; }
            N[sp + 1] = nn; C[sp + 1] = cc; S[sp + 1] = s2; sp++;
        }
    }
    return cnt;
}
__host__ __device__ __forceinline__ void mul128(u64 w0, u64 w1, u32 g, u64& r0, u64& r1) {   // (w1:w0) * g
    const u128 lo = (u128)w0 * g; r0 = (u64)lo; r1 = w1 * g + (u64)(lo >> 64);
}
__device__ __forceinline__ void atomicAdd128(u64* p, u64 a0, u64 a1) {   // exact: carry of the low word goes to the high word
    if (a0) { u64 o = atomicAdd(p, a0); if (o + a0 < o) a1++; }
    if (a1) atomicAdd(p + 1, a1);
}

// ------------------------------------------------------------------ canonical keys (PROOFS.md Lemma 10 S4)
// Key (V, c) over Z_n: c -> g = gcd(c, n), V -> numerically least uV over the units u with uc = g.
// Layout: bits 0..n-1 = V, bits n..n+6 = g, bit 127 = 1 (marks a used slot). n <= 120.
// pack (V, c) over Z_n: bits 0..n-1 = V, bits n..n+6 = c, bit 127 = 1. Raw (uncanonical) and canonical keys share it.
__host__ __device__ __forceinline__ void pack_key(int n, u64 b0, u64 b1, u64 g, u64& k0, u64& k1) {
    if (n >= 64) b1 |= g << (n - 64);
    else { b0 |= g << n; if (n > 57) b1 |= g >> (64 - n); }
    k0 = b0; k1 = b1 | (1ull << 63);
}
__host__ __device__ __forceinline__ void unpack_key(int n, u64 k0, u64 k1, u64& v0, u64& v1, int& c) {
    k1 &= ~(1ull << 63);
    if (n >= 64) { v0 = k0; v1 = k1 & ((1ull << (n - 64)) - 1); c = (int)(k1 >> (n - 64)); }
    else { v0 = k0 & ((1ull << n) - 1); v1 = 0; c = (int)((k0 >> n) | (n > 57 ? (k1 << (64 - n)) : 0ull)); }
}
// lst holds unit VALUES; x*u mod n is computed with the reciprocal M = ceil(2^32/n) (exact for x*u < 2^16, checked).
struct Canon { int n; u32 M; const uint8_t* perm; const uint16_t* lst; const uint16_t* lstart; const uint8_t* cg; };
__host__ __device__ __forceinline__ u32 mulmod_q(u32 a, u32 M) {   // floor(a / p) for M = ceil(2^32 / p), a < 2^16
#ifdef __CUDA_ARCH__
    return __umulhi(a, M);
#else
    return (u32)(((u64)a * M) >> 32);
#endif
}
__host__ __device__ __forceinline__ u32 mulmod_n(u32 a, u32 n, u32 M) {
#ifdef __CUDA_ARCH__
    const u32 q = __umulhi(a, M);
#else
    const u32 q = (u32)(((u64)a * M) >> 32);
#endif
    return a - q * n;
}
// u V as a bitset: permute whichever of V, Z_n \ V is smaller (u permutes Z_n, so u(Z_n \ V) = Z_n \ uV)
__host__ __device__ __forceinline__ void permute(u64 v0, u64 v1, int n, u32 M, u32 u, bool comp, u64 m0, u64 m1, u64& r0, u64& r1) {
    r0 = 0; r1 = 0;
    u64 w = v0;
    while (w) { const u32 x = CTZ(w); w &= w - 1; const u32 y = mulmod_n(x * u, n, M); const u64 bit = 1ull << (y & 63); r0 |= y < 64 ? bit : 0ull; r1 |= y < 64 ? 0ull : bit; }
    w = v1;
    while (w) { const u32 x = 64 + CTZ(w); w &= w - 1; const u32 y = mulmod_n(x * u, n, M); const u64 bit = 1ull << (y & 63); r0 |= y < 64 ? bit : 0ull; r1 |= y < 64 ? 0ull : bit; }
    if (comp) { r0 = ~r0 & m0; r1 = ~r1 & m1; }
}
__host__ __device__ __forceinline__ void canon_key(const Canon& C, u64 v0, u64 v1, int c, u64& k0, u64& k1) {
    const int n = C.n;
    u64 b0 = ~0ull, b1 = ~0ull;
    const int a = C.lstart[c], e = C.lstart[c + 1];
    const u64 m0 = n >= 64 ? ~0ull : ((1ull << n) - 1), m1 = n > 64 ? ((1ull << (n - 64)) - 1) : 0ull;
    const bool comp = 2 * (POPC(v0) + POPC(v1)) > n;
    if (comp) { v0 = ~v0 & m0; v1 = ~v1 & m1; }
    for (int i = a; i < e; i++) {
        u64 r0, r1;
        permute(v0, v1, n, C.M, C.lst[i], comp, m0, m1, r0, r1);
        if (r1 < b1 || (r1 == b1 && r0 < b0)) { b0 = r0; b1 = r1; }
    }
    pack_key(n, b0, b1, C.cg[c], k0, k1);
}
static int gcdi(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }
static int spf(int n) { for (int p = 2; p * p <= n; p++) if (n % p == 0) return p; return n; }
static int phi(int n) { if (n == 1) return 1; int c = 0; for (int x = 1; x < n; x++) if (gcdi(x, n) == 1) c++; return c; }
struct CanonH {
    int n; u32 M; std::vector<uint8_t> perm, cg; std::vector<uint16_t> lst, lstart;
    uint8_t *dperm = nullptr, *dcg = nullptr; uint16_t *dlst = nullptr, *dlstart = nullptr;
    explicit CanonH(int n_) : n(n_) {
        if (n > 120) { fprintf(stderr, "key packing needs n <= 120\n"); exit(5); }
        std::vector<int> units; for (int u = 1; u < n; u++) if (gcdi(u, n) == 1) units.push_back(u);
        perm.resize(units.size() * n);
        for (size_t i = 0; i < units.size(); i++) for (int x = 0; x < n; x++) perm[i * n + x] = (uint8_t)((x * units[i]) % n);
        cg.resize(n + 1); lstart.resize(n + 2);
        for (int c = 0; c < n; c++) {
            lstart[c] = (uint16_t)lst.size(); cg[c] = (uint8_t)gcdi(c, n);
            if (c == 0) continue;
            for (size_t i = 0; i < units.size(); i++) if ((units[i] * c) % n == cg[c]) lst.push_back((uint16_t)units[i]);
            if (lstart[c] == lst.size()) { fprintf(stderr, "canon: empty coset\n"); exit(5); }
        }
        lstart[n] = lstart[n + 1] = (uint16_t)lst.size();
        M = (u32)((((u64)1 << 32) + n - 1) / n);
        for (u32 a = 0; a < (1u << 16); a++) if (mulmod_n(a, n, M) != a % n) { fprintf(stderr, "mulmod check failed n=%d a=%u\n", n, a); exit(5); }
        CK(cudaMalloc(&dperm, perm.size())); CK(cudaMemcpy(dperm, perm.data(), perm.size(), cudaMemcpyHostToDevice));
        CK(cudaMalloc(&dcg, cg.size())); CK(cudaMemcpy(dcg, cg.data(), cg.size(), cudaMemcpyHostToDevice));
        CK(cudaMalloc(&dlst, lst.size() * 2 + 2)); CK(cudaMemcpy(dlst, lst.data(), lst.size() * 2, cudaMemcpyHostToDevice));
        CK(cudaMalloc(&dlstart, lstart.size() * 2)); CK(cudaMemcpy(dlstart, lstart.data(), lstart.size() * 2, cudaMemcpyHostToDevice));
    }
    ~CanonH() { cudaFree(dperm); cudaFree(dcg); cudaFree(dlst); cudaFree(dlstart); }
    Canon host() const { return Canon{n, M, perm.data(), lst.data(), lstart.data(), cg.data()}; }
    Canon dev() const { return Canon{n, M, dperm, dlst, dlstart, dcg}; }
};

// ------------------------------------------------------------------ key table
__host__ __device__ __forceinline__ u64 mixk(u64 a, u64 b) {
    u64 h = (a ^ (b * 0x9e3779b97f4a7c15ull)) * 0xff51afd7ed558ccdull; h ^= h >> 33; h *= 0xc4ceb9fe1a85ec53ull; return h ^ (h >> 33);
}
__host__ __device__ __forceinline__ u32 slice_of(u64 h, u32 nsl) { return (u32)(((h & 0xffffffffull) * nsl) >> 32); }
struct Tab { ulonglong2* keys; u64 cap, limit; u64* cnt; u32 nsl, sl, dbg, pad; };   // slot i: keys[2i] = key, keys[2i+1] = weight
#ifdef __CUDA_ARCH__
__device__ __forceinline__ u64 umulhi(u64 a, u64 b) { return __umul64hi(a, b); }
#else
static inline u64 umulhi(u64 a, u64 b) { return (u64)(((u128)a * b) >> 64); }
#endif
__device__ __forceinline__ void tab_add(const Tab& T, u64 k0, u64 k1, u64 w0, u64 w1) {
    if (*(volatile u32*)&g_full) return;   // g_full patch P1: slice already discarded; avoid O(cap) probes in a 100%-full table
    const u64 h = mixk(k0, k1);
    if (T.nsl > 1 && slice_of(h, T.nsl) != T.sl) return;
    u64 i = umulhi(h, T.cap);
    for (u64 pr = 0; pr < T.cap; pr++) {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ < 900 || defined(SGG_CLAIM64))   // -DSGG_CLAIM64 forces it (tests)
        // sm < 90 has no 128-bit CAS. Claim protocol (PROOFS.md Lemma 16): hi word 0 -> SLOT_LOCK (=1, never a used
        // hi word, which has bit 63 set) by 64-bit CAS; the owner stores lo, fences, then publishes hi = k1.
        // Readers wait while hi == SLOT_LOCK, then fence and read lo, so they never see a published hi with a stale lo.
        volatile u64* sk = (volatile u64*)&T.keys[2 * i];
        u64 s1 = sk[1], s0;
        if (s1 == 0) {
            u64 prev = atomicCAS((unsigned long long*)&sk[1], 0ull, 1ull);
            if (prev == 0) {
                sk[0] = k0; __threadfence(); atomicExch((unsigned long long*)&sk[1], (unsigned long long)k1);
                u64 c = atomicAdd(T.cnt, 1ull); if (c + 1 >= T.limit) atomicOr(&g_full, 1u); atomicAdd128((u64*)&T.keys[2 * i + 1], w0, w1); return;
            }
            s1 = prev;
        }
        while (s1 == 1ull) s1 = sk[1];
        __threadfence(); s0 = sk[0];
#else
        u64 s0, s1; ld128(&T.keys[2 * i], s0, s1);
        if (s1 == 0) {   // empty slot (used slots have bit 127 set): claim it
            u128 old = atomicCAS((u128*)&T.keys[2 * i], (u128)0, ((u128)k1 << 64) | k0);
            s0 = (u64)old; s1 = (u64)(old >> 64);
            if (s1 == 0) { u64 c = atomicAdd(T.cnt, 1ull); if (c + 1 >= T.limit) atomicOr(&g_full, 1u); atomicAdd128((u64*)&T.keys[2 * i + 1], w0, w1); return; }
        }
#endif
        if (s0 == k0 && s1 == k1) { atomicAdd128((u64*)&T.keys[2 * i + 1], w0, w1); return; }
        if (++i == T.cap) i = 0;
    }
    atomicOr(&g_fail, 2u);
}

// ------------------------------------------------------------------ level 0 (Lemma 6 ratio rule, alphabet outside H)
template <int W> struct Nd {
    Bs<W> n, supp, ustar, forb;
    uint16_t sigma, last, mlast, k, r, len; uint8_t root, pad;
};
template <int W> struct F0 { Nd<W> nd; Bs<W> c; };
template <int W> struct C0 {
    int m, d, p;
    Bs<W> mask, allowed, cls, inz, pmask;
    const Bs<W>* q;       // q[r*m + x]
    const uint16_t* comp; // comp[r*m + x]
    const uint8_t* cdiv;  // cdiv[x] = x/p if p | x else 255 (x < 256)
    const u64* wtab;      // wtab[N] = phi(m/d) D / N, N < NMAXW
    Canon cn; Tab tab;
};
struct Acc { u64 nodes, emits, s0, s1, inl; };
struct Em { u64 k0, k1, w0, w1; bool has; };   // a raw emission (key not yet canonical)
template <int W> __host__ __device__ __forceinline__ int wcount(const C0<W>& c, int r, const Bs<W>& ustar, const Bs<W>& supp) {
    if (r == 0) return 1;
    int n = 0;
    for (int wi = 0; wi < W; wi++) { u64 w = ustar.w[wi]; while (w) { int x = wi * 64 + CTZ(w); w &= w - 1; if (supp.has(c.comp[r * c.m + x])) n++; } }
    return n;
}
template <int W> __host__ __device__ __forceinline__ int leafN2(const C0<W>& c, const Nd<W>& s) {
    int m = c.m, g = m - s.sigma, last = s.last;
    if (g < last || !c.allowed.has(g)) return 0;
    if (s.root && g == c.d) return 0;
    int r = s.r; Bs<W> ustar = s.ustar, supp = s.supp;
    if (g == last) {
        if (c.cls.has(g)) {
            int cm = s.mlast + 1;
            if (cm > s.k) return 0;
            if (cm == s.k) { if (supp.meets(c.q[r * m + g])) return 0; ustar.set(g); }
        }
    } else {
        if (c.inz.has(g)) { if (r == 0) r = g; else if (s.forb.has(g)) return 0; }
        if (c.cls.has(g) && s.k == 1) { if (s.supp.meets(c.q[r * m + g])) return 0; ustar.set(g); }
        supp.set(g);
    }
    return wcount(c, r, ustar, supp);
}
template <int W> __host__ __device__ __forceinline__ bool child0(const C0<W>& c, const Nd<W>& s, int b, Nd<W>& t) {
    int m = c.m; t = s; t.root = 0; t.len++;
    int last = s.last;
    if (b == last) {
        t.mlast++;
        if (c.cls.has(b)) {
            if (t.mlast > s.k) return false;
            if (t.mlast == s.k) { Bs<W> qb = c.q[s.r * m + b]; if (s.supp.meets(qb)) return false; t.ustar.set(b); for (int i = 0; i < W; i++) t.forb.w[i] |= qb.w[i]; }
        }
    } else {
        if (c.inz.has(b)) {
            if (s.r == 0) { t.r = b; t.forb = c.q[b * m + c.d]; }
            else if (s.forb.has(b)) return false;
        }
        t.last = b; t.mlast = 1;
        if (c.cls.has(b) && s.k == 1) { Bs<W> qb = c.q[t.r * m + b]; if (s.supp.meets(qb)) return false; t.ustar.set(b); for (int i = 0; i < W; i++) t.forb.w[i] |= qb.w[i]; }
        t.supp.set(b);
    }
    Bs<W> rn = rot_down(s.n, b, m, c.mask);
    for (int i = 0; i < W; i++) t.n.w[i] = s.n.w[i] | rn.w[i];
    int sg = s.sigma + b; t.sigma = sg >= m ? sg - m : sg;
    return true;
}
#ifndef DE0_K
#define DE0_K 3          // PROOFS.md Lemma 12 (Lemma 9 + "emits nothing"); 0 = off
#endif
#ifdef __CUDA_ARCH__
#define CLZ(x) __clzll((long long)(x))
#else
#define CLZ(x) __builtin_clzll(x)
#endif
template <int W> __host__ __device__ __forceinline__ Bs<W> cands0(const C0<W>& c, const Nd<W>& s) {
    int lo = s.last + 1; Bs<W> o;
    for (int i = 0; i < W; i++) o.w[i] = c.allowed.w[i] & ~s.n.w[i] & ~s.forb.w[i] & geword<W>(lo, i);
    if (!s.root && !s.n.has(s.last)) o.set(s.last);
#if DE0_K > 0
    if (o.empty()) return o;
    // the DE0_K largest candidates b: drop b if (i) (g - b mod m) < b, (ii) b + x in N for all candidates x >= b,
    // (iii) sigma + b notin pZ_m (S.b emits nothing)
    const int m = c.m, g = m - s.sigma;
    Bs<W> rem = o; int x[DE0_K];
#pragma unroll
    for (int j = 0; j < DE0_K; j++) {
        int xx = -1;
#pragma unroll
        for (int i = 0; i < W; i++) xx = rem.w[i] ? i * 64 + 63 - CLZ(rem.w[i]) : xx;
        x[j] = xx;
        const int q = xx >> 6; const u64 bit = 1ull << (xx & 63);
#pragma unroll
        for (int i = 0; i < W; i++) rem.w[i] &= (i == q && xx >= 0) ? ~bit : ~0ull;
    }
#pragma unroll
    for (int j = 0; j < DE0_K; j++) {
        const int b = x[j];
        int gb = g - b; gb = gb < 0 ? gb + m : gb;
        int sb = s.sigma + b; sb = sb >= m ? sb - m : sb;
        bool live = (b < 0) || (gb >= b) || c.pmask.has(sb);
#pragma unroll
        for (int i = 0; i <= j; i++) { int t = b + x[i]; t = t >= m ? t - m : t; live |= (b >= 0) && !s.n.has(t); }
        const int q = b >> 6; const u64 bit = live ? 0ull : (1ull << (b & 63));
#pragma unroll
        for (int i = 0; i < W; i++) o.w[i] &= (i == q) ? ~bit : ~0ull;
    }
#endif
    return o;
}
// pext of N at the multiples of p: V bit j = N bit (j p), j < nv = n/p.
__host__ __device__ __forceinline__ u64 even_bits(u64 x) {   // bits 0,2,4,.. of x -> bits 0..31
    x &= 0x5555555555555555ull;
    x = (x | (x >> 1)) & 0x3333333333333333ull; x = (x | (x >> 2)) & 0x0f0f0f0f0f0f0f0full;
    x = (x | (x >> 4)) & 0x00ff00ff00ff00ffull; x = (x | (x >> 8)) & 0x0000ffff0000ffffull;
    return (x | (x >> 16)) & 0xffffffffull;
}
template <int W> __host__ __device__ __forceinline__ void pextp(const Bs<W>& n, const Bs<W>& pm, int p, int nv, u64& v0, u64& v1) {
    if (p == 2) {   // word i holds V bits 32i..32i+31
        u64 e[4] = {0, 0, 0, 0};
#pragma unroll
        for (int i = 0; i < W; i++) e[i] = even_bits(n.w[i]);
        v0 = e[0] | (e[1] << 32); v1 = e[2] | (e[3] << 32);
        return;
    }
    // iterate over the smaller of {multiples of p in N}, {multiples of p not in N}
    int pc = 0;
#pragma unroll
    for (int i = 0; i < W; i++) pc += POPC(n.w[i] & pm.w[i]);
    const bool comp = 2 * pc > nv;
    const u32 Mp = (u32)((((u64)1 << 32) + p - 1) / p);
    u64 r0 = 0, r1 = 0;
#pragma unroll
    for (int i = 0; i < W; i++) {
        u64 w = (comp ? ~n.w[i] : n.w[i]) & pm.w[i];
        while (w) { const u32 x = i * 64 + CTZ(w); w &= w - 1; const u32 j = mulmod_q(x, Mp); const u64 bit = 1ull << (j & 63); r0 |= j < 64 ? bit : 0ull; r1 |= j < 64 ? 0ull : bit; }
    }
    if (comp) { r0 = ~r0 & (nv >= 64 ? ~0ull : ((1ull << nv) - 1)); r1 = ~r1 & (nv > 64 ? ((1ull << (nv - 64)) - 1) : 0ull); }
    v0 = r0; v1 = r1;
}
static std::vector<u64> g_hemit;   // host-side emissions of the frontier (k0, k1, w0, w1)
template <int W> __host__ __device__ __forceinline__ void visit0(const C0<W>& c, const Nd<W>& t, Acc& a, Em& em) {
    a.nodes++;
    const int cq = c.cdiv[t.sigma];
    if (cq != 255) {   // sigma in H: emit key (N cap H, sigma/p) with weight phi(m/d) D / N(t); no type-B leaf
        const int n = wcount(c, t.r, t.ustar, t.supp);
        u64 v0, v1, k0, k1;
        pextp(t.n, c.pmask, c.p, c.cn.n, v0, v1);
        if (n <= 0 || n >= NMAXW || cq == 0) {
#ifdef __CUDA_ARCH__
            atomicOr(&g_fail, 4u); return;
#else
            fprintf(stderr, "FATAL: weight index %d / c=%d out of range\n", n, cq); exit(3);
#endif
        }
#ifdef __CUDA_ARCH__
        if (c.cn.n - POPC(v0) - POPC(v1) <= KINL) {
            bool ovf = false; const u32 G = small_G(v0, v1, cq, c.cn.n, ovf);
            if (ovf) atomicOr(&g_fail, 32u);
            u64 r0, r1; mul128(c.wtab[n], 0, G, r0, r1); add128(a.s0, a.s1, r0, r1); a.inl++;
            return;
        }
#endif
        a.emits++;
#ifdef __CUDA_ARCH__
        pack_key(c.cn.n, v0, v1, cq, em.k0, em.k1); em.w0 = c.wtab[n]; em.w1 = 0; em.has = true;
#else
        canon_key(c.cn, v0, v1, cq, k0, k1);
        g_hemit.push_back(k0); g_hemit.push_back(k1); g_hemit.push_back(c.wtab[n]); g_hemit.push_back(0);
#endif
        return;
    }
    const int n = leafN2(c, t);
    if (n) {
        if (n >= NMAXW) {
#ifdef __CUDA_ARCH__
            atomicOr(&g_fail, 4u); return;
#else
            fprintf(stderr, "FATAL: weight index %d out of range\n", n); exit(3);
#endif
        }
        add128(a.s0, a.s1, c.wtab[n], 0);
    }
}
// generic interface for the warp kernel
template <int W> __device__ __forceinline__ bool kchild(const C0<W>& c, const F0<W>& f, int b, F0<W>& t) { return child0(c, f.nd, b, t.nd); }
template <int W> __device__ __forceinline__ void kvisit(const C0<W>& c, F0<W>& t, Acc& a, Em& em) { visit0(c, t.nd, a, em); t.c = cands0(c, t.nd); }
template <int W> __device__ __forceinline__ bool kroot(const C0<W>&, u64, F0<W>&, Acc&, Em&) { return false; }

// ------------------------------------------------------------------ levels >= 1 (plain DFS, PROOFS.md Lemma 10 S3)
template <int W> struct F1 { Bs<W> n, c; u64 w0, w1; uint16_t sigma, last, pad0, pad1; };
template <int W> struct C1 {
    int n, p2;              // group order; p2 = least prime of n (0: last level, nothing emitted)
    u32 Mp2;                // ceil(2^32 / p2)
    Bs<W> mask, allowed, pmask;
    const uint8_t* cdiv;    // x -> x/p2 or 255
    Canon cn; Tab tab;      // output keys (level i+1)
    const ulonglong2* ikeys;   // input table (roots)
};
#ifndef DE1_K
#define DE1_K 3          // PROOFS.md Lemma 13; DE1_K=0 restores the plain per-node leaf test
#endif
template <int W> __device__ __forceinline__ void visit1(const C1<W>& c, F1<W>& t, Acc& a, Em& em, bool root) {
    a.nodes++;
    const int cq = c.p2 ? c.cdiv[t.sigma] : 255;
    if (cq != 255) {
        u64 v0, v1;
        pextp(t.n, c.pmask, c.p2, c.cn.n, v0, v1);
        if (cq == 0) { atomicOr(&g_fail, 8u); return; }
        if (c.cn.n - POPC(v0) - POPC(v1) <= KINL) {
            bool ovf = false;
            const u32 G = small_G(v0, v1, cq, c.cn.n, ovf);
            if (ovf) atomicOr(&g_fail, 32u);
            u64 r0, r1; mul128(t.w0, t.w1, G, r0, r1); add128(a.s0, a.s1, r0, r1); a.inl++;
        } else {
        a.emits++;
        pack_key(c.cn.n, v0, v1, cq, em.k0, em.k1); em.w0 = t.w0; em.w1 = t.w1; em.has = true;
        }
    }
#if DE1_K == 0
    else if (c.n - t.sigma >= t.last) add128(a.s0, a.s1, t.w0, t.w1);
    for (int i = 0; i < W; i++) t.c.w[i] = c.allowed.w[i] & ~t.n.w[i] & geword<W>(t.last, i);
#else
    else if (root) add128(a.s0, a.s1, t.w0, t.w1);   // the root's own leaf (n - sigma >= 0 = last); other nodes: in the parent
    const int n = c.n, sg = t.sigma, g = n - sg;
    Bs<W> cc;
    for (int i = 0; i < W; i++) cc.w[i] = c.allowed.w[i] & ~t.n.w[i] & geword<W>(t.last, i);
    // Claim (a): leaf children = cc n LM(g) n {x : sigma + x notin H'};  LM(g) = [1, g/2] u (g, (g+n)/2]
    Bs<W> em_x;   // {x : sigma + x in H'} = {x == -sigma mod p2} = pmask shifted up by (-sigma mod p2)
    if (c.p2) {
        const int r = (int)(sg - mulmod_q(sg, c.Mp2) * c.p2), sh = r ? c.p2 - r : 0;
        u64 v[W];
#pragma unroll
        for (int i = 0; i < W; i++) v[i] = c.pmask.w[i];
        shl_b<W>(v, sh);
#pragma unroll
        for (int i = 0; i < W; i++) em_x.w[i] = v[i];
    } else em_x.zero();
    int nl = 0;
    const int h1 = g / 2, h2lo = g + 1, h2hi = (g + n) / 2;
#pragma unroll
    for (int i = 0; i < W; i++) {
        const u64 lm = (~geword<W>(h1 + 1, i)) | (geword<W>(h2lo, i) & ~geword<W>(h2hi + 1, i));
        nl += POPC(cc.w[i] & lm & ~em_x.w[i]);
    }
    if (nl) { u64 r0, r1; mul128(t.w0, t.w1, (u32)nl, r0, r1); add128(a.s0, a.s1, r0, r1); }
    // Claim (b): drop the DE1_K largest candidates x that emit nothing and have no child
    {
        Bs<W> rem = cc; int x[DE1_K];
#pragma unroll
        for (int j = 0; j < DE1_K; j++) {
            int xx = -1;
#pragma unroll
            for (int i = 0; i < W; i++) xx = rem.w[i] ? i * 64 + 63 - __clzll((long long)rem.w[i]) : xx;
            x[j] = xx;
            const int q = xx >> 6; const u64 bit = 1ull << (xx & 63);
#pragma unroll
            for (int i = 0; i < W; i++) rem.w[i] &= (i == q && xx >= 0) ? ~bit : ~0ull;
        }
#pragma unroll
        for (int j = 0; j < DE1_K; j++) {
            const int b = x[j];
            bool live = (b < 0) || em_x.has(b & 255);
#pragma unroll
            for (int i = 0; i <= j; i++) { int s2 = b + x[i]; s2 = s2 >= n ? s2 - n : s2; live |= (b >= 0) && !t.n.has(s2); }
            const int q = b >> 6; const u64 bit = live ? 0ull : (1ull << (b & 63));
#pragma unroll
            for (int i = 0; i < W; i++) cc.w[i] &= (i == q) ? ~bit : ~0ull;
        }
    }
    t.c = cc;
#endif
}
template <int W> __device__ __forceinline__ bool kchild(const C1<W>& c, const F1<W>& f, int b, F1<W>& t) {
    Bs<W> rn = rot_down(f.n, b, c.n, c.mask);
    for (int i = 0; i < W; i++) t.n.w[i] = f.n.w[i] | rn.w[i];
    int sg = f.sigma + b; t.sigma = sg >= c.n ? sg - c.n : sg; t.last = b; t.w0 = f.w0; t.w1 = f.w1;
    return true;
}
template <int W> __device__ __forceinline__ void kvisit(const C1<W>& c, F1<W>& t, Acc& a, Em& em) { visit1(c, t, a, em, false); }
// root frame from table slot i: N = V, sigma = c, last = 0
template <int W> __device__ __forceinline__ bool kroot(const C1<W>& c, u64 i, F1<W>& t, Acc& a, Em& em) {
    u64 k0, k1; ld128(&c.ikeys[2 * i], k0, k1);
    if (k1 == 0) return false;
    const int n = c.n;
    u64 v0, v1; int cc;
    unpack_key(n, k0, k1, v0, v1, cc);
    t.n.zero(); t.n.w[0] = v0; if (W > 1) t.n.w[W > 1 ? 1 : 0] = v1;
    t.sigma = cc; t.last = 0; t.w0 = c.ikeys[2 * i + 1].x; t.w1 = c.ikeys[2 * i + 1].y;
    if (cc <= 0 || cc >= n || !(v0 & 1)) { atomicOr(&g_fail, 16u); return false; }
    visit1(c, t, a, em, true);
    return true;
}

// ------------------------------------------------------------------ warp-cooperative DFS (gpu/zsg.cu kern3 with
// OVSP + PGATHER + TAILDUMP). Each warp owns a LIFO stack of frames (shared memory, WCAP) plus a global spill stack.
// A step gives each lane one (frame, candidate) pair from the top frames; the lane builds the child, visits it
// (emission / leaf), and children with candidates are pushed. Work sources: `in` frames, then table slots (roots).
// When all input is used up, a warp that has spent its budget dumps its stack + spill to `out` (next round).
// Every frame is stored exactly once (stack, spill or out); a frame that cannot be stored sets g_fail.
__device__ __forceinline__ int nth_bit64(u64 w, int n) { for (int j = 0; j < n; j++) w &= w - 1; return __ffsll((long long)w) - 1; }
template <int W> __device__ __forceinline__ int nth_bit(const Bs<W>& c, int n) {
    for (int i = 0; i < W; i++) { int pc = __popcll(c.w[i]); if (n < pc) return i * 64 + nth_bit64(c.w[i], n); n -= pc; }
    return -1;
}
// ---- per-warp combining cache of raw emissions (global memory, private to the warp; PROOFS.md Lemma 15, B7).
// Direct-mapped on a hash of the raw key; a key is canonicalised and added to the table only when it is evicted or
// flushed at the end of the kernel. canon() is a function of the raw key, so combining before it is exact.
#ifndef WCS
#define WCS 1024
#endif
struct CEnt { u64 k0, k1, w0, w1; };
template <class Cx> __device__ __forceinline__ void emit_final(const Cx& c, u64 r0, u64 r1, u64 w0, u64 w1) {
    u64 v0, v1, k0, k1; int cq;
    unpack_key(c.cn.n, r0, r1, v0, v1, cq);
    canon_key(c.cn, v0, v1, cq, k0, k1);
    tab_add(c.tab, k0, k1, w0, w1);
}
// all 32 lanes call this (converged); lanes with em.has insert their emission
// evicted entries go to the warp's buffer eb (EBN entries, nev warp-uniform) and are canonicalised 32 at a time,
// one per lane, so the canon and table work runs with all lanes active
#define EBN 64
template <class Cx> __device__ __forceinline__ void wc_insert(const Cx& c, CEnt* wc, CEnt* eb, int& nev, const Em& em, int lane) {
    bool pend = em.has;
    u32 slot = pend ? (u32)(mixk(em.k0, em.k1) >> 40) & (WCS - 1) : 0u;
    while (__any_sync(0xffffffffu, pend)) {
        const u32 key = pend ? slot : (0x80000000u | lane);
        const u32 grp = __match_any_sync(0xffffffffu, key);
        if (pend && __ffs(grp) - 1 == lane) {   // one lane per slot per iteration: exclusive access
            CEnt& e = wc[slot];
            if (e.k0 == em.k0 && e.k1 == em.k1) { add128(e.w0, e.w1, em.w0, em.w1); pend = false; }
        }
        __syncwarp();
        // leaders that miss: evict the old entry (if any) into eb, then take the slot
        const u32 grp2 = __match_any_sync(0xffffffffu, pend ? slot : (0x80000000u | lane));   // all lanes execute it
        const bool lead = pend && __ffs(grp2) - 1 == lane;
        bool ev = false;
        if (lead) ev = wc[slot].k1 != 0;
        const u32 evm = __ballot_sync(0xffffffffu, ev);
        if (ev) eb[nev + __popc(evm & ((1u << lane) - 1))] = wc[slot];
        __syncwarp();
        if (lead) { CEnt& e = wc[slot]; e.k0 = em.k0; e.k1 = em.k1; e.w0 = em.w0; e.w1 = em.w1; pend = false; }
        nev += __popc(evm);
        if (nev >= 32) {
            __syncwarp();
            const CEnt x = eb[nev - 32 + lane];
            emit_final(c, x.k0, x.k1, x.w0, x.w1);
            nev -= 32;
        }
        __syncwarp();
    }
}
template <class Cx, class Fr, int W>
__global__ void __launch_bounds__(WPB * 32) wdfs(Cx c, const Fr* in, u32 nin, u32* next, u64 nslots, u64* nextslot,
                                                 Fr* out, u32* nout, u32 outcap, u32 budget, Fr* spill, u64* gacc, CEnt* wcache) {
    extern __shared__ unsigned char smem[];
    const int lane = threadIdx.x & 31, wid = threadIdx.x >> 5;
    Fr* stk = reinterpret_cast<Fr*>(smem) + wid * WCAP;
    Fr* spl = spill + (size_t)(blockIdx.x * WPB + wid) * SPILL;
    CEnt* wc = wcache + (size_t)(blockIdx.x * WPB + wid) * (WCS + EBN);   // zeroed before the launch
    CEnt* eb = wc + WCS; int nev = 0;
    int sdepth = 0, top = 0;
    u64 wnodes = 0;
    Acc acc = {0, 0, 0, 0};
    bool fail = false;
    u32 piter = 0; u64 pnodes = 0;
    while (true) {
        if (++piter >= 1024) {   // g_full patch P2: progress + abandon a discarded slice
            piter = 0; u32 fu = 0;
            if (lane == 0) { atomicAdd(&g_prog, pnodes); fu = *(volatile u32*)&g_full; }
            pnodes = 0;
            if (__shfl_sync(0xffffffffu, fu, 0)) break;
        }
        if (top == 0 && sdepth > 0) {
            const int h = min(sdepth, WCAP / 2);
            const u32* src = reinterpret_cast<const u32*>(&spl[sdepth - h]);
            u32* dst = reinterpret_cast<u32*>(stk);
            for (int i = lane; i < (int)(h * sizeof(Fr) / 4); i += 32) dst[i] = src[i];
            __syncwarp();
            sdepth -= h; top = h;
        }
        if (top == 0) {
            u32 t = 0;
            if (lane == 0) t = atomicAdd(next, 1u);
            t = __shfl_sync(0xffffffffu, t, 0);
            if (t < nin) {
                const u32* src = reinterpret_cast<const u32*>(&in[t]);
                u32* dst = reinterpret_cast<u32*>(&stk[0]);
                for (int i = lane; i < (int)(sizeof(Fr) / 4); i += 32) dst[i] = src[i];
                __syncwarp();
                top = 1; wnodes = 0;
                continue;
            }
            if (nslots == 0) break;
            u64 s = 0;
            if (lane == 0) s = atomicAdd(nextslot, 32ull);
            s = __shfl_sync(0xffffffffu, s, 0);
            if (s >= nslots) break;
            Fr t1; bool push = false; Em em; em.has = false;
            if (s + lane < nslots && kroot(c, s + lane, t1, acc, em)) push = !t1.c.empty();
            __syncwarp();
            wc_insert(c, wc, eb, nev, em, lane);
            const u32 pm = __ballot_sync(0xffffffffu, push);
            if (push) stk[__popc(pm & ((1u << lane) - 1))] = t1;
            __syncwarp();
            top = __popc(pm); wnodes = 0;
            continue;
        }
        if (top >= WCAP && sdepth + WCAP / 2 <= SPILL) {   // full shared stack: move its bottom half to the spill stack
            const int h = WCAP / 2;
            {
                const u32* src = reinterpret_cast<const u32*>(stk);
                u32* dst = reinterpret_cast<u32*>(&spl[sdepth]);
                for (int i = lane; i < (int)(h * sizeof(Fr) / 4); i += 32) dst[i] = src[i];
            }
            __syncwarp();
            {
                const u32* src = reinterpret_cast<const u32*>(&stk[h]);
                u32* dst = reinterpret_cast<u32*>(stk);
                for (int i = lane; i < (int)((WCAP - h) * sizeof(Fr) / 4); i += 32) dst[i] = src[i];
            }
            __syncwarp();
            sdepth += h; top -= h;
        }
        bool dump_now = top == WCAP;
        if (!dump_now && wnodes >= budget) {
            u32 nx = 0; u64 ns = 0;
            if (lane == 0) { nx = *(volatile u32*)next; ns = *(volatile u64*)nextslot; }
            nx = __shfl_sync(0xffffffffu, nx, 0); ns = __shfl_sync(0xffffffffu, ns, 0);
            dump_now = nx >= nin && ns >= nslots;
        }
        if (dump_now) {
            u32 base = 0, got = 0;
            const u32 need = top + sdepth;
            if (lane == 0) {
                u32 old = *(volatile u32*)nout;
                while (old + need <= outcap - outcap / 4) { u32 prev = atomicCAS(nout, old, old + need); if (prev == old) { got = 1; break; } old = prev; }
                base = old;
            }
            got = __shfl_sync(0xffffffffu, got, 0); base = __shfl_sync(0xffffffffu, base, 0);
            if (got) {
                const u32* src = reinterpret_cast<const u32*>(spl);
                u32* dst = reinterpret_cast<u32*>(&out[base]);
                for (int i = lane; i < (int)(sdepth * sizeof(Fr) / 4); i += 32) dst[i] = src[i];
                src = reinterpret_cast<const u32*>(stk);
                dst = reinterpret_cast<u32*>(&out[base + sdepth]);
                for (int i = lane; i < (int)(top * sizeof(Fr) / 4); i += 32) dst[i] = src[i];
                __syncwarp();
                top = 0; sdepth = 0; continue;
            }
            wnodes = 0;
        }
        // parallel gather: lane l owns frame top-1-l; prefix sums of candidate counts assign lane j its pair
        // throttle (PROOFS.md Lemma 15, B9): take at most lim pairs, so stack + spill never exceed RTH + DMAX
        const int lim = max(1, min(32, RTH - (top + sdepth)));
        int my_e = -1, my_b = -1, taken = 0, lowcons = top;
        {
            const int fi = top - 1 - lane;
            int cnt = 0; Bs<W> cf;
            if (fi >= 0) { cf = stk[fi].c; cnt = popcB(cf); if (cnt == 0) fail = true; }
            int incl = cnt;
#pragma unroll
            for (int o = 1; o < 32; o <<= 1) { int v = __shfl_up_sync(0xffffffffu, incl, o); if (lane >= o) incl += v; }
            const int start = incl - cnt;
            u32 B = (fi >= 0 && start < lim) ? (1u << start) : 0u;
#pragma unroll
            for (int o = 16; o > 0; o >>= 1) B |= __shfl_xor_sync(0xffffffffu, B, o);
            taken = min(lim, __shfl_sync(0xffffffffu, incl, 31));
            int f = __popc(B & ((2u << lane) - 1u)) - 1;
            if (lane >= taken) f = 0;
            const int sf = __shfl_sync(0xffffffffu, start, f);
            if (lane < taken) { my_e = top - 1 - f; my_b = nth_bit(stk[my_e].c, lane - sf); }
            __syncwarp();
            const bool full = fi >= 0 && start + cnt <= lim;
            if (fi >= 0 && !full && start < lim) {
                int k = lim - start;
#pragma unroll
                for (int i = 0; i < W; i++) { u64 w = cf.w[i]; const int pc = __popcll(w); if (k >= pc) { w = 0; k -= pc; } else { for (; k > 0; k--) w &= w - 1; } cf.w[i] = w; }
                stk[fi].c = cf;
            }
            lowcons = top - __popc(__ballot_sync(0xffffffffu, full));
        }
        Fr t; bool push = false; Em em; em.has = false;
        if (my_e >= 0) {
            if (kchild(c, stk[my_e], my_b, t)) { kvisit(c, t, acc, em); push = !t.c.empty(); }
        }
        __syncwarp();
        wc_insert(c, wc, eb, nev, em, lane);
        { const u32 nb = __popc(__ballot_sync(0xffffffffu, my_e >= 0)); wnodes += nb; pnodes += nb; }
        __syncwarp();
        top = lowcons;
        const u32 pm = __ballot_sync(0xffffffffu, push);
        const int rank = __popc(pm & ((1u << lane) - 1)), npush = __popc(pm);
        const int nov = max(0, top + npush - WCAP);
        const bool tosp = sdepth + nov <= SPILL;
        if (push) {
            const int pos = top + rank;
            if (pos < WCAP) stk[pos] = t;
            else if (tosp) spl[sdepth + pos - WCAP] = t;
            else {
                u32 old = *(volatile u32*)nout, got = 0;
                while (old + 1 <= outcap) { u32 prev = atomicCAS(nout, old, old + 1); if (prev == old) { got = 1; break; } old = prev; }
                if (got) out[old] = t; else fail = true;
            }
        }
        if (tosp) sdepth += nov;
        top = min(WCAP, top + npush);
        __syncwarp();
    }
    if (fail) atomicOr(&g_fail, 1u);
    __syncwarp();
    if (lane < nev) { const CEnt x = eb[lane]; emit_final(c, x.k0, x.k1, x.w0, x.w1); }
    for (int i = lane; i < WCS; i += 32) { CEnt& e = wc[i]; if (e.k1) { emit_final(c, e.k0, e.k1, e.w0, e.w1); e.k1 = 0; e.k0 = 0; } }
    // reduce the lane accumulators
    for (int o = 16; o > 0; o >>= 1) {
        u64 a = __shfl_xor_sync(0xffffffffu, acc.nodes, o), b = __shfl_xor_sync(0xffffffffu, acc.emits, o);
        u64 x0 = __shfl_xor_sync(0xffffffffu, acc.s0, o), x1 = __shfl_xor_sync(0xffffffffu, acc.s1, o);
        acc.nodes += a; acc.emits += b; add128(acc.s0, acc.s1, x0, x1); acc.inl += __shfl_xor_sync(0xffffffffu, acc.inl, o);
    }
    if (lane == 0) { atomicAdd(&gacc[0], acc.nodes); atomicAdd(&gacc[1], acc.emits); atomicAdd128(&gacc[2], acc.s0, acc.s1); atomicAdd(&gacc[4], acc.inl); }
}

__global__ void insert_kernel(Tab T, const u64* e, u64 ne) {
    u64 i = blockIdx.x * (u64)blockDim.x + threadIdx.x;
    if (i < ne) tab_add(T, e[4 * i], e[4 * i + 1], e[4 * i + 2], e[4 * i + 3]);
}

// ------------------------------------------------------------------ host
static std::string u128s(u128 x) { if (!x) return "0"; std::string s; while (x) { s += char('0' + int(x % 10)); x /= 10; } std::reverse(s.begin(), s.end()); return s; }
static bool g_verbose = false;
static u64 g_inl = 0;   // keys evaluated inline (L2), for the stats
static size_t g_ntasks = 100000;
static double now_s() { static auto t0 = std::chrono::steady_clock::now(); return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); }
static void check_fail(const char* where) {
    u32 gf = 0; CK(cudaMemcpyFromSymbol(&gf, g_fail, 4));
    if (gf) { fprintf(stderr, "FATAL: g_fail=%u in %s; aborting (no value written)\n", gf, where); exit(3); }
}
static bool get_full() { u32 f = 0; CK(cudaMemcpyFromSymbol(&f, g_full, 4)); return f != 0; }
static void clear_full() { u32 z = 0; CK(cudaMemcpyToSymbol(g_full, &z, 4)); }

struct DevTab {
    Tab t; u64* dcnt = nullptr;
    void alloc(u64 cap) {
        t.cap = cap; t.limit = (u64)(cap * 0.80); t.nsl = 1; t.sl = 0; t.dbg = 0;
        CK(cudaMalloc(&t.keys, cap * 32)); CK(cudaMalloc(&dcnt, 8)); t.cnt = dcnt;
        clear();
    }
    void clear() { CK(cudaMemset(t.keys, 0, t.cap * 32)); CK(cudaMemset(dcnt, 0, 8)); }
    u64 count() const { u64 c; CK(cudaMemcpy(&c, dcnt, 8, cudaMemcpyDeviceToHost)); return c; }
    void release() { cudaFree(t.keys); cudaFree(dcnt); t.keys = nullptr; }
};
static u64 free_mem() { size_t f, tt; CK(cudaMemGetInfo(&f, &tt)); return f; }
static const u64 RESERVE = 1800ull << 20;   // frame buffers, spill stacks, small tables
static u64 table_cap(double frac, const char* env = "SGG_TABCAP") {
    const char* e = getenv(env);
    u64 f = free_mem(); u64 avail = f > RESERVE ? f - RESERVE : 0;
    u64 cap = (u64)(avail * frac) / 32;
    if (e) cap = std::min<u64>(cap, (u64)atoll(e));
    if (cap < (1u << 16)) { fprintf(stderr, "FATAL: no GPU memory for a key table (free %.2f GB)\n", f / 1e9); exit(3); }
    return cap;
}

struct LvStat { int n = 0; u64 keys = 0, nodes = 0, emits = 0, inl = 0; double secs = 0; int passes = 0; };

// run the warp DFS to completion for one context; returns accumulators
template <class Cx, class Fr, int W>
static void run_dfs(const Cx& dc, std::vector<Fr>& items, u64 nslots, u64& nodes, u64& emits, u128& total) {
    // all work buffers are allocated per call and freed at the end (they would otherwise pile up next to the tables)
    static int occ = 0;
    const size_t smb = (size_t)WPB * WCAP * sizeof(Fr);
    int dev; CK(cudaGetDevice(&dev)); cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, dev));
    if (!occ) {
        CK(cudaFuncSetAttribute(wdfs<Cx, Fr, W>, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)smb));
        CK(cudaOccupancyMaxActiveBlocksPerMultiprocessor(&occ, wdfs<Cx, Fr, W>, WPB * 32, smb)); if (occ < 1) occ = 1;
        if (g_verbose) fprintf(stderr, "  [wdfs<%d> frame %zu B, %d blocks/SM]\n", W, sizeof(Fr), occ);
    }
    const int blocks = p.multiProcessorCount * occ;
    const size_t nw = (size_t)blocks * WPB;
    Fr *dspill, *dbuf[2]; CEnt* dwc; u32 *dnext, *dnout; u64 *dnslot, *dacc;
    const u32 alloc_cap = (u32)std::max<u64>(OUTCAP, items.size() + (1u << 16));
    CK(cudaMalloc(&dspill, nw * SPILL * sizeof(Fr)));
    CK(cudaMalloc(&dwc, nw * (WCS + EBN) * sizeof(CEnt))); CK(cudaMemset(dwc, 0, nw * (WCS + EBN) * sizeof(CEnt)));
    for (int i = 0; i < 2; i++) CK(cudaMalloc(&dbuf[i], (size_t)alloc_cap * sizeof(Fr)));
    CK(cudaMalloc(&dnext, 4)); CK(cudaMalloc(&dnout, 4)); CK(cudaMalloc(&dnslot, 8)); CK(cudaMalloc(&dacc, 40));
    if (!items.empty()) CK(cudaMemcpy(dbuf[0], items.data(), items.size() * sizeof(Fr), cudaMemcpyHostToDevice));
    CK(cudaMemset(dacc, 0, 40)); CK(cudaMemset(dnslot, 0, 8));
    u32 nin = (u32)items.size(); int cur = 0; u64 ns = nslots;
    const u32 budget = getenv("SGG_BUDGET") ? atoi(getenv("SGG_BUDGET")) : 1024;
    int rounds = 0; const double tr0 = now_s();
    while (nin > 0 || ns > 0) {
        CK(cudaMemset(dnext, 0, 4)); CK(cudaMemset(dnout, 0, 4));
        wdfs<Cx, Fr, W><<<blocks, WPB * 32, smb>>>(dc, dbuf[cur], nin, dnext, ns, dnslot, dbuf[1 - cur], dnout, alloc_cap, budget * 32, dspill, dacc, dwc);
        CK(cudaGetLastError());
        {   // g_full patch P2: progress lines every SGG_PROG seconds (default 60) while the launch runs
            static cudaStream_t ps = nullptr; static u64* hp = nullptr; static cudaEvent_t ev;
            if (!ps) { CK(cudaStreamCreateWithFlags(&ps, cudaStreamNonBlocking)); CK(cudaMallocHost(&hp, 32)); CK(cudaEventCreateWithFlags(&ev, cudaEventDisableTiming)); }
            CK(cudaEventRecord(ev, 0));
            const double pint = getenv("SGG_PROG") ? atof(getenv("SGG_PROG")) : 60.0; double tl = now_s();
            useconds_t slp = 500;
            while (cudaEventQuery(ev) == cudaErrorNotReady) {
                usleep(slp); if (slp < 200000) slp *= 2;
                if (now_s() - tl >= pint) {
                    tl = now_s();
                    CK(cudaMemcpyFromSymbolAsync(hp, g_prog, 8, 0, cudaMemcpyDeviceToHost, ps));
                    CK(cudaMemcpyFromSymbolAsync(hp + 1, g_full, 4, 0, cudaMemcpyDeviceToHost, ps));
                    CK(cudaMemcpyAsync(hp + 2, dnext, 4, cudaMemcpyDeviceToHost, ps));
                    CK(cudaMemcpyAsync(hp + 3, dnout, 4, cudaMemcpyDeviceToHost, ps));
                    CK(cudaStreamSynchronize(ps));
                    fprintf(stderr, "      [prog t=%.0fs W=%d round %d] nodes %.4g, items taken %u/%u, out %u, full %u\n", now_s(), W, rounds + 1,
                            (double)hp[0], (u32)hp[2], nin, (u32)hp[3], (u32)hp[1]);
                }
            }
        }
        CK(cudaDeviceSynchronize());
        check_fail("wdfs");
        if (get_full()) { if (g_verbose) fprintf(stderr, "    run_dfs<%d>: table full (g_full), abandoning this pass after %d rounds\n", W, rounds + 1); break; }
        CK(cudaMemcpy(&nin, dnout, 4, cudaMemcpyDeviceToHost));
        cur = 1 - cur; ns = 0; rounds++;
        if (g_verbose && now_s() - tr0 > 20) fprintf(stderr, "      round %d done at %.1fs, next items %u\n", rounds, now_s() - tr0, nin);
    }
    if (g_verbose) fprintf(stderr, "    run_dfs<%d>: %u items, %llu slots, %d rounds, %.3fs\n", W, (u32)items.size(), nslots, rounds, now_s() - tr0);
    u64 a[5]; CK(cudaMemcpy(a, dacc, 40, cudaMemcpyDeviceToHost)); g_inl += a[4];
    nodes += a[0]; emits += a[1]; total += ((u128)a[3] << 64) | a[2];
    cudaFree(dspill); cudaFree(dwc); cudaFree(dbuf[0]); cudaFree(dbuf[1]); cudaFree(dnext); cudaFree(dnout); cudaFree(dnslot); cudaFree(dacc);
}

// ---- level 0 for one pivot d: host frontier, then GPU
template <int W>
static u128 level0_pivot(int m, int d, int p, const CanonH& cn, const Tab& tab, LvStat& st, u128& typeB) {
    const int mm = m / d;
    C0<W> c; memset(&c, 0, sizeof(c)); c.m = m; c.d = d; c.p = p;
    for (int i = 0; i < m; i++) c.mask.set(i);
    for (int x = 1; x < m; x++) { int g = gcdi(x, m); if (g >= d && x % p) c.allowed.set(x); if (g == d) c.cls.set(x); if (x % d == 0) c.inz.set(x); }
    for (int x = 0; x < m; x += p) c.pmask.set(x);
    std::vector<Bs<W>> q((size_t)(m + 1) * m); for (auto& b : q) b.zero();
    std::vector<uint16_t> comp((size_t)(m + 1) * m, 0);
    for (int x = d; x < m; x += d) {
        for (int j = 1; j < mm; j++) comp[(size_t)j * d * m + x] = d * ((j * (x / d)) % mm);
        Bs<W> a; a.zero();
        for (int j = 2; j <= mm; j++) { if (j * d <= m) q[(size_t)j * d * m + x] = a; if (j < mm) a.set(d * ((j * (x / d)) % mm)); }
    }
    std::vector<uint8_t> cdiv(256, 255); for (int x = 0; x < 256; x += p) cdiv[x] = (uint8_t)std::min(254, x / p);
    const u64 phid = (u64)phi(mm);
    std::vector<u64> wtab(NMAXW, 0); for (int n = 1; n < NMAXW; n++) wtab[n] = phid * DSC / n;
    c.q = q.data(); c.comp = comp.data(); c.cdiv = cdiv.data(); c.wtab = wtab.data(); c.cn = cn.host(); c.tab = tab;
    // frontier
    Acc ha = {0, 0, 0, 0}; Em hem;
    g_hemit.clear();
    std::vector<Nd<W>> front;
    for (int k = 1; k < mm; k++) {
        Nd<W> s; memset(&s, 0, sizeof(s));
        s.n.set(0); for (int j = 1; j <= k; j++) s.n.set((m - (j * d) % m) % m);
        s.supp.set(d); s.ustar = s.supp; s.sigma = (k * d) % m; s.last = d; s.mlast = k; s.k = k; s.r = 0; s.len = k; s.root = 1;
        front.push_back(s);
    }
    std::vector<F0<W>> items; const double th0 = now_s();
    while (!front.empty() && front.size() < g_ntasks) {
        std::vector<Nd<W>> nf;
        for (auto& s : front) {
            visit0(c, s, ha, hem);
            Bs<W> cc = cands0(c, s);
            for (int wi = 0; wi < W; wi++) { u64 w = cc.w[wi]; while (w) { int b = wi * 64 + CTZ(w); w &= w - 1; Nd<W> t; if (child0(c, s, b, t)) nf.push_back(t); } }
        }
        front.swap(nf);
    }
    for (auto& s : front) { visit0(c, s, ha, hem); F0<W> f; f.nd = s; f.c = cands0(c, s); if (!f.c.empty()) items.push_back(f); }
    if (g_verbose) fprintf(stderr, "    pivot d=%d host frontier %.3fs, %zu items\n", d, now_s() - th0, items.size());
    // host emissions -> table
    u64 ne = g_hemit.size() / 4;
    if (ne) {
        u64* de; CK(cudaMalloc(&de, ne * 32)); CK(cudaMemcpy(de, g_hemit.data(), ne * 32, cudaMemcpyHostToDevice));
        insert_kernel<<<(unsigned)((ne + 255) / 256), 256>>>(tab, de, ne); CK(cudaGetLastError()); CK(cudaDeviceSynchronize()); cudaFree(de);
        check_fail("insert");
    }
    st.nodes += ha.nodes; st.emits += ha.emits;
    u128 tb = ((u128)ha.s1 << 64) | ha.s0;
    if (!items.empty()) {
        Bs<W>* dq; uint16_t* dcomp; uint8_t* dcdiv; u64* dw;
        CK(cudaMalloc(&dq, q.size() * sizeof(Bs<W>))); CK(cudaMemcpy(dq, q.data(), q.size() * sizeof(Bs<W>), cudaMemcpyHostToDevice));
        CK(cudaMalloc(&dcomp, comp.size() * 2)); CK(cudaMemcpy(dcomp, comp.data(), comp.size() * 2, cudaMemcpyHostToDevice));
        CK(cudaMalloc(&dcdiv, 256)); CK(cudaMemcpy(dcdiv, cdiv.data(), 256, cudaMemcpyHostToDevice));
        CK(cudaMalloc(&dw, NMAXW * 8)); CK(cudaMemcpy(dw, wtab.data(), NMAXW * 8, cudaMemcpyHostToDevice));
        C0<W> dc = c; dc.q = dq; dc.comp = dcomp; dc.cdiv = dcdiv; dc.wtab = dw; dc.cn = cn.dev();
        u128 t = 0; const u64 i0 = g_inl;
        run_dfs<C0<W>, F0<W>, W>(dc, items, 0, st.nodes, st.emits, t);
        st.inl += g_inl - i0;
        tb += t;
        cudaFree(dq); cudaFree(dcomp); cudaFree(dcdiv); cudaFree(dw);
    }
    typeB += tb + (u128)phid * DSC;   // + closed form T = d^{m/d}, weight phi(m/d)
    return tb;
}

// ---- level i >= 1 over table `in` (Z_n), output keys (Z_{n/p2}) into `outt` (if p2)
template <int W>
static void level_dfs(int n, const DevTab& in, const CanonH* cn2, const Tab* outt, LvStat& st, u128& leaves) {
    C1<W> c; memset(&c, 0, sizeof(c)); c.n = n;
    const int p2 = spf(n) == n ? 0 : spf(n); c.p2 = p2;
    for (int i = 0; i < n; i++) c.mask.set(i);
    for (int x = 1; x < n; x++) if (!p2 || x % p2) c.allowed.set(x);
    std::vector<uint8_t> cdiv(256, 255);
    uint8_t* dcdiv = nullptr;
    if (p2) {
        for (int x = 0; x < n; x += p2) c.pmask.set(x);
        c.Mp2 = (u32)((((u64)1 << 32) + p2 - 1) / p2);
        for (int x = 0; x < 256; x += p2) cdiv[x] = (uint8_t)std::min(254, x / p2);
        c.cn = cn2->dev(); c.tab = *outt;
    }
    CK(cudaMalloc(&dcdiv, 256)); CK(cudaMemcpy(dcdiv, cdiv.data(), 256, cudaMemcpyHostToDevice));
    c.cdiv = dcdiv; c.ikeys = in.t.keys;
    std::vector<F1<W>> none;
    const u64 i0 = g_inl;
    run_dfs<C1<W>, F1<W>, W>(c, none, in.t.cap, st.nodes, st.emits, leaves);
    st.inl += g_inl - i0;
    cudaFree(dcdiv);
}
static void level_dfs_any(int n, const DevTab& in, const CanonH* cn2, const Tab* outt, LvStat& st, u128& leaves) {
    if (n <= 64) level_dfs<1>(n, in, cn2, outt, st, leaves); else level_dfs<2>(n, in, cn2, outt, st, leaves);
}

// process level i (group order n) over input table T; returns the D-scaled sum of all its completions
static u128 process_level(int n, DevTab& T, std::vector<LvStat>& stv, int li) {
    if ((int)stv.size() <= li) stv.resize(li + 1);
    LvStat& st = stv[li]; st.n = n;
    const u64 nk = T.count(); st.keys += nk;
    if (nk == 0) return 0;
    const int p2 = spf(n) == n ? 0 : spf(n);
    if (!p2) {   // last level
        double t0 = now_s(); u128 lv = 0;
        level_dfs_any(n, T, nullptr, nullptr, st, lv);
        st.secs += now_s() - t0; st.passes++;
        return lv;
    }
    CanonH cn2(n / p2);
    for (u32 k = 1; ; k *= 2) {   // k sub-slices of the output keys; restart with 2k if a table fills up
        u128 sum = 0; bool ok = true;
        DevTab nt; nt.alloc(table_cap(0.75, "SGG_TAB2CAP"));
        for (u32 j = 0; j < k && ok; j++) {
            double t0 = now_s(); u128 lv = 0;
            nt.clear(); clear_full();
            nt.t.nsl = k; nt.t.sl = j; nt.t.dbg = getenv("SGG_DBG2") ? atoi(getenv("SGG_DBG2")) : 0;
            level_dfs_any(n, T, &cn2, &nt.t, st, lv);
            st.secs += now_s() - t0; st.passes++;
            if (get_full()) { ok = false; break; }
            if (j == 0) sum += lv;   // leaves of this level: counted in the first sub-slice only
            sum += process_level(n / p2, nt, stv, li + 1);
        }
        nt.release();
        if (ok) return sum;
        fprintf(stderr, "  level n=%d: output table full with %u sub-slices; restarting with %u\n", n, k, 2 * k);
        if (k >= 1024) { fprintf(stderr, "FATAL: too many sub-slices\n"); exit(3); }
    }
}

// D-scaled count of all MZS over Z_m with at least one element outside H = pZ_m
static u128 count(int m, u32 nsl0, std::vector<LvStat>& stv) {
    const int p = spf(m), n1 = m / p;
    const int W0 = (m + 63) / 64;
    stv.assign(1, LvStat()); stv[0].n = m;
    for (u32 nsl = nsl0; ; nsl *= 2) {
        u128 total = 0; bool ok = true;
        CanonH* cn = n1 >= 2 ? new CanonH(n1) : nullptr;
        DevTab T; bool have = n1 >= 2;
        if (have) T.alloc(table_cap(0.62));
        for (u32 sl = 0; sl < nsl; sl++) {
            double t0 = now_s();
            Tab tab; memset(&tab, 0, sizeof(tab));
            if (have) { T.clear(); clear_full(); T.t.nsl = nsl; T.t.sl = sl; tab = T.t; }
            u128 tb = 0;
            for (int d = 1; d < m; d++) {
                if (m % d || d % p == 0) continue;
                static CanonH dummy(2);
                const CanonH& c1 = cn ? *cn : dummy;
                switch (W0) {
                    case 1: level0_pivot<1>(m, d, p, c1, tab, stv[0], tb); break;
                    case 2: level0_pivot<2>(m, d, p, c1, tab, stv[0], tb); break;
                    case 3: level0_pivot<3>(m, d, p, c1, tab, stv[0], tb); break;
                    default: level0_pivot<4>(m, d, p, c1, tab, stv[0], tb); break;
                }
            }
            stv[0].secs += now_s() - t0; stv[0].passes++;
            if (have && get_full()) { ok = false; break; }
            if (sl == 0) total += tb;   // type-B part does not depend on the slice
            if (have) {
                total += process_level(n1, T, stv, 1);
                if (nsl > 1 && g_verbose) fprintf(stderr, "  slice %u/%u m=%d t=%.1fs\n", sl + 1, nsl, m, now_s() - t0);
            }
        }
        if (have) T.release();
        delete cn;
        if (ok) return total;
        fprintf(stderr, "  m=%d: level-1 table full with %u slices; restarting with %u\n", m, nsl, 2 * nsl);
        stv.assign(1, LvStat()); stv[0].n = m;
        if (nsl >= 4096) { fprintf(stderr, "FATAL: too many slices\n"); exit(3); }
    }
}

int main(int argc, char** argv) {
#define USAGE "usage: sgg M | sgg LO HI [--slices S] [--tasks N] [-v] [--only]\n"
    if (argc < 2 || atoi(argv[1]) <= 0) { fprintf(stderr, USAGE); return 1; }
    const int nhi = (argc > 2 && argv[2][0] != '-') ? 1 : 0;   // "prog M" or "prog LO HI"
    int lo = atoi(argv[1]), hi = nhi ? atoi(argv[2]) : lo; u32 nsl = 1; bool only = false;
    for (int i = 2 + nhi; i < argc; i++) {
        if (!strcmp(argv[i], "--slices") && i + 1 < argc) nsl = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--tasks") && i + 1 < argc) g_ntasks = atol(argv[++i]);
        else if (!strcmp(argv[i], "-v")) g_verbose = true;
        else if (!strcmp(argv[i], "--only")) only = true;
    }
    CK(cudaSetDeviceFlags(cudaDeviceScheduleBlockingSync));   // host thread sleeps while the GPU works
    for (int m = lo; m <= hi; m++) {
        if (m < 2 || m > 240) { fprintf(stderr, "m out of range\n"); return 1; }
        if (only && spf(m) == m) continue;
        const double t0 = now_s();
        std::vector<int> chain{m}; while (chain.back() > 1) chain.push_back(chain.back() / spf(chain.back()));
        u128 f = 0; u64 nodes = 0; std::vector<LvStat> top;
        for (int i = (int)chain.size() - 1; i >= 0; i--) {
            const int x = chain[i]; if (x == 1) continue;
            std::vector<LvStat> st;
            u128 t = count(x, x == m ? nsl : 1, st);
            if (t % DSC) { fprintf(stderr, "FATAL: non-integer count for m=%d (total %% D = %s)\n", x, u128s(t % DSC).c_str()); return 4; }
            f += t / DSC;
            for (auto& l : st) nodes += l.nodes;
            if (x == m) top = st;
        }
        check_fail("end");
        printf("m=%d F=%s nodes=%llu t=%.2fs\n", m, u128s(f).c_str(), nodes, now_s() - t0);
        if (g_verbose) for (size_t i = 0; i < top.size(); i++)
            printf("   level %zu n=%d keys=%llu nodes=%llu emits=%llu inline=%llu passes=%d t=%.2fs\n", i, top[i].n, top[i].keys, top[i].nodes, top[i].emits, top[i].inl, top[i].passes, top[i].secs);
        fflush(stdout);
    }
    return 0;
}
