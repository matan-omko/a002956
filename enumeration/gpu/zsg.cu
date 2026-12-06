// zsg: GPU orbit-reduced DFS for F(m) = number of minimal zero-sum sequences over Z_m avoiding 0 (A002956(m) - 1).
// Computes, per m: F exactly, the number of canonical leaves and the DFS node count, with the same canonical set,
// checks and weights as the CPU counter cpu/cpu/src/bin/zsc.rs (rules ratio and top).
// Relies on: PROOFS.md Lemmas 2, 3 (zero-sum-free DFS), 5, 6, 6' (orbit weights, ratio and top rules), 9 (dead-end
// filter, DEADEND=1 DE_K=3), 18 (sm_87 builds), and with -DDMERGE Lemma 19 (double merge) for prime m >= 11 (pivot d = 1, rule ratio):
// the r = 2 branch is replaced by per-U tail searches (labels >= 5) plus a prefix weight table that expands each tail
// leaf into the exact per-N histogram of that branch. Without -DDMERGE the merge code is not compiled.
// Structure: a host-generated frontier; on the GPU a warp-cooperative DFS (kern3) with shared-memory frame stacks,
// overflow to a per-warp spill stack, and tail-only work hand-off between rounds. Exact u128 rational assembly on the host.
// Any dropped frame aborts the run (exit 3); a non-integer total aborts it (exit 4); no value is printed then.
//
// Usage: zsg M | zsg LO HI [--rule ratio|top] [--tasks N] [--out FILE]
// Output per m: m=M F=... canon=... nodes=... t=...s rule=... gpu=...s      (--out FILE appends "m n F canon nodes s rule")
// Env: ZSG_NODM=1 disables the merge at run time; ZSG_DMONLY=1 runs only the r = 2 branch (partial total);
//      ZSG_HIST=1 prints per-N histograms; ZSG_BPS, ZSG_CAP, ZSG_VERBOSE tune or trace the launch.
// Build: nvcc -O3 -std=c++17 -arch=sm_120 [-DDMERGE] -o zsg zsg.cu   (sm_87 for the Jetson AGX Orin)
// Production defaults (frozen): dead-end filter, full-lane gather with overflow to the spill stack, tail hand-off.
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
        uint64_t v = 0; const int q = i >> 6;
#pragma unroll
        for (int j = 0; j < W; j++) v = (j == q) ? w[j] : v;
        return (v >> (i & 63)) & 1;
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
template <int W> __host__ __device__ __forceinline__ Bs<W> rot_down(const Bs<W>& a, int s, int m, const Bs<W>& mask) {
    uint64_t x[W], y[W];
#pragma unroll
    for (int i = 0; i < W; i++) { x[i] = a.w[i]; y[i] = a.w[i]; }
    shr_b<W>(x, s); shl_b<W>(y, m - s);
    Bs<W> o;
#pragma unroll
    for (int i = 0; i < W; i++) o.w[i] = (x[i] | y[i]) & mask.w[i];
    return o;
}

template <int W> struct Nd {
    Bs<W> n, supp, ustar, forb;
    uint16_t sigma, last, mlast, k, r, len; uint8_t root, pad;
};

template <int W> struct Ctx {
    int m, d, ratio;
#ifdef DMERGE
    int dm, dmU1;                // dm = 1: double merge active (prime m >= 11, d = 1, ratio); dmU1 = m + 1 (table stride)
    const uint32_t* dmA;         // dmA[((U*dmU1 + M)*4 + e68)*4 + n-1]: #prefixes of mass U with k > M and N = n
    const uint32_t* dmB;         // dmB[((U*dmU1 + M)*8 + e)*5 + j]: #prefixes of mass U with k = M, j = hp + e3[a>0]
#endif
    Bs<W> mask, allowed, cls, inz;
    const Bs<W>* q;       // q[r*m + x]
    const uint16_t* comp; // comp[r*m + x]
};

#ifdef __CUDA_ARCH__
#define POPC(x) __popcll(x)
#define CTZ(x) (__ffsll((long long)(x)) - 1)
#else
#define POPC(x) __builtin_popcountll(x)
#define CTZ(x) __builtin_ctzll(x)
#endif

// device-safe version of leafN (builtins differ)
#define QL(c, idx) (c.q[idx])
template <int W> __host__ __device__ __forceinline__ int leafN2(const Ctx<W>& c, const Nd<W>& s) {
    int m = c.m, g = m - s.sigma, last = s.last;
    if (g < last || !c.allowed.has(g)) return 0;
    if (s.root && g == c.d) return 0;
#ifdef DMERGE
    if (c.dm && s.root && g == 2) return 0;   // T = 1^(m-2) 2 lies in the r = 2 branch: counted by the merge (U = m)
#endif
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

#ifdef DMERGE
// ---- double merge tail nodes (Nd.pad = 1). Fields: r = U (prefix mass), k = M (max tail multiplicity so far),
// ustar = tail labels of multiplicity M, supp = tail support, forb = 0, last/mlast/sigma/n as usual. Tail labels >= 5.
template <int W> __host__ __device__ __forceinline__ bool child_tail(const Ctx<W>& c, const Nd<W>& s, int b, Nd<W>& t) {
    int m = c.m; t = s; t.root = 0; t.len++;
    int ml;
    if (b == s.last) ml = s.mlast + 1;
    else { ml = 1; t.last = b; t.supp.set(b); }
    if (ml > (int)s.r - 2) return false;                     // M <= k <= U - 2 for every prefix of mass U
    t.mlast = ml;
    if (ml > s.k) { t.k = ml; t.ustar.zero(); t.ustar.set(b); }
    else if (ml == s.k) t.ustar.set(b);
    Bs<W> rn = rot_down(s.n, b, m, c.mask);
    for (int i = 0; i < W; i++) t.n.w[i] = s.n.w[i] | rn.w[i];
    int sg = s.sigma + b; t.sigma = sg >= m ? sg - m : sg;
    return true;
}
// Leaf of a tail node: closes with g = -sigma. Returns false if there is no leaf; else the key (M, e, t) of the completed
// tail: M = max tail multiplicity, t = #{x in tail, mult M : 2x mod m in tail or = 1}, e = e6 | e8<<1 | e3<<2.
template <int W> __host__ __device__ __forceinline__ bool tail_leaf(const Ctx<W>& c, const Nd<W>& s, int& M, int& e, int& t) {
    const int m = c.m, g = m - s.sigma;
    if (g >= m || g < (int)s.last || g < 5) return false;
    const int ml = (g == s.last) ? s.mlast + 1 : 1;
    if (ml > (int)s.r - 2) return false;
    Bs<W> supp = s.supp, us = s.ustar; supp.set(g); M = s.k;
    if (ml > M) { M = ml; us.zero(); us.set(g); } else if (ml == M) us.set(g);
    t = 0;
    for (int wi = 0; wi < W; wi++) { uint64_t w = us.w[wi]; while (w) { int x = wi * 64 + CTZ(w); w &= w - 1; int y = 2 * x; y = y >= m ? y - m : y; t += (y == 1 || supp.has(y)) ? 1 : 0; } }
    e = (supp.has(6) ? 1 : 0) | (supp.has(8) ? 2 : 0) | (us.has((m + 3) / 2) ? 4 : 0);
    return true;
}
#endif
template <int W> __host__ __device__ __forceinline__ bool child(const Ctx<W>& c, const Nd<W>& s, int b, Nd<W>& t) {
#ifdef DMERGE
    if (s.pad) return child_tail(c, s, b, t);
#endif
    int m = c.m; t = s; t.root = 0; t.len++;
    int last = s.last;
    if (b == last) {
        t.mlast++;
        if (c.cls.has(b)) {
            if (t.mlast > s.k) return false;
            if (t.mlast == s.k) { Bs<W> qb = QL(c, s.r * m + b); if (s.supp.meets(qb)) return false; t.ustar.set(b); for (int i = 0; i < W; i++) t.forb.w[i] |= qb.w[i]; }
        }
    } else {
        if (c.inz.has(b)) {
            if (s.r == 0) { t.r = b; t.forb = QL(c, b * m + c.d); }
            else if (s.forb.has(b)) return false;
        }
        t.last = b; t.mlast = 1;
        if (c.cls.has(b) && s.k == 1) { Bs<W> qb = QL(c, t.r * m + b); if (s.supp.meets(qb)) return false; t.ustar.set(b); for (int i = 0; i < W; i++) t.forb.w[i] |= qb.w[i]; }
        t.supp.set(b);
    }
    Bs<W> rn = rot_down(s.n, b, m, c.mask);
    for (int i = 0; i < W; i++) t.n.w[i] = s.n.w[i] | rn.w[i];
    int sg = s.sigma + b; t.sigma = sg >= m ? sg - m : sg;
    return true;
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
#ifdef __CUDA_ARCH__
#define CLZ(x) __clzll((long long)(x))
#else
#define CLZ(x) __builtin_clzll(x)
#endif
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
    Bs<W> o = cands1(c, s);
#ifdef DMERGE
    if (c.dm && s.root && !s.pad) o.clr(2);   // root child 2 = the whole r = 2 branch: replaced by the merge
#endif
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
template <int W> __device__ __forceinline__ int nth_bit(const Bs<W>& c, int n) {
    for (int i = 0; i < W; i++) {
        int pc = __popcll(c.w[i]);
        if (n < pc) { uint64_t w = c.w[i]; for (int j = 0; j < n; j++) w &= w - 1; return i * 64 + __ffsll((long long)w) - 1; }
        n -= pc;
    }
    return -1;
}
template <int W> __device__ __forceinline__ int popcB(const Bs<W>& c) { int p = 0; for (int i = 0; i < W; i++) p += __popcll(c.w[i]); return p; }

#define CADD(x, v)
template <int W>
__global__ void __launch_bounds__(WPB * 32) kern3(Ctx<W> c, const Frame<W>* in, unsigned int nin, unsigned int* next,
                                                  Frame<W>* out, unsigned int* nout, unsigned int outcap, unsigned int budget,
                                                  unsigned long long* hist, unsigned long long* nodes_out, Frame<W>* spill) {
    extern __shared__ unsigned char smem[];
    __shared__ unsigned long long sh[NMAX];
    __shared__ unsigned long long shn;
    for (int i = threadIdx.x; i < NMAX; i += blockDim.x) sh[i] = 0;
    if (threadIdx.x == 0) shn = 0;
    __syncthreads();
    const int lane = threadIdx.x & 31, wid = threadIdx.x >> 5;
    Frame<W>* stk = reinterpret_cast<Frame<W>*>(smem) + wid * WCAP;
    Frame<W>* spl = spill + (size_t)(blockIdx.x * WPB + wid) * SPILL;   // this warp's global spill stack (older frames)
    int sdepth = 0;
    int top = 0;
    unsigned long long nodes = 0, hl[4] = {0, 0, 0, 0}, wnodes = 0;
    bool fail = false;
    while (true) {
        if (top == 0 && sdepth > 0) {
            const int h = min(sdepth, WCAP / 2);
            const unsigned int* src = reinterpret_cast<const unsigned int*>(&spl[sdepth - h]);
            unsigned int* dst = reinterpret_cast<unsigned int*>(stk);
            for (int i = lane; i < (int)(h * sizeof(Frame<W>) / 4); i += 32) dst[i] = src[i];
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
            const unsigned int* src = reinterpret_cast<const unsigned int*>(&in[t]);
            unsigned int* dst = reinterpret_cast<unsigned int*>(&stk[0]);
            for (int i = lane; i < (int)(ng * sizeof(Frame<W>) / 4); i += 32) dst[i] = src[i];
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
                const unsigned int* src = reinterpret_cast<const unsigned int*>(stk);
                unsigned int* dst = reinterpret_cast<unsigned int*>(&spl[sdepth]);
                for (int i = lane; i < (int)(h * sizeof(Frame<W>) / 4); i += 32) dst[i] = src[i];
            }
            __syncwarp();
            {
                const unsigned int* src = reinterpret_cast<const unsigned int*>(&stk[h]);
                unsigned int* dst = reinterpret_cast<unsigned int*>(stk);
                for (int i = lane; i < (int)((WCAP - h) * sizeof(Frame<W>) / 4); i += 32) dst[i] = src[i];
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
                const unsigned int* src = reinterpret_cast<const unsigned int*>(spl);
                unsigned int* dst = reinterpret_cast<unsigned int*>(&out[base]);
                for (int i = lane; i < (int)(sdepth * sizeof(Frame<W>) / 4); i += 32) dst[i] = src[i];
                src = reinterpret_cast<const unsigned int*>(stk);
                dst = reinterpret_cast<unsigned int*>(&out[base + sdepth]);
                for (int i = lane; i < (int)(top * sizeof(Frame<W>) / 4); i += 32) dst[i] = src[i];
                __syncwarp();
                top = 0; sdepth = 0; continue;
            }
            if (lane == 0) CADD(g_ovf, 1ull << 32);
            wnodes = 0;
        }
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
            if (fi >= 0) { cf = stk[fi].c; cnt = popcB(cf); if (cnt == 0) fail = true; }   // invariant: stacked frames are nonempty
            int incl = cnt;
#pragma unroll
            for (int o = 1; o < 32; o <<= 1) { int v = __shfl_up_sync(0xffffffffu, incl, o); if (lane >= o) incl += v; }
            const int start = incl - cnt;
            unsigned int B = (fi >= 0 && start < 32) ? (1u << start) : 0u;
#pragma unroll
            for (int o = 16; o > 0; o >>= 1) B |= __shfl_xor_sync(0xffffffffu, B, o);
            taken = min(32, __shfl_sync(0xffffffffu, incl, 31));
            int f = __popc(B & ((2u << lane) - 1u)) - 1;
            if (lane >= taken) f = 0;
            const int sf = __shfl_sync(0xffffffffu, start, f);
            if (lane < taken) { my_e = top - 1 - f; my_b = nth_bit(stk[my_e].c, lane - sf); }
            __syncwarp();
            const bool full = fi >= 0 && start + cnt <= 32;
            if (fi >= 0 && !full && start < 32) {   // the one partially consumed frame: drop its 32 - start lowest candidates
                int k = 32 - start;
#pragma unroll
                for (int i = 0; i < W; i++) { uint64_t w = cf.w[i]; const int pc = __popcll(w); if (k >= pc) { w = 0; k -= pc; } else { for (; k > 0; k--) w &= w - 1; } cf.w[i] = w; }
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
        if (my_e >= 0) {
            if (child(c, stk[my_e].nd, my_b, t)) {
                nodes++;
#ifdef DMERGE
                if (t.pad) {
                    int M, e, tt;
                    if (tail_leaf(c, t, M, e, tt)) {
                        const size_t ix = (size_t)t.r * c.dmU1 + M;
                        const uint32_t* A = c.dmA + (ix * 4 + (e & 3)) * 4;
#pragma unroll
                        for (int i = 0; i < 4; i++) hl[i] += A[i];
                        const uint32_t* Bq = c.dmB + (ix * 8 + e) * 5;
#pragma unroll
                        for (int j = 0; j < 5; j++) {
                            const uint32_t v = Bq[j];
                            if (v) { const int n = 1 + j + tt; if (n <= 4) hl[n - 1] += v; else if (n < NMAX) atomicAdd(&sh[n], (unsigned long long)v); else fail = true; }
                        }
                    }
                } else
#endif
                {
                    int n = leafN2(c, t);
                    if (n) { if (n <= 4) hl[n - 1]++; else atomicAdd(&sh[n], 1ull); }
                }
                cc = cands(c, t);
                push = !cc.empty();
            }
        }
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
static u128 gcd128(u128 a, u128 b) { while (b) { u128 t = a % b; a = b; b = t; } return a; }
static std::string u128s(u128 x) { if (!x) return "0"; std::string s; while (x) { s += char('0' + int(x % 10)); x /= 10; } std::reverse(s.begin(), s.end()); return s; }

// leaf of one node into the per-N histogram (host side)
template <int W> void hleaf(const Ctx<W>& c, const Nd<W>& s, std::vector<unsigned long long>& h) {
#ifdef DMERGE
    if (s.pad) {
        int M, e, t; if (!tail_leaf(c, s, M, e, t)) return;
        const size_t ix = (size_t)s.r * c.dmU1 + M;
        for (int i = 0; i < 4; i++) h[i + 1] += c.dmA[(ix * 4 + (e & 3)) * 4 + i];
        for (int j = 0; j < 5; j++) { uint32_t v = c.dmB[(ix * 8 + e) * 5 + j]; if (!v) continue; int n = 1 + j + t;
            if (n >= NMAX) { fprintf(stderr, "FATAL: DMERGE weight N=%d >= NMAX (m=%d)\n", n, c.m); exit(3); } h[n] += v; }
        return;
    }
#endif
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
#ifdef DMERGE
    std::vector<uint32_t> dmA, dmB;
    bool prime = m >= 11; for (int i = 2; i * i <= m; i++) if (m % i == 0) prime = false;
    c.dm = (prime && d == 1 && ratio && !getenv("ZSG_NODM")) ? 1 : 0;
    const bool dmonly = c.dm && getenv("ZSG_DMONLY");
    if (c.dm) {
        // weight table (PROOFS.md Lemma 19, O4). Prefix P = 1^k 2^l 3^a 4^b, U = k+2l+3a+4b, k >= 1, 1 <= l <= k,
        // a, b <= k. hp(e6, e8) = [l=k][b>0] + [a=k]e6 + [b=k]e8. A: k > M, N = 1 + hp. B: k = M, N = 1 + hp + e3[a>0] + t.
        const int U1 = m + 1; c.dmU1 = U1;
        dmA.assign((size_t)U1 * U1 * 16, 0); dmB.assign((size_t)U1 * U1 * 40, 0);
        std::vector<unsigned long long> ak((size_t)U1 * 16), bk((size_t)U1 * 40);
        for (int U = 3; U <= m; U++) {
            std::fill(ak.begin(), ak.end(), 0ull); std::fill(bk.begin(), bk.end(), 0ull);
            for (int b = 0; 4 * b <= U; b++) for (int a = 0; 3 * a + 4 * b <= U; a++) for (int l = 1; 2 * l + 3 * a + 4 * b < U; l++) {
                const int k = U - 2 * l - 3 * a - 4 * b;
                if (k < 1 || l > k || a > k || b > k) continue;
                for (int e = 0; e < 8; e++) {
                    const int hp = (l == k && b > 0) + (a == k && (e & 1)) + (b == k && (e & 2));
                    if (e < 4) ak[((size_t)k * 4 + e) * 4 + hp]++;
                    bk[((size_t)k * 8 + e) * 5 + hp + ((e & 4) && a > 0)]++;
                }
            }
            std::vector<unsigned long long> more(16, 0);   // running sum over k > M
            for (int M = U - 1; M >= 0; M--) {
                for (int i = 0; i < 16; i++) { if (more[i] >> 32) { fprintf(stderr, "FATAL: DMERGE table overflow\n"); exit(3); } dmA[((size_t)U * U1 + M) * 16 + i] = (uint32_t)more[i]; }
                for (int i = 0; i < 40; i++) { unsigned long long v = bk[(size_t)M * 40 + i]; if (v >> 32) { fprintf(stderr, "FATAL: DMERGE table overflow\n"); exit(3); } dmB[((size_t)U * U1 + M) * 40 + i] = (uint32_t)v; }
                for (int i = 0; i < 16; i++) more[i] += ak[(size_t)M * 16 + i];
            }
        }
        // U = m: empty tail (T = P), M = 0, e = 0, every prefix has k > 0 = M: N = 1 + [l=k][b>0]
        for (int i = 0; i < 4; i++) h[i + 1] += dmA[((size_t)m * U1 + 0) * 16 + i];
        c.dmA = dmA.data(); c.dmB = dmB.data();
        // tail roots U = 3..m-5 (U > m-5: no leaf and no candidate >= 5). N = -[0, U] = {0} u [m-U, m-1], sigma = U.
        for (int U = 3; U <= m - 5; U++) {
            Nd<W> s; memset(&s, 0, sizeof(s));
            s.n.set(0); for (int v = m - U; v < m; v++) s.n.set(v);
            s.sigma = U; s.last = 4; s.mlast = 0; s.k = 0; s.r = U; s.len = 0; s.root = 1; s.pad = 1;
            front.push_back(s);
        }
    }
    if (!dmonly)
#endif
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
#ifdef DMERGE
    uint32_t *ddmA = nullptr, *ddmB = nullptr;
    if (c.dm) {
        CK(cudaMalloc(&ddmA, dmA.size() * 4)); CK(cudaMemcpy(ddmA, dmA.data(), dmA.size() * 4, cudaMemcpyHostToDevice));
        CK(cudaMalloc(&ddmB, dmB.size() * 4)); CK(cudaMemcpy(ddmB, dmB.data(), dmB.size() * 4, cudaMemcpyHostToDevice));
        dc.dmA = ddmA; dc.dmB = ddmB;
    }
#endif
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
#ifdef DMERGE
    if (ddmA) { cudaFree(ddmA); cudaFree(ddmB); }
#endif
    cudaFree(dq); cudaFree(dcomp); cudaFree(dbuf[0]); cudaFree(dbuf[1]); cudaFree(dnext); cudaFree(dnout); cudaFree(dh); cudaFree(dn);
}

int main(int argc, char** argv) {
#define USAGE "usage: zsg M | zsg LO HI [--rule ratio|top] [--tasks N] [--out FILE]\n"
    if (argc < 2 || atoi(argv[1]) <= 0) { fprintf(stderr, USAGE); return 1; }
    const int nhi = (argc > 2 && argv[2][0] != '-') ? 1 : 0;   // "prog M" or "prog LO HI"
    int lo = atoi(argv[1]), hi = nhi ? atoi(argv[2]) : lo; bool ratio = true; size_t ntasks = 100000; const char* out = nullptr;
    for (int i = 2 + nhi; i + 1 < argc; i++) {
        if (!strcmp(argv[i], "--rule")) ratio = !strcmp(argv[i + 1], "ratio");
        if (!strcmp(argv[i], "--tasks")) ntasks = atol(argv[i + 1]);
        if (!strcmp(argv[i], "--out")) out = argv[i + 1];
    }
    for (int m = lo; m <= hi; m++) {
        auto t0 = std::chrono::steady_clock::now();
        u128 num = 0, den = 1, canon = 0; unsigned long long nodes = 0; double gpu_s = 0;
        auto add = [&](u128 a, u128 b) { u128 l = den / gcd128(den, b) * b; num = num * (l / den) + a * (l / b); den = l; u128 g = gcd128(num, den); if (g > 1) { num /= g; den /= g; } };
        for (int d = 1; d < m; d++) {
            if (m % d) continue;
            int mm = m / d; u128 phid = 0; for (int x = 1; x <= mm; x++) if (gcdi(x, mm) == 1) phid++;
            if (mm == 1) phid = 1;
            std::vector<unsigned long long> h(NMAX, 0);
            int W = std::max((m + 63) / 64, getenv("ZSG_WMIN") ? atoi(getenv("ZSG_WMIN")) : 1);
            if (W == 1) run_pivot<1>(m, d, ratio, ntasks, h, nodes, gpu_s);
            else if (W == 2) run_pivot<2>(m, d, ratio, ntasks, h, nodes, gpu_s);
            else if (W == 3) run_pivot<3>(m, d, ratio, ntasks, h, nodes, gpu_s);
            else run_pivot<4>(m, d, ratio, ntasks, h, nodes, gpu_s);
            add(phid, 1);
            if (getenv("ZSG_HIST")) { fprintf(stderr, "HIST m=%d d=%d:", m, d); for (int n = 1; n < NMAX; n++) if (h[n]) fprintf(stderr, " %d:%llu", n, h[n]); fprintf(stderr, "\n"); }
            for (int n = 1; n < NMAX; n++) if (h[n]) { canon += h[n]; add(phid * h[n], n); }
        }
        if (den != 1) { fprintf(stderr, "non-integer total at m=%d\n", m); return 4; }
        double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        char line[512];
        snprintf(line, sizeof line, "%d\t%d\t%s\t%s\t%llu\t%.2f\t%s", m, m - 1, u128s(num).c_str(), u128s(canon).c_str(), nodes, secs, ratio ? "ratio" : "top");
        printf("m=%d F=%s canon=%s nodes=%llu t=%.2fs rule=%s gpu=%.2fs (%.3g nodes/s)\n", m, u128s(num).c_str(), u128s(canon).c_str(), nodes, secs,
               ratio ? "ratio" : "top", gpu_s, gpu_s > 0 ? nodes / gpu_s : 0.0);
#ifdef DEADEND
        if (getenv("ZSG_HOST")) { fprintf(stderr, "DE m=%d calls=%llu in=%llu out=%llu tests=%llu\n", m, de_calls, de_in, de_out, de_tests); de_calls = de_in = de_out = de_tests = 0; }
#endif
        fflush(stdout);
        if (out) { FILE* f = fopen(out, "a"); fprintf(f, "%s\n", line); fclose(f); }
    }
}
