// logblock: independent checker for F(p), p prime <= 127: an orderless, sigma-anchored block DP.
// Computes: the states are the sets N of nonempty subset sums of a zero-sum-free prefix, rescaled so that sigma = 1
// (N -> sigma^-1 N; a unit anchor). A state's weight is the sum, over the block sequences that reach it, of prod 1/y_j,
// kept modulo two primes Q1, Q2 ~ 2^61 (and as a double for a sanity check). Then
//   F = (p-1) * SUM_b SUM_states SUM_closing-blocks W_b / (y (b+1)!) + (p-1)/p   (the last term: the root block a^p).
// Since F(p) < Q1 < Q2 for p <= 127, F is the common residue; the program dies if the two residues differ.
// It shares no code with the DFS counters (no ordering of labels, no canonical set), so agreement is an independent check.
// Relies on: PROOFS.md Lemma 2 (bijection) and the block-DP identity exp(-ln(1-t)) - 1 = t/(1-t) (each label's multiplicity
// block contributes 1/y for a block of y equal labels; checked exactly on all multisets of size <= 7 with 4 labels).
// Usage: logblock P | logblock LO HI   (primes only)   Output: m=P F=... nodes=<states> edges=... t=...s
// Cost: about 1 min at p = 61 and 20 min at p = 79 on one CPU core (memory grows with the number of states).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <cmath>
#include <chrono>
typedef unsigned __int128 u128;
typedef uint64_t u64;
static const u64 Q1 = (1ULL << 61) - 1, Q2 = 2305843009213693921ULL;  // two primes ~2^61
static int P;
static u128 FULL;
static u64 mulm(u64 a, u64 b, u64 q) { return (u64)((u128)a * b % q); }
static u64 powm(u64 a, u64 e, u64 q) { u64 r = 1; a %= q; while (e) { if (e & 1) r = mulm(r, a, q); a = mulm(a, a, q); e >>= 1; } return r; }
static u64 invm(u64 a, u64 q) { return powm(a, q - 2, q); }
static inline u128 bit(int i) { return (u128)1 << i; }
static inline u128 rot(u128 x, int a) { return ((x << a) | (x >> (P - a))) & FULL; }
static int invp[256];
static u128 dil(u128 x, int u) {  // {u*i : i in x}
  u128 r = 0;
  while (x) { u64 lo = (u64)x; int i; if (lo) i = __builtin_ctzll(lo); else i = 64 + __builtin_ctzll((u64)(x >> 64));
    x &= x - 1; r |= bit((i * u) % P); }
  return r;
}
static inline u64 hsh(u128 k) { u64 a = (u64)k, b = (u64)(k >> 64); u64 h = a * 0x9E3779B97F4A7C15ULL ^ (b + 0x632BE59BD9B4E019ULL) * 0xC2B2AE3D27D4EB4FULL; return h ^ (h >> 29); }
struct Ent { u128 key; u64 w1, w2; double wd; u64 edges; };
struct Table {
  std::vector<Ent> v; std::vector<uint8_t> used; size_t n = 0, mask;
  void init(size_t cap) { v.assign(cap, Ent()); used.assign(cap, 0); mask = cap - 1; n = 0; }
  void grow() { std::vector<Ent> ov; ov.swap(v); std::vector<uint8_t> ou; ou.swap(used); size_t cap = ov.size() * 2; init(cap);
    for (size_t i = 0; i < ov.size(); i++) if (ou[i]) { Ent &e = ov[i]; Ent *t = find(e.key); t->w1 = e.w1; t->w2 = e.w2; t->wd = e.wd; } }
  Ent *find(u128 k) {  // insert-or-get
    if ((n + 1) * 10 > v.size() * 7) grow();
    size_t i = hsh(k) & mask;
    while (used[i]) { if (v[i].key == k) return &v[i]; i = (i + 1) & mask; }
    used[i] = 1; v[i].key = k; v[i].w1 = v[i].w2 = 0; v[i].wd = 0; v[i].edges = 0; n++; return &v[i];
  }
};
static int run_p(int p);
int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: logblock P | logblock LO HI\n"); return 1; }
  int lo = atoi(argv[1]), hi = argc > 2 ? atoi(argv[2]) : lo;
  for (int p = lo; p <= hi; p++) { bool pr = p >= 3; for (int q = 2; q * q <= p; q++) if (p % q == 0) pr = false; if (pr && run_p(p)) return 1; }
  return 0;
}
static int run_p(int p) {
  P = p;
  if (P < 3 || P > 127) { fprintf(stderr, "p in 3..127\n"); return 1; }
  FULL = (P == 128) ? ~(u128)0 : (bit(P) - 1);
  for (int i = 1; i < P; i++) for (int j = 1; j < P; j++) if (i * j % P == 1) invp[i] = j;
  auto t0 = std::chrono::steady_clock::now();
  u64 inv1[256], inv2[256]; for (int y = 1; y < 256; y++) { inv1[y] = invm(y, Q1); inv2[y] = invm(y, Q2); }
  // F accumulators (sum over reps, multiplied by p-1 at the end), with 1/(b+1)! applied per layer
  u64 F1 = 0, F2 = 0; double Fd = 0;
  // root closing a^p: 1 block, weight 1/p, per label; reps: one orbit -> contributes 1/p per rep
  F1 = inv1[P]; F2 = inv2[P]; Fd = 1.0 / P;
  Table cur, nxt; cur.init(1 << 10);
  for (int y = 1; y < P; y++) {  // layer 1: a = 1/y, N = {a, 2a, .., ya}
    int a = invp[y]; u128 N = 0; for (int k = 1; k <= y; k++) N |= bit(k * a % P);
    Ent *e = cur.find(N); e->w1 = (e->w1 + inv1[y]) % Q1; e->w2 = (e->w2 + inv2[y]) % Q2; e->wd += 1.0 / y;
  }
  u64 totS = 0, totE = 0, totC = 0, peak = 0;
  for (int b = 1; cur.n; b++) {
    // closing factor 1/(b+1)!
    u64 if1 = 1, if2 = 1; double ifd = 1; for (int k = 2; k <= b + 1; k++) { if1 = mulm(if1, inv1[k], Q1); if2 = mulm(if2, inv2[k], Q2); ifd /= k; }
    nxt.init(1 << 10); u64 E = 0, C = 0;
    for (size_t i = 0; i < cur.v.size(); i++) if (cur.used[i]) {
      Ent st = cur.v[i]; u128 N = st.key;
      for (int a = 1; a < P; a++) {
        u128 c = N; int s = 1;  // sigma
        for (int y = 1;; y++) {
          int na = P - a;
          s = (s + a) % P;
          if (c & bit(na)) {  // adding a gives 0
            if (s == 0) { C++; F1 = (F1 + mulm(mulm(st.w1, inv1[y], Q1), if1, Q1)) % Q1; F2 = (F2 + mulm(mulm(st.w2, inv2[y], Q2), if2, Q2)) % Q2; Fd += st.wd / y * ifd; }
            break;
          }
          c = c | bit(a) | rot(c, a);
          u128 K = dil(c, invp[s]);
          Ent *e = nxt.find(K); e->w1 = (e->w1 + mulm(st.w1, inv1[y], Q1)) % Q1; e->w2 = (e->w2 + mulm(st.w2, inv2[y], Q2)) % Q2; e->wd += st.wd / y;
          E++;
        }
      }
    }
    totS += cur.n; totE += E; totC += C; if (cur.n > peak) peak = cur.n;
    std::swap(cur, nxt);
  }
  F1 = mulm(F1, P - 1, Q1); F2 = mulm(F2, P - 1, Q2); Fd *= (P - 1);
  double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  if (F1 != F2 || !(fabs(Fd - (double)F1) <= 1e-6 * Fd)) {
    fprintf(stderr, "FATAL p=%d: residues disagree (F_q1=%llu F_q2=%llu F_double=%.6f)\n", P, (unsigned long long)F1, (unsigned long long)F2, Fd);
    return 1;
  }
  printf("m=%d F=%llu nodes=%llu edges=%llu peak=%llu t=%.1fs\n", P, (unsigned long long)F1, (unsigned long long)totS,
         (unsigned long long)totE, (unsigned long long)peak, secs);
  fflush(stdout);
  return 0;
}
