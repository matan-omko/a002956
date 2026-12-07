# How F(n) is computed

This document explains the exact method used for every value in `values.csv`. Each reduction it uses is
proved in `PROOFS.md`; lemma numbers below refer to that file. Nothing here is an approximation: every value is
an exact integer count, and any program failure aborts the run without recording a value.

## 1. What is counted

With m = n + 1, F(n) is the number of non-zero vectors x ∈ ℕⁿ with Σ i·xᵢ ≡ 0 (mod m) that are not a sum of
two such vectors. Read x as the multiset with xᵢ copies of i. The question then becomes counting **minimal
zero-sum sequences** (MZS) over Z_m that avoid 0. Such a sequence is a multiset with sum 0 (mod m) in which no
proper non-empty sub-multiset has sum 0 (Lemma 0). This is OEIS A002956(m) − 1.

The counts are far too large to enumerate one by one: F(200) ≥ p(201) − 1 ≈ 4·10¹², and the computed values
near m = 193 are about 6·10¹⁴. The method therefore counts sequences without listing them. It does this in
three layers:
- an exact search over zero-sum-free sequences (section 2);
- symmetry, so that only one representative per orbit is searched (section 3);
- for composite m, memoisation along the subgroup chain (section 5.1); for the largest primes, a second canonical
  rule that shares one tail search between many prefixes (section 5.2).

## 2. The base search: zero-sum-free sequences

**Bijection (Lemma 2).** Remove one copy of the largest element from an MZS T and you get a zero-sum-free
sequence S. S satisfies −σ(S) ≥ max(S), where −σ(S) is taken in [1, m−1]. Conversely, every such S closes to
exactly one MZS, S·(−σ(S)). So F counts zero-sum-free S with that closing condition, and the closing element
is never searched for.

Example, m = 5: T = {1, 1, 3} has sum 5 ≡ 0 and is minimal. S = {1, 1} has σ = 2, −σ = 3 ≥ max S = 1, and
S closes back to T.

**Incremental test (Lemma 3).** For a sequence S, let A(S) be its set of sub-multiset sums plus 0, and let
N(S) = −A(S). Then:
- S·b is zero-sum-free iff b ∉ N(S);
- the state updates as N(S·b) = N(S) ∪ (N(S) − b).

N(S) is an m-bit bitset, so each step costs one bit test, one rotate and one OR.

**DFS.** The search builds sequences in non-decreasing order from the empty one. Each step adds b ≥ last with
b ∉ N. A node is a leaf (one MZS) when g = −σ ≥ last. Every zero-sum-free multiset is visited exactly once.

## 3. Symmetry: one representative per unit-group orbit

The unit group U = (Z/m)* acts on sequences by x ↦ ux and maps MZS to MZS. The search visits only a canonical
subset E of the sequences and gives each a rational weight, so that the weighted count of E is the full count.
The weighting rule is Lemma 5: |X| = Σ_{T∈E} |U| / |W(T)|, where W(T) is the set of units that map T into E.

**Pivot classes (Lemma 6).**
- The pivot of T is d(T) = min over x ∈ T of gcd(x, m). It is unchanged by units, so the MZS split into one
  class per divisor d < m.
- Within a class, the canonical representatives are those that contain d itself as a most-frequent element of
  C_d = {x : gcd(x, m) = d}.
- A further **ratio condition** cuts the remaining freedom using the ratios ρ(y, x) = y·x⁻¹ (mod m/d).

The count is

  **F = Σ_{d | m, d < m} φ(m/d) · Σ_{T ∈ E_d} 1/N(T)**

Here N(T) ≥ 1 is a small integer that the DFS computes at the leaf (N ≤ 43 for m ≤ 201, size bound after
Lemma 6), and the term T = d^{m/d} is added in closed form. The DFS starts at the roots d^k and only adds larger
elements. It checks every condition on the prefix, so it prunes only subtrees that contain no canonical sequence.

**Second rule (Lemma 6').** The "top" rule drops the ratio condition. Its weight is N'(T) = |top(T)|, and it
shares no weight code with the ratio rule. It visits 1.3–1.6× more nodes. Getting equal answers from both
rules checks the ratio machinery independently.

**Dead-end filter (Lemma 9).** A candidate b is dropped when S·b provably has no leaf and no children. The
test uses only bit tests on N(S), so only the node count changes, never F.

**Double merge for primes (Lemma 19).** For prime m and the ratio rule, every canonical T whose second-smallest
label is 2 has the form T = 1^k 2^l 3^a 4^b · τ with τ ≥ 5. The prefix's subset sums are an interval [0, U], so
one tail search per mass U serves all prefixes of that mass, and the exact per-N counts are added to the same
histogram. This is a compile option of `zsg` (`-DDMERGE`); it changes no histogram entry.

## 4. Exact arithmetic

Weights are rationals 1/N. The orbit DFS programs (`zsc`, `zsg`) keep a histogram h[N] of integer counts and form
Σ h[N]/N exactly in unsigned 128-bit arithmetic. The memo programs (`sgmemo`, `sgg`) scale weights by
D = lcm(1..40) and abort if an N > 40 occurs; the GPU keeps 128-bit sums as two 64-bit words with explicit carry
(Lemma 15, B2). `rfg` joins tail and prefix counts with exact 128-bit products and checked additions. Each program
asserts:
- every N is in range;
- the final total is an integer (divisible by D, or by the denominators of the rational sum).

A failed assertion aborts the run without a value.

## 5. Large m

### 5.1 Composite m: the subgroup-chain memo (Lemma 10)

Pick a prime p | m and the subgroup H = pZ_m ≅ Z_n with n = m/p. Split every sequence as T = O ∪ E, where O
holds the elements outside H and E the elements in H.

**Split criterion (S1).** T is an MZS iff all of the following hold:
- O is zero-sum-free;
- σ(E) = −σ(O);
- no proper non-empty part of E has its sum in N(O) ∩ H.

**Key sufficiency (S2).** The number of completions E of a given O depends only on the key
K(O) = (N(O) ∩ H, σ(O)), read in Z_n. So:

  **F(m) = F(m/p) + B(m) + Σ_{O} G_n(K(O))**

where:
- B(m) counts the MZS that avoid H entirely;
- G_n(V, c) is the leaf count of the plain DFS of section 2, run in Z_n from the state (V, c).

**Pipeline.**
- **Level 0** runs the orbit-reduced DFS of section 3 over the alphabet outside H. Each node whose sum lies
  in H emits its key, with weight φ(m/d)/N (S5).
- **Keys are canonicalised** under the units of Z_n, because G is unit-invariant (S4). Equal keys merge in a
  hash table and their weights add. Millions of level-0 nodes collapse onto far fewer keys.
- **Level 1** runs the DFS from each distinct key once. That DFS again splits at a prime p' | n, emitting keys
  for level 2. This continues down the chain m → m/p → m/(pp') → …, and the last level is a plain DFS.

The answer is the weighted sum of the leaf counts. For prime m there is no proper subgroup, so no key is ever
emitted, and the method falls back to section 3.

**Slicing.** The total is linear in the keys, so the keys can be split into S slices by a hash. Each slice
re-runs level 0, keeps only its own keys, and runs the later levels on them. The type-B term and F(m/p) are
added once. This bounds memory at the cost of S level-0 passes.

**GPU reductions (Lemmas 12–14).** The GPU memo adds three reductions that change the work, not the total:
- a dead-end filter at level 0 that also requires "no emission" (Lemma 12);
- at levels ≥ 1, the leaf of each child is counted in the parent by one popcount, and children with no emission
  and no candidates are dropped (Lemma 13);
- keys with at most two free residues are evaluated inline by a bounded DFS instead of being emitted (Lemma 14).

**Full tables (Lemma 17).** When a key table passes its load limit, the pass is abandoned (inserts stop, the DFS
stops), its partial sums are discarded, and the level restarts with twice the slices. A printed value is computed
only from passes in which the table never filled.

### 5.2 Prime m: the peak-ratio rule with a first-gap split (Lemmas 20–24)

For F(197) and F(199) the program `rfg` uses a different canonical rule (Lemma 20). Its ingredients:
- **Rule (Lemma 20, R1, R2).** Only labels of peak multiplicity are compared. With U the peak set and a the least ratio
  from 1 to another peak label, T is canonical iff no two peak labels have ratio below a; its weight is
  (p−1)/e(U, a), e = #{x ∈ U : ax ∈ U}.
- **First-gap split (R3, R6).** Sorted labels split uniquely into a complete prefix, whose subset sums are the
  interval [0, u], and a tail of labels ≥ u + 2. The tail search depends on the prefix only through u, and on
  the canonical test through a few masks.
- **Join (R4, R5).** One tail search per (u, peak, a) job serves every prefix of that job. Tail leaves store a
  masked key; the host joins keys with the prefix summaries exactly.
- **Prefix DP (Lemma 21, R7, R7').** Prefixes are counted by a DP over a sufficient state instead of being enumerated.
- **Job roots (Lemma 21, R8, R9).** Jobs with a ≥ 2 run as separate roots; the a = 0 jobs of one mass share one merged root.
- **Filters and rewrites (Lemmas 22–24).** A dead-end prefilter and a forbidden-label mask remove only children
  the child test would reject (P1, Q0, Q1, P1'); the host DP runs per K in parallel with a serial replay (P2, I4);
  a table rule (Z1) and a range rule for 256-bit sets (T1); and eight rewrites W1–W8 that compute the same values.

## 6. Programs

| program | what it implements | lemmas | hardware |
|---|---|---|---|
| `cpu/src/bin/zsc.rs` | sections 2–4, orbit DFS, `--rule ratio` and `--rule top`, per-length counts, checksummed checkpoints | 2, 3, 5, 6, 6' | CPU |
| `cpu/src/bin/sgmemo.rs` | section 5.1, with slice checkpoint/resume | 10 | CPU |
| `cpu/src/bin/bf.rs` | brute force checker: re-checks each T from scratch (m ≤ 57) | 0–3 | CPU |
| `cpu/src/bin/dp.rs` | residue DP checker, shares no code with the DFS (m ≤ 60) | 4 | CPU |
| `gpu/zsg.cu` | sections 2–4 as a warp-cooperative DFS, ratio and top rules, dead-end filter; `-DDMERGE` adds the double merge for primes | 6, 6', 9, 18, 19 | GPU |
| `gpu/sgg.cu` | section 5.1 on the GPU, 128-bit-key lock-free hash table | 10, 12–17 | GPU (sm_75 and newer) |
| `gpu/rfg.cu` + `gpu/rfg_host.inc` | section 5.2, prime counter; built `-DRFG -DMINB=5` | 20–24 | GPU |
| `checkers/logblock.cpp` | orderless block DP for primes p ≤ 127, weights modulo two 61-bit primes; shares no code with the DFS | 2 | CPU |
| `a002956` (driver) | picks a backend per machine and a program per m (section 6.1) | – | any |

### 6.1 Backends and builds

`make gpu` builds every CUDA program for sm_75, sm_86, sm_87 and sm_120, plus compute_90 PTX for newer GPUs. The
driver `./a002956` reads the compute capability (`gpu/bin/devinfo`) and runs:
- cc ≥ 9.0: the GPU programs, whose `sgg` key table claims slots with a 128-bit compare-and-swap;
- cc 7.5–8.9: the same binaries, whose sm < 90 code claims slots by lock-then-publish (Lemma 16);
- no GPU, or `make cpu` only: `zsc` for prime m and `sgmemo` for composite m, with `--threads N`.
`-DSGG_CLAIM64` forces the lock-then-publish path on any GPU (used to test it on sm_120). On sm_75, which has no
`__reduce_or_sync`, `rfg` computes the same warp OR with five xor-shuffles (Lemma 24, W7). Neither switch changes the
sm_87 or sm_120 code of the production builds (identical SASS).

**`gpu/zsg.cu` details.** Each warp runs a DFS:
- frames live in a shared-memory stack, with a global spill stack;
- surplus work goes to a global queue for the next round;
- only blocks that can be resident at once are launched.

If a frame cannot be stored, the run aborts instead of losing work. The same source builds for sm_87 and
sm_120 without change (Lemma 18).

**`gpu/sgg.cu` details.**
- Level 0 uses the same warp DFS as `zsg`, with the level-0 dead-end filter (Lemma 12).
- Keys go through a per-warp raw-key cache before being canonicalised (Lemma 15, B7).
- Levels ≥ 1 count leaves in the parent and drop dead children (Lemma 13); small keys are evaluated inline
  (Lemma 14).
- Any overflow sets a fail flag, and the run prints no value; a full table restarts the level with more
  slices (Lemma 17).
- One source builds for sm_75 through sm_120. GPUs below sm_90 have no 128-bit compare-and-swap,
  so under `#if __CUDA_ARCH__ < 900` a slot is claimed in two steps: a 64-bit compare-and-swap locks the high
  word, then the claiming thread writes the low word, issues a fence, and publishes the high word (Lemma 16).

**`gpu/rfg.cu` details.** The host (`rfg_host.inc`) runs the prefix DP (R7, P2, I4), builds the jobs and the
merged a = 0 roots, and launches the tail search. The device runs a warp DFS per job with the filters of
Lemma 22 on W 64-bit words (W = 4 for p > 192, Lemma 23 T1). Tail keys go to a hash table; the host joins them
with the prefix summaries using exact 128-bit products and aborts on a non-integral bin, a counter overflow, a
table more than half full, or a failed start-up self-check (Barrett reduction, Z1). `-DMINB=5` only sets the
kernel's launch bounds.

## 7. Verification

Every value carries the list of independent sources that agree on it, in the `verified_by` column of
`values.csv`:

- **Brute force and independent methods.**
  - `bf` (m ≤ 57) re-checks each T from scratch.
  - The residue DP `dp` (Lemma 4, m ≤ 60) shares nothing with the DFS.
  - A plain enumeration without symmetry covers m from 40 to 87.
  - OEIS A002956 gives m ≤ 39, and an external implementation gives m = 64 and 125–128.
- **Two canonical rules.** The ratio and top rules agree in F and in the per-length counts.
- **Two programs.**
  - The CPU and GPU agree on F, canonical-leaf counts and node counts for m ≤ 113.
  - The memo agrees with the GPU orbit DFS on composites from 114 to 140 and at 142, 146, 158, 166 and 178.
  - `sgg` reproduces values.csv for every composite m = 4..140 and at 143, 155, 160, 161, 166, 170, 175–178
    before production (calibration runs; the `status` column of values.csv does not yet count them).
  - `rfg` reproduces values.csv at every prime 5..139; its per-(peak, size) bins equal the top rule at every
    prime 11..53, and a brute force agrees per bin at 5..37 (Lemma 20). Its 256-bit paths are unit-tested on the
    device at m = 193, 197, 199 (Lemma 24).
- **Necessary checks.**
  - F ≥ p(m) − 1 (Lemma 7).
  - Long-length counts match Ponomarenko's partition formula (Lemma 8).
  - For prime m, F(m) mod (m − 1) matches the unit-group congruence (Lemma 11).
- **Tags.**
  - SAME-PROGRAM marks values checked only by one program under two rules (m = 137, 139).
  - UNVERIFIED marks single-source values. F(197) and F(199) come from one rule (`rfg`); the unit-group
    congruence (Lemma 11) is their only further check, and no second independent rule has been run for them.
  - The method column records the kernel version, identified by its md5.

## 8. Which method gives which m

| m | primary method | status (release) |
|---|---|---|
| 2–113 | `zsc` / `zsg` (orbit DFS) | exact, at least two independent sources each |
| 114–181, composite | `sgmemo` or `zsg` | exact; cross-verified up to 140 plus 142, 146, 158, 166, 178; others single-source |
| 114–181, prime | `zsg` ratio rule | exact; top rule or unit congruence as second check |
| 191, 193 | `zsg` ratio rule | exact, single method plus unit congruence |
| 182–201, composite | `sgg` (GPU memo) on an RTX 5070 Ti | production running at release time; final values in values.csv |
| 197, 199 | `rfg` (peak-ratio rule) on a Jetson AGX Orin | production running at release time; final values in values.csv |

So m ≤ 181 is complete; 191 and 193 are done by `zsg`; the remaining m in 182..201 come from `sgg` (composites)
and `rfg` (197, 199).

## 9. Ideas tested and rejected

Each was measured, not assumed:

| idea | result |
|---|---|
| merged-state BFS (external proposal) | more states than our DFS has nodes |
| cut memo for primes | 0.9–1.1× against the ratio rule |
| parent-side leaf counting in the orbit DFS | correct but ~1.05×, within timing noise |
| closed forms for long sequences | they cover under 0.2% of F |
| Burnside / DP / character sums | no gain at this scale |
| depth-2 dead-end lookahead in `zsg` | ~1.25× on the CPU; not in the release |
