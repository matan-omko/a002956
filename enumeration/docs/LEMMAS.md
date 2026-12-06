# Lemma map for the exact enumeration

For each lemma the counting programs rely on, this file lists the programs that use it, where it is proved, and
what checks it. Lemma numbers refer to `enumeration/PROOFS.md`. Check ranges come from PROOFS.md and METHOD.md
section 7.

Lean names are full declaration names in the Lean project shipped at `lean/` (lake library `A002956`, Mathlib
v4.19.0). The audit output lists only the standard axioms (propext, Classical.choice, Quot.sound) for them, with no
`sorryAx`. Lean writes the group order as `n` and `a n` = A002956(n), so `a n − 1` is F of PROOFS.md with m = n.
The Lean declarations prove the mathematical statement. They do not show that the code implements it; for that,
see the checks column.

Program paths: `cpu/src/bin/{zsc,sgmemo,bf,dp}.rs`, `gpu/{zsg.cu,sgg.cu,rfg.cu}` (`rfg` includes `gpu/rfg_host.inc`),
`checkers/logblock.cpp`. `zsg -DDMERGE` builds `gpu/bin/zsg_dm`.

| lemma | used by | proved where | checked by |
|---|---|---|---|
| 0 vectors ↔ multisets; F = A002956(m) − 1 | bf; implicit in all counters | Lean: `A002956.Memo.atom_bag`, `A002956.Memo.card_atoms`, `A002956.Memo.atom_zero_mem`, `A002956.Memo.count_nonzero` (lean/A002956/MemoBridge.lean); `A002956.PrimePivot.cardinal` (lean/A002956/PrimePivot.lean) | bf against OEIS A002956(m) − 1 for m ≤ 39 |
| 1 length bound \|T\| ≤ m | naive method N only (not in the listed programs) | PROOFS.md Lemma 1. Lean proves the key step (a zero-sum-free vector has length < m): `A002956.DeepPointed.length_lt` (lean/A002956/DeepPointed.lean) | method N equals the other methods for m ≤ 39 |
| 2 bijection Φ: 𝓜 → zero-sum-free S with −σ(S) ≥ max S; remark #zsf = Σ \|supp T\| | zsc, sgmemo, bf, dp, zsg, sgg, rfg, logblock | Lean: `A002956.DeepPointed.largest_equiv`, `A002956.DeepPointed.largest_count` (bijection, including the empty sequence ↔ {0}), `A002956.DeepPointed.cut_free`, `A002956.DeepPointed.close_atom`, `A002956.closing_atom` (lean/A002956/Enumeration.lean); the remark is `A002956.DeepPointed.pointed`, `A002956.DeepPointed.support_sum` | bf re-checks every T from scratch (`bad=0`, m ≤ 57); m = 39 zero-sum-free node count 8 940 886 reproduced by bf and a plain enumeration |
| 3 incremental zero-sum-freeness, N(S·b) = N ∪ (N − b), DFS visits each zsf multiset once | zsc, sgmemo, bf, zsg, sgg, rfg | (b), (c) in Lean: `A002956.zeroFree_insert`, `A002956.blocked_insert`, `A002956.holes_insert` (lean/A002956/Enumeration.lean). (a), (d): PROOFS.md Lemma 3 | bf, dp (shares no code with the DFS, m ≤ 60), plain enumeration m = 40–87 agree with the DFS |
| 4 residue DP depends only on (A(S), σ(S)) | dp | PROOFS.md Lemma 4. Lean proves the closing step (whether S·E is an atom depends only on −A(S) and σ(S)): `A002956.Memo.completion_iff` (lean/A002956/Memo.lean) | dp equals the DFS counters for m ≤ 60 |
| 5 weighted orbit counting | zsc, sgmemo, zsg, sgg (rfg uses its own R1) | PROOFS.md Lemma 5. Lean proves the case of an equivariant selector (W(T) ↔ top(T), u·top(T) = top(uT)): `A002956.PrimePivot.weighted` (lean/A002956/PrimePivot.lean) | integrality assertion on every run; two canonical rules agree (Lemma 6') |
| 6 pivot classes and ratio rule, \|W(T)\| = \|St_d\|·N(T) | zsc (`--rule ratio`), sgmemo and sgg (level 0), zsg | PROOFS.md Lemma 6 (corrected after independent review) | ratio rule equals brute force (N, B) for m ≤ 39, dp and plain enumeration on their ranges; equals the top rule in F and per length for m = 2..60 and 71; integrality assertion |
| 6' top rule, weight \|top(T)\| | zsc `--rule top`, zsg `--rule top` | PROOFS.md Lemma 6'. Lean for prime m (pivot d = 1): `A002956.PrimePivot.prime_weighted`; per-bin integrality `A002956.PrimePivot.prime_tie_size`, `A002956.PrimePivot.prime_bin` (lean/A002956/PrimePivot.lean) | top = ratio for m = 2..60 and 71 (independent review); integrality assertion |
| 7 partitions of m are MZS; F ≥ p(m) − 1 | verification; the U = p / u = p terms of Lemma 19 O2 and Lemma 20 R3 | Lean: `A002956.Prefix.atom_exact` (lean/A002956/Prefix.lean) | lower bound holds for every value in values.csv |
| 8 long sequences (Ponomarenko) | cross-check only | external: Ponomarenko, Integers 4 (2004) A24, Thm 4.3 | per-length output matches |
| 9 dead-end filter (DEADEND=1, DE_K=3) | zsg; sgg level 0 through Lemma 12 | GPU-level lemma, PROOFS.md Lemma 9, reviewed by independent review | F = values.csv and canon = unfiltered run for m = 2..113, both rules; host path m = 2..64 |
| 10 subgroup-chain memo S1–S5 | sgmemo, sgg | PROOFS.md Lemma 10 (S1–S5 confirmed by independent review). Lean, in lean/A002956/Memo.lean: S1 `A002956.Memo.atom_iff`, `A002956.Memo.completion_iff`; S2 (restriction to H, key sufficiency) `A002956.Memo.completion_map`, `A002956.Memo.completion_count`, `A002956.Memo.count_congr`, `A002956.Memo.same_reads`; chain step `A002956.Memo.split_map`, `A002956.Memo.split_count`; S4 `A002956.Memo.count_equiv`. S3 (DFS leaves ↔ completions) and S5 (orbit weights at level 0): PROOFS.md only | sgmemo F = values.csv for m = 2..100; memo = zsg on composites 114–140, 142, 146, 158, 166, 178 |
| 11 unit-group congruence mod m − 1 | checksum only (tag UC) | PROOFS.md Lemma 11 | every prime m ≤ 193 |
| 12 level-0 dead-end filter of the memo | sgg | GPU-level lemma, PROOFS.md Lemma 12, reviewed by independent review | sgg = values.csv for composites 4..140 and 143, 155, 160, 161, 166, 170, 175–178 |
| 13 leaf counted in the parent, dead children (levels ≥ 1) | sgg | GPU-level lemma, PROOFS.md Lemma 13, reviewed by independent review | as Lemma 12 |
| 14 inline evaluation of dense keys | sgg (`small_G`, KINL = 2) | GPU-level lemma, PROOFS.md Lemma 14, reviewed by independent review | as Lemma 12 |
| 15 memo bookkeeping B1–B9 | sgg | GPU-level lemma, PROOFS.md Lemma 15, reviewed by independent review | as Lemma 12; B8 reciprocal checked at start-up |
| 16 slot claim without 128-bit CAS (sm < 90) | sgg | GPU-level lemma, PROOFS.md Lemma 16, reviewed by independent review | m = 4..140 on the sm_87 build; `tests/run_tests.sh gpu-claim64` |
| 17 full key table (g_full, patches P1/P2) | sgg | GPU-level lemma, PROOFS.md Lemma 17, reviewed by independent review | m = 4..140 and calibration runs 143–178 (170, 176, 178 restarted with two slices) |
| 18 zsg needs no change on sm_87 | zsg | PROOFS.md Lemma 18 (feature inventory of the source) | same source compiles for sm_87 and sm_120 |
| 19 double merge O1–O6 | zsg `-DDMERGE` (prime m ≥ 11) | GPU-level lemma, PROOFS.md Lemma 19, reviewed by independent review. Lean for the O2 prefix facts: `A002956.Prefix.complete_cons_iff`, `A002956.Prefix.Complete.bound`, `A002956.Prefix.merge`, `A002956.Prefix.atom_exact` (lean/A002956/Prefix.lean) | canon(merged) = canon(non-merged) at every m timed; h_2 = CPU reference at 71, 83, 101, 113 (host 11, 13, 29) |
| 20 peak-ratio rule, first-gap split R1–R6 | rfg | GPU-level lemma, PROOFS.md Lemma 20, reviewed by independent review. Lean: R1 `A002956.Ratio.prime_weighted` (lean/A002956/Ratio.lean); R2 `A002956.Ratio.eligible`, `A002956.Ratio.edge`, `A002956.Ratio.doubling` (a = 2); R3 `A002956.Prefix.unique_split`, `A002956.Prefix.Complete.bound`, `A002956.Prefix.atom_exact`, `A002956.Prefix.merge`, `A002956.PrimeTies.top_add`, `A002956.PrimeTies.amalgamate` (lean/A002956/PrimePivot.lean); R4 `A002956.Ratio.safe_union`, `A002956.Ratio.edges_union` (lean/A002956/RatioMasks.lean); R5 in part `A002956.Ratio.prune`, `A002956.Ratio.merge`. R6: PROOFS.md only | brute force p = 5..37 per (k, \|U\|, \|W\|); per-(k, t) bins = top rule at primes 11..53, all integral; F = values.csv at primes 5..139 |
| 21 prefix DP and job roots R7, R7', R8, R9; Barrett reduction | rfg (host DP, roots) | GPU-level lemma, PROOFS.md Lemma 21, reviewed by independent review. `A002956.Ratio.obstruction` (lean/A002956/RatioCheck.lean) shows (mass, length, peak, ties) is not enough as a prefix key, so R7 keeps masks | job checksum = explicit enumeration at primes 5..53; R7' at 101, 113; R9 histograms = unmerged build at 11..43; Barrett checked on all 2^16 inputs at start-up |
| 22 candidate filters and host reorganisation P1, Q0, Q1, P1', P2, I4 | rfg | GPU-level lemma, PROOFS.md Lemma 22, reviewed by independent review | node counts = unfiltered build at 113, 131; job checksums = serial run at 113, 131; bins = top rule 11..53 at W native and 4; GPU F = values.csv 53..139 at W = 3, 4 |
| 23 table and range rules Z1, T1 | rfg | GPU-level lemma, PROOFS.md Lemma 23, reviewed by independent review | Z1 equivalence checked by the host for every merged u; host aborts W = 4 with m > 224; W = 4 run at 139 |
| 24 rewrites W1–W8 | rfg | rewrite: computes the same value (PROOFS.md Lemma 24, reviewed by independent review) | all-old build = production at 139, W = 4; device tests at 193, 197, 199 (all mismatches 0) |
| block-DP identity exp(−ln(1−t)) − 1 = t/(1−t) and the σ-anchor | logblock | not in PROOFS.md (stated in the logblock header) | checked exactly on all multisets of size ≤ 7 over 4 labels; logblock = values.csv on primes 3..53 |

## Lemmas with no machine-checked proof

- Lemma 3(d) (the DFS visits each zsf multiset once) and the full statement of Lemma 4.
- Lemma 5 in general (Lean covers only the equivariant-selector case) and its invariant-weight form in Lemma 10 S5.
- Lemma 6 (ratio rule, all m) and Lemma 6' for composite m.
- Lemma 8 (external theorem) and Lemma 11.
- Lemma 9 and Lemma 10 S3 (DFS-leaf correspondence) and S5.
- Lemmas 12–18 (GPU memo and build facts).
- Lemma 19 except the O2 prefix facts.
- Lemma 20 R6 and the search-level part of R5.
- Lemmas 21–24.
- The block-DP identity used by logblock.

F(197) and F(199) rest on Lemmas 20–24. Lean covers R1–R4 and part of R5; Lemmas 21–24 are code-level and have
only the independent review and the numerical checks above.

## Tag notes (source comments)

- `gpu/sgg.cu` cites "Lemmas 12-15 L1", "L2", "L3"; these are Lemma 13, Lemma 14 and Lemma 12. Its "Lemmas 12-15 B7"
  and "B9" are Lemma 15 B7 and B9. Its "P1/P2" are the g_full patches of Lemma 17, not the `rfg` P1/P2 of Lemma 22.
- `gpu/zsg.cu` cites "Lemma 19 L4" for the DMERGE weight table; this is Lemma 19 O4.
- `gpu/rfg.cu` keeps the Lemma 9 dead-end code from `zsg`, but `cands()` returns `cands_rfg()` before reaching it, so
  `rfg` does not use Lemma 9. Its dead-end filter is P1 (Lemma 22).
- In `checkers/logblock.cpp`, Q1 and Q2 are two 61-bit moduli, not lemma tags.
