# PROOFS

Notation. m ≥ 2, G = Z_m. A *sequence* is a finite multiset over G. Elements are identified with their
least non-negative representative in [0, m−1]; "x ≤ y" and "max" refer to these integers.
σ(S) is the sum in G. Σ(S) is the set of sums of non-empty sub-multisets of S, and A(S) = Σ(S) ∪ {0}.
S is *zero-sum-free* (zsf) if 0 ∉ Σ(S). T is a *minimal zero-sum sequence* (MZS) if T is non-empty,
σ(T) = 0, and no proper non-empty sub-multiset has sum 0.
F(n) with m = n+1 is the number of MZS over Z_m that do not contain 0. The only MZS containing 0 is {0},
so F(n) = A002956(m) − 1.

Each lemma below is also checked numerically; the checks are listed with the lemma and summarised in
METHOD.md section 7. Lemmas 0–11 cover the CPU programs and the orbit DFS; Lemmas 12–24 cover the GPU
subgroup memo (`sgg`), the double merge (`zsg -DDMERGE`) and the prime counter `rfg`.

---

## Lemma 0 (vectors ↔ multisets)
A non-zero x ∈ N^n with Σ i·x_i ≡ 0 (mod m) is the multiset T_x with x_i copies of i ∈ {1..n} = Z_m∖{0}.
Addition of vectors corresponds to multiset union, and x is "not X+Y for non-zero solutions X, Y" iff
T_x has no partition into two non-empty zero-sum sub-multisets. That holds iff T_x has no proper
non-empty zero-sum sub-multiset U, because then T_x∖U is also non-empty and zero-sum. So F(n) is the
number of MZS over Z_m that avoid 0. ∎

## Lemma 1 (length bound; used only by the naive method N)
An MZS T has |T| ≤ m.
*Proof.* Any sequence s_1..s_m of length m has a non-empty zero-sum block. Among the m+1 prefix sums
0, s_1, s_1+s_2, …, two are equal in Z_m, and their difference is a block sum. If |T| > m, then
T minus one element has length ≥ m and contains a proper non-empty zero-sum sub-multiset. ∎

## Lemma 2 (bijection with zero-sum-free sequences)
Let 𝓜 be the set of MZS without 0, and let 𝓩 = { S ≠ ∅ zsf : −σ(S) ≥ max(S) }, where −σ(S) is taken in [1, m−1].
Then Φ(T) = T minus one copy of max(T) is a bijection 𝓜 → 𝓩, with inverse Ψ(S) = S·g, g = −σ(S).

*Proof.* Let T ∈ 𝓜. No non-zero single element is zero-sum, so |T| ≥ 2, S = Φ(T) is non-empty, and S is
zsf because it is a proper sub-multiset of a minimal T. σ(S) = −max(T), so −σ(S) = max(T) ≥ max(S), and Φ(T) ∈ 𝓩.

Now let S ∈ 𝓩. σ(S) ≠ 0 since S is zsf, so g ∈ [1, m−1] and T = S·g is zero-sum. Suppose U ⊊ T is
non-empty and zero-sum. If U contains no copy of g that we added, then U ⊆ S, a contradiction. Otherwise
U = U'·g with U' ⊆ S, and T∖U = S∖U' is non-empty (U is proper) with σ(T∖U) = σ(T) − σ(U) = 0.
That is a zero-sum sub-multiset of S, a contradiction. So T ∈ 𝓜. Since g ≥ max(S), max(T) = g and
Φ(Ψ(S)) = S. Ψ(Φ(T)) = T is immediate. ∎

*Remark (used for cost estimates).* The proof of minimality never used g ≥ max S. So every zsf S closes to
an MZS S·(−σS), and the zsf sequences correspond to pairs (T, t ∈ supp T). Hence
#zsf = Σ_{T∈𝓜} |supp T|. This is the node count of method E. Checked: the m=39 node count 8 940 886 is
reproduced by `bf` and by a plain enumeration.

## Lemma 3 (incremental zero-sum-freeness; the DFS)
(a) A sub-multiset of a zsf sequence is zsf.
(b) If S is zsf and b ∈ Z_m∖{0}, then S·b is zsf iff −b ∉ A(S).
(c) A(S·b) = A(S) ∪ (A(S) + b), and with N(S) := −A(S): N(S·b) = N(S) ∪ (N(S) − b).
(d) The DFS that starts from ∅ and extends a nondecreasing sequence by b ≥ last, keeping only zsf
    sequences, visits every non-empty zsf multiset exactly once.

*Proof.* (a) is clear. (b): a new zero-sum sub-multiset must use the added b, so it has the form U'·b with
U' ⊆ S (U' may be empty, and may contain other copies of b) and σ(U') = −b. Such a U' exists iff
−b ∈ A(S). (c) follows by definition. (d): write a zsf multiset in nondecreasing order. By (a), every prefix
is zsf, so the DFS reaches it along exactly one path. ∎

Methods B, E, C, C2 and D all rest on Lemmas 2 and 3. Method N rests only on Lemmas 0 and 1.
Method B re-checks each T with an independent from-scratch test: T is minimal iff σ(T) = 0 and T minus
any single element is zsf. That gives an independent numerical check of Lemma 2; the `bad=0` count that
`bf` prints is that check.

## Lemma 4 (the residue DP, method D)
Process residues a = 1, 2, …, m−1 in order. For a zsf S whose elements are all < a, its admissible
extensions using only elements ≥ a, and whether each extension satisfies the Lemma-2 condition, depend only
on the pair (A(S), σ(S)).
*Proof.* By Lemma 3(b,c), whether S·R is zsf for R = r_1 ≤ r_2 ≤ … is determined step by step from A(S)
alone. The Lemma-2 condition for S·R, with R non-empty, is −(σ(S)+σ(R)) ≥ max R; it uses σ(S) and R only.
So we can merge prefixes with equal (A, σ) and add their counts. At residue a we choose its multiplicity
j ≥ 0. The extension with j ≥ 1 has maximum a, so we count it iff −σ ≥ a after adding it. ∎

## Lemma 5 (weighted orbit counting)
Let a finite group H act on a finite set X. Let E ⊆ X be such that W(T) := {u ∈ H : uT ∈ E} is non-empty
for every T ∈ X. Then |X| = Σ_{T'∈E} |H| / |W(T')|.
*Proof.* Σ_{T∈X} 1 = Σ_{T∈X} Σ_{u∈W(T)} 1/|W(T)|. Substitute T' = uT, so that T = u^{-1}T'. For a fixed
T' ∈ E, each u ∈ H gives one pair. Also W(u^{-1}T') = W(T')·u, which has the same size. The sum is
therefore Σ_{T'∈E} Σ_{u∈H} 1/|W(T')| = Σ_{T'∈E} |H|/|W(T')|. ∎

H = U(Z_m) acts on sequences by x ↦ ux. This action preserves sums up to the factor u and preserves
sub-multiset structure, so it maps 𝓜 to 𝓜.

## Lemma 6 (pivot-class canonical set; methods C and C2)
For T ∈ 𝓜 define the *pivot* d(T) = min_{x∈T} gcd(x, m). This is a divisor of m with d < m, and it is
invariant under H. Every x ∈ T has x ≥ gcd(x,m) ≥ d, so min(T) ≥ d, and every y < d has gcd(y,m) ≤ y < d
and cannot occur in T. In general min(T) > d is possible (m = 5, T = {2,3}: d = 1). **But for T ∈ E_d (below),
d ∈ T, so d = min(T)**; the DFS uses this, since it starts from d^k and places only larger elements.
(Correction after independent review: an earlier draft claimed d = min(T) for every T.)

Fix d and let m' = m/d. Write C_d = {x : gcd(x,m) = d} = d·U(Z_{m'}) and dZ_m = {x : d | x}.
* H acts transitively on C_d. The stabiliser of d is St_d = {u : u ≡ 1 (mod m')}, and
  |St_d| = φ(m)/φ(m') because U(Z_m) → U(Z_{m'}) is onto.
* For x ∈ C_d and y ∈ dZ_m define ρ(y, x) = d·((y/d)·(x/d)^{-1} mod m'). This is well defined because x/d
  is a unit mod m'. ρ(uy, ux) = ρ(y, x) for u ∈ H, since u·z for z ∈ dZ_m depends only on u mod m'.
  ρ(y, x) = d ⟺ y = x. For j ≥ 1 write x∘j := d·((x/d)·j mod m'), the y with ρ(y,x) = jd.

For T with pivot d let k = mult_T(d), let top(T) = {x ∈ C_d ∩ supp T : mult_T(x) = max_{z∈C_d} mult_T(z)},
and let R(T) = min{ρ(y,x) : x ∈ top(T), y ∈ supp(T) ∩ dZ_m, y ≠ x}. R(T) is undefined if
supp(T) ∩ dZ_m has a single element. R is H-invariant.

**Canonical set.** E_d = {T ∈ 𝓜 : d(T) = d, d ∈ top(T), and either supp(T)∩dZ_m = {d}, or the smallest
element r of supp(T)∩dZ_m∖{d} equals R(T)}.

**Claim.** For T ∈ 𝓜 with pivot d, |W(T)| = |St_d|·N(T), where W(T) = {u : uT ∈ E_d} and
N(T) = #{x ∈ top(T) : R(T)∘x ∈ supp T}, or N(T) = 1 if supp(T)∩dZ_m is a single element.
Also N(T) ≥ 1.

*Proof.* uT has pivot d. Since u maps C_d to C_d and preserves multiplicities, d ∈ top(uT) iff
x := u^{-1}d ∈ top(T). For each x ∈ top(T), exactly |St_d| units u satisfy u^{-1}d = x.

Single-element case: supp(T) ∩ dZ_m is a single element. It lies in C_d, so it is the unique element of
top(T), and the other condition is vacuous. So |W| = |St_d|.

Otherwise suppose d ∈ top(uT). Every y' ∈ supp(uT) ∩ dZ_m∖{d} satisfies y' = ρ(y', d) ≥ R(uT) = R(T).
So the smallest such y' equals R(T) iff R(T) ∈ supp(uT), iff u^{-1}R(T) ∈ supp(T). From u^{-1}d = x we
get u^{-1} ≡ x/d (mod m'), hence u^{-1}R = d·((R/d)(x/d) mod m') = R∘x. This does not depend on which u
in the coset we take. Summing over x gives |W| = |St_d|·N(T).

N(T) ≥ 1: take a pair (x, y) attaining R(T); then y = R∘x ∈ supp T and x ∈ top(T). ∎

**Formula.** Apply Lemma 5 separately to each pivot class X_d = {T ∈ 𝓜 : d(T) = d}, with H = U(Z_m):

  F = Σ_{d | m, d < m}  φ(m/d) · Σ_{T ∈ E_d} 1 / N(T).

The term for T = d^{m/d} (in E_d, N = 1) is φ(m/d). These are the φ(m/d) sequences x^{m/d}, x ∈ C_d.
We add it in closed form. The rational sum is computed exactly; the program asserts it is an integer.

**The DFS enumerates exactly E_d∖{d^{m/d}}.** Roots are S = d^k for k = 1..m'−1. Later elements are > d.
The allowed elements are those y with gcd(y,m) ≥ d. Leaves are T = S·g with g = −σ(S) ≥ max S (Lemma 2),
subject to the checks below.
1. *Pivot.* d ∈ T, and every element has gcd ≥ d. The closing element g must also satisfy gcd(g,m) ≥ d;
   otherwise T has a smaller pivot and is counted under that one.
2. *mult(d) = k.* d is placed only at the root. g = d is possible only at the root, where it gives
   T = d^{k+1}. That is zero-sum only if k+1 = m', which is the closed-form case, and it is skipped.
3. *C_d multiplicities ≤ k.* This is checked whenever the multiplicity of a C_d element increases,
   including for g. U* is the set of C_d elements whose multiplicity equals k; at the leaf it equals top(T).
4. *Ratio condition.* "R(T) = r" ⟺ ρ(y, x) ≥ r for all x ∈ top(T) and y ∈ supp(T)∩dZ_m with y ≠ x
   (the pair (d, r) attains r). Equivalently y ∉ Q_r[x] := {x∘j : 2 ≤ j ≤ r/d − 1}, because x∘1 = x and
   ρ takes values in dZ_m.
   Elements are placed in increasing order, so r is the first element of dZ_m∖{d} placed (possibly g).
   Just before that placement U* = {d}: any other C_d element lies in dZ_m and would have set r earlier.
   If k = 1 and the element that sets r is itself in C_d, it joins U* in the same step: r is set first,
   then Q_r of the new element is checked against supp and added to forb (code: `child`, `leaf`).
   Each pair (x, y) is checked when the later of its two events happens:
   * y is placed: y ∉ forb := ∪_{x∈U*} Q_r[x];
   * x joins U*: supp ∩ Q_r[x] = ∅, then forb ∪= Q_r[x].

   x∘j = x only for j ≡ 1 (mod m'), so x ∉ Q_r[x] and the pair (x, x) is never tested. Elements outside
   dZ_m have no ratio constraint.
5. *Weight.* At the leaf, N(T) = #{x ∈ U* : r∘x ∈ supp T}, or 1 if r is unset.

Every check is a necessary condition on the prefix. Together, the checks at the leaf are exactly the
definition of E_d. So the DFS prunes only non-canonical subtrees and accepts exactly E_d∖{d^{m'}}. ∎

*Size of N.* N(T) <= |top(T)| <= |supp T|. A zero-sum-free subset of Z_m has at most 3·sqrt(m) elements (Olson,
Acta Arith. 28 (1975)). T minus one copy of max T is zsf (Lemma 2), its support is a zsf set, and supp T has at most
one more element. So |supp T| <= 3·sqrt(m) + 1, and N <= 43 for m <= 201. The same holds for every zsf multiset S, since supp S is contained in the
support of the MZS S·(−σ(S)) (remark after Lemma 2). The programs do not rely on this bound for correctness where
they check N at run time (zsc, sgmemo, sgg, rfg, the merged path of Lemma 19); see the remark on zsg in Lemma 19 O5.

*Numerical checks.* C2 equals brute force (methods N, B) for m ≤ 39, and also equals the independent
methods D (DP) and E (plain enumeration) on their whole ranges (METHOD.md section 7). Each F is assembled from
Σ_d φ(m/d) Σ c_N/N, and the program asserts that this sum is an integer, which is a further consistency check.

## Lemma 7 (sanity bound used in verification)
Every partition λ of m into parts in [1, m−1] is an MZS: its integer sum is m, and a proper non-empty
sub-multiset has integer sum strictly between 0 and m. Distinct partitions are distinct multisets.
So F(n) ≥ p(m) − 1. ∎

## Lemma 8 (long sequences; used only as a cross-check, not in the main count)
For m ≥ 10 and length k > 2m/3, |𝓜_k| = φ(m)·p_k(m), where p_k counts partitions into exactly k parts
(Ponomarenko, Integers 4 (2004) A24, Thm 4.3). We use it only as an external check of the per-length
output and rely on it for no value.

## Lemma 6' (the "top" canonical set; `zsc --rule top`, `zsg --rule top`)
(Lemma 6 without its ratio condition. This rule is the independent check of the ratio machinery that an
independent review recommended.)

Notation as in Lemma 6: pivot d = d(T), m' = m/d, C_d = d·U(Z_{m'}), St_d = {u ∈ H : u ≡ 1 (mod m')}, and
top(T) = {x ∈ C_d ∩ supp T : mult_T(x) = max_{z∈C_d} mult_T(z)}.

**Canonical set.** E'_d = {T ∈ 𝓜 : d(T) = d and d ∈ top(T)}, i.e. d ∈ T and no element of C_d occurs more
often in T than d. For T ∈ E'_d, d ∈ T, so min(T) = d (as in Lemma 6). Also E_d ⊆ E'_d.

**Claim.** For T ∈ 𝓜 with pivot d, |W'(T)| = |St_d|·|top(T)|, where W'(T) = {u ∈ H : uT ∈ E'_d}, and
|top(T)| ≥ 1.

*Proof.* T has pivot d, so some element of T has gcd d with m and lies in C_d. So C_d ∩ supp T ≠ ∅, the
maximum multiplicity over C_d is attained, and top(T) ≠ ∅. uT has pivot d for every u ∈ H. u maps C_d
bijectively to C_d and preserves multiplicities, so top(uT) = u·top(T). Hence uT ∈ E'_d ⟺ d ∈ u·top(T) ⟺
x := u^{-1}d ∈ top(T). For each x ∈ top(T) ⊆ C_d, the set {u : ux = d} is non-empty because H is transitive
on C_d, and it is a coset of St_d, so it has |St_d| elements. These cosets are disjoint for distinct x.
Summing over x gives |W'(T)| = |St_d|·|top(T)|. ∎

There is no ratio condition, so the weight depends only on the multiplicity profile of T on C_d. Unlike
Lemma 6, the claim needs neither ρ nor R(T), nor the single-element case.

**Formula.** Lemma 5 on each pivot class X_d with H = U(Z_m), and |H|/|St_d| = φ(m') (Lemma 6), give

  F = Σ_{d | m, d < m}  φ(m/d) · Σ_{T ∈ E'_d} 1 / |top(T)|.

T = d^{m/d} lies in E'_d with top = {d}, so it contributes φ(m/d). It is added in closed form as in Lemma 6.
|top(T)| is at most the number of distinct elements of T. The rational sum uses the same exact arithmetic
and the same assertions as Lemma 6 (zsc asserts 1 ≤ N < NMAX = 64 and panics otherwise; the final sum must
be an integer).

**The DFS enumerates exactly E'_d∖{d^{m/d}}.** It is the DFS of Lemma 6 with every Q_r[x] = ∅ (code: `build`
skips the Q tables when `ratio` is false, so `forb` stays empty; GPU: the Q table is all zero). Checks 1
(pivot), 2 (mult(d) = k, root skip) and 3 (C_d multiplicities ≤ k) are unchanged. Together they say exactly
"d(T) = d and d ∈ top(T)": d has multiplicity k, and every other element of C_d has multiplicity ≤ k. Check 4
(ratio) becomes vacuous: every test "supp ∩ Q_r[x] = ∅" and "y ∉ forb" passes. The register r is still set,
but it is used only by the ratio weight. U* is maintained as in Lemma 6 (an element joins U* when its
multiplicity reaches k, including g at the leaf, and d is in U* from the root), so at the leaf U* = top(T).
5'. *Weight.* At the leaf, N'(T) = |U*| = |top(T)| (zsc `leaf`: popcount of `ustar` when `!ratio`; zsg
    `leafN2`: `if (!c.ratio) n = popcount(ustar)`).
Every check is a necessary condition on the prefix: multiplicities only grow, and an element of C_d whose
multiplicity exceeds k cannot drop again. The leaf checks are exactly the definition of E'_d. So the DFS prunes
only subtrees with no element of E'_d and accepts exactly E'_d∖{d^{m'}}. ∎

*Relation to Lemma 6 and cost.* Both rules count the same F by Lemma 5, but they share no weight code: rule
top never reads Q, forb, comp or R. Equality of the two rules per m and per length therefore checks Lemma 6's
claim |W(T)| = |St_d|·N(T) and its implementation (the Q sets, forb, r, N) on every orbit the runs visit. It
does not check what both rules share: the zsf DFS (Lemma 3), the pivot classes, multiplicity caps, the closed
form, and the rational sum. E'_d is larger than E_d by about |top|, so the top rule visits 1.3–1.6× the nodes
(independent review, m = 53–60; m = 71: 1.12e8 against 7.33e7 nodes).

*Numerical checks.* Rule top equals rule ratio in F and in every per-length count for m = 2..60 (independent
review) and at m = 71. The integrality assertion holds for every m run.


## Lemma 9 (dead-end filter; `gpu/zsg.cu`, defaults DEADEND=1, DE_K=3)
(Found sound by independent review. The same filter is used at level 0 of `sgg`, Lemma 12.)
```
Notation as in PROOFS.md Lemmas 3, 6, 6'. A DFS node is a prefix S with N = N(S) = -A(S) (0 in N), sigma = sigma(S),
g = -sigma in [1, m-1], last = max S. C(S) = cands0(S) is the unfiltered candidate set of the code:
    C(S) = {x > last : allowed(x), x notin N, x notin forb(S)}  u  {last : S not a root, last notin N}.
The node S*b (b in C(S), child() succeeded) contributes: 1 to `nodes`, its own leaf weight leafN2(S*b), and the
contributions of its children S*b*x, x in C(S*b). F and canon are sums of leaf weights only.

Statement. Let b in C(S) and suppose
  (i)  (g - b mod m) < b                     [as integers in [0, m-1]], and
  (ii) for every x in C(S) with x >= b:  (b + x mod m) in N(S).
Then leafN2(S*b) = 0 and C(S*b) is empty. So the subtree of S*b is the single node S*b, with no counted leaf, and
removing b from the candidate set of S changes neither F nor canon (nor any per-N histogram entry); only `nodes` drops.

Proof.
(a) Own leaf. leafN2(S*b) returns 0 unless g' >= last(S*b) = b, where g' = m - sigma(S*b) = (g - b) mod m as an
    integer in [1, m] (the code's first test `g < last`). (i) says g' < b. [g' = m cannot pass either: allowed(m) = 0.]
(b) Children. S*b is never a root, so C(S*b) = {x > b : allowed, x notin N(S*b), x notin forb(S*b)} u {b : b notin N(S*b)}.
    N(S*b) = N u (N - b) (Lemma 3c; child(): t.n = s.n | rot_down(s.n, b)). So x in C(S*b) implies x >= b, x notin N,
    and x notin N - b, i.e. b + x notin N.
    It remains to see x in C(S). If x = b: b in C(S) by assumption. If x > b >= last: allowed(x) and x notin N hold;
    x notin forb(S) because forb only grows along a path: child() copies s.forb and then only ORs into it, except for
    the assignment t.forb = Q[b*m + d] when s.r = 0, and s.r = 0 implies s.forb = 0 (induction from the root: while
    r = 0 the only updates are forb |= Q[0*m + b], and row r = 0 of Q is never written, so it is all zero; under the
    top rule and under -DNOQ every Q is zero). So forb(S) subset of forb(S*b) and x in C(S).
    Hence C(S*b) is a subset of {x in C(S) : x >= b, b + x notin N(S)}, which is empty by (ii).
(c) A node with leafN2 = 0 and no candidates adds nothing to the histogram h[] and is not pushed; the DFS below S
    is otherwise unchanged (each child of S is processed independently of its siblings). The test reads only N(S),
    sigma(S) and C(S), none of which depends on the canonical rule, so it holds for both rules (Lemma 6 and 6'). ∎

Remarks.
1. Both conditions are necessary-only relaxations in the safe direction: (i) ignores allowed(g'), the pivot/multiplicity/
   ratio checks of leafN2; (ii) ignores the canonical checks of child(). A candidate that is kept may still be dead.
2. Partial application is sound: testing only some candidates of S (the K largest, DE_K) or only nodes with few
   candidates (DE_THR) removes a subset of the provably dead children. For the j-th largest candidate x_j of C(S) the
   candidates >= x_j are exactly x_0 > ... > x_j, so (ii) is j+1 bit tests of N; K candidates cost K(K+1)/2 tests.
3. Depth 2 (DEADEND=2, generic loop only): b is also dead if (i) holds and every x in C(S), x >= b, b + x notin N has
   (g - b - x mod m) < x and no y in C(S), y >= x with b + y, x + y, b + x + y all notin N (for y = x: 2x, b + 2x).
   Proof: apply the lemma to S*b and its child x with N(S*b*x) = N u N-b u N-x u N-b-x and C(S*b*x) subset of
   {y in C(S), y >= x}; then S*b has no leaf and each of its children is a dead single node.
4. Relation to reachability: this is the first step of the reachability fixpoint (E-walks of length 2 inside the
   complement of N, plus the one-element completion g' >= b); the reflection c - A is automatic because N is
   symmetric under n -> g - n.

Verified (2026-12-05): F = values.csv (and A002956 - 1 for m <= 64), canon equal to the unfiltered GPU runs, for
every m = 2..113 under both rules (GPU, DE_K=3), and on the host path for m = 2..64 (DE_K=3, full depth 1, depth 2).
```

## Lemma 10 (subgroup-chain memo with orbit weights; `sgmemo`)
(S1–S5 confirmed by independent review.)
```
Notation as in PROOFS.md: G = Z_m, sequences = finite multisets, sigma(S) the sum, Sigma(S) the set of sums of
non-empty sub-multisets, A(S) = Sigma(S) u {0}, N(S) = -A(S), zsf = zero-sum-free, MZS = minimal zero-sum sequence,
U = U(Z_m) acting by x -> ux. F(m) = number of MZS over Z_m \ {0}; F(1) = 0.
Implementation: cpu/src/bin/sgmemo.rs (CPU) and gpu/sgg.cu (GPU, Lemmas 12-17). Numerical check: F equal
to values.csv for every m in 2..100.

Fix a prime p | m, H = pZ_m (cyclic of order n = m/p; x -> x/p identifies H with Z_n), and write every sequence T
over Z_m \ {0} uniquely as T = O u E with O = the elements outside H and E = the elements in H \ {0}.

---------------------------------------------------------------------------------------------------------------
S1 (split criterion).  T = O u E is an MZS  <=>
   (i)   O is zsf, or O is empty;
   (ii)  sigma(E) = -sigma(O);
   (iii) for every non-empty proper sub-multiset X of E:  sigma(X) not in N(O) n H;
   (iv)  T is non-empty; and if E is empty then O is an MZS (this case replaces (i)).
Proof. Assume E non-empty (the case E empty is the definition). T is an MZS iff sigma(T) = 0, which is (ii), and
no pair (Y, X) with Y in O, X in E sub-multisets, (Y, X) not in {(0,0), (O,E)}, has sigma(Y) + sigma(X) = 0.
 X = 0 (empty): the condition is "no non-empty Y in O has sum 0", i.e. O zsf (i).
 X = E: sigma(Y) = -sigma(E) = sigma(O) with Y != O means the non-empty O \ Y has sum 0; excluded by (i). So given
   (i) and (ii) this case adds nothing.
 X non-empty proper: some Y in O (possibly empty) has sigma(Y) = -sigma(X)  <=>  -sigma(X) in A(O)  <=>
   sigma(X) in N(O); and sigma(X) is in H. This is (iii).                                                      []

S2 (key sufficiency).  For O zsf (or empty) with sigma(O) in H define the key K(O) = (N(O) n H, sigma(O)), read in
Z_n: V = {x/p : x in N(O) n H} (n bits, 0 in V), c = sigma(O)/p. By S1 the number
   f(O) = #{E over H \ {0}, E non-empty : O u E is an MZS}
depends on O only through K(O): f(O) = G_n(V, c), where for V in Z_n, c in Z_n
   G_n(V, c) = #{E non-empty multiset over Z_n \ {0} : sigma(E) = -c, sigma(X) not in V for all 0 != X proper in E}.
If sigma(O) is not in H then no E works (sigma(E) is in H), so f(O) = 0. G_n({0}, 0) = F(n) (O empty).
Hence, with B(m) = #{MZS over Z_m \ H} (those with E empty):

   F(m) = F(n) + B(m) + SUM over O != 0 zsf, all elements outside H, sigma(O) in H \ {0}, of G_n(K(O)).      (*)

(sigma(O) = 0 is impossible for a non-empty zsf O.)

S3 (G as a DFS count; the chain).  Let (V, c) = K(O) for an actual O (so V = N(O) n H). Then G_n(V, c) is the
number of leaves of the DFS of PROOFS.md Lemma 3 run in Z_n from the state (N, sigma, last) = (V, c, 0):
   node (N, s, last);  children b >= max(last, 1), b not in N:  (N u (N - b), s + b, b);
   the node is a leaf (counts 1) iff g := -s satisfies g >= last (g != 0 always, see below).
Proof. A node is a nondecreasing sequence S' over Z_n \ {0} such that O.S' is zsf: by Lemma 3(b,c) applied to the
sequence O.S' in Z_m, b in H is admissible iff b not in N(O.S'), and N(O.S'.b) n H = (N(O.S') n H) u ((N(O.S') n H)
- b) because b is in H; so the n-bit state is exactly N(O.S') n H and s = sigma(O.S'). s != 0 since O.S' is zsf and
non-empty... (O != 0 or S' != 0; for O = S' = 0 the root has s = 0, g = 0, and is not a leaf: the code never creates
this key, F(n) is obtained by recursion instead). By the remark after Lemma 2 (its proof does not use g >= max S),
O.S'.g is an MZS for every zsf O.S' with g = -sigma(O.S'). So E = S'.g is counted by G; conversely for E counted by
G take g = max E (as integers) and S' = E minus one copy of g: O.S' is a proper sub-multiset of an MZS, so zsf, and
it is the unique node with S'.g = E and g >= last = max S'. So leaves <-> E bijectively.                        []
Chain. Take a prime p' | n, H' = p'Z_n, and split E = O' u E' in the same way (O' outside H'). The same argument
with O replaced by O.O' (a zsf sequence of Z_m whose state restricted to H' is (N(O.O') n H', sigma(O.O'))) gives
   G_n(V, c) = #{nodes O' of the DFS restricted to the alphabet Z_n \ H' with g = -s not in H' and g >= last}
             + SUM over nodes O' (the root O' = 0 included) with s in H' of G_{n/p'}(K'(O')),
   K'(O') = (N n H', s) read in Z_{n/p'}.
(First term: E' empty, E = O'.g with g = max. Second: E' non-empty; s in H' and s != 0.) Repeat down a chain
m > m/p1 > m/(p1 p2) > ...; at the last level (n prime, or when one stops) use the plain DFS of S3. Since every key
at every level is the restriction of the state of one actual zsf sequence of Z_m, S1-S3 apply verbatim at each
level; keys with equal (V, c) have equal G and their weights are added (the memo).

S4 (unit invariance of G; key canonicalisation).  For u in U(Z_n): G_n(uV, uc) = G_n(V, c).
Proof. E -> uE is a bijection of non-empty multisets over Z_n \ {0}; sigma(uX) = u sigma(X), and sub-multisets
correspond. The definition of G_n in S2 is order-free.                                                         []
So keys may be replaced by a canonical representative of their U(Z_n)-orbit. The code uses: c -> gcd(c, n) (the
units u with uc = gcd(c, n) form a coset of the stabiliser of c, non-empty since U(Z_n) is transitive on the elements
of each gcd), V -> the numerically smallest uV over that coset. This is a function of the orbit of (V, c) and lies in
the orbit; any such choice is valid.

S5 (orbit weighting at level 0).  U = U(Z_m) maps H to H and Z_m \ H to itself, so u(O u E) = uO u uE is the split
of uT. Hence the set X_A = {O != 0 zsf over Z_m \ H with sigma(O) in H} and the set X_B = {MZS over Z_m \ H} are
U-invariant, and f is U-invariant on X_A: f(uO) = f(O) (E -> uE is a bijection between the completions; equivalently
K(uO) = u K(O) with u acting through u mod n, and S4).
Lemma 5 with an invariant weight: if a finite group acts on X, f is invariant, E_can in X and W(T) = {u : uT in
E_can} is non-empty for all T, then SUM_{T in X} f(T) = SUM_{T' in E_can} f(T') |U| / |W(T')| (same proof as Lemma 5:
insert f(T) = f(uT)).
Canonical sets: PROOFS.md Lemma 6, applied to the multisets O in X_A and T in X_B themselves. Lemma 6's Claim
(|W(T)| = |St_d| N(T), for the pivot d = min gcd(x, m) over the multiset) uses only the multiset structure of T on
dZ_m, not that T is an MZS, so it holds for O in X_A. The pivot d of a multiset over Z_m \ H is a divisor of m with
p not dividing d (it is the gcd of an element outside pZ_m); conversely for such d, C_d = d U(Z_{m/d}) is disjoint
from H. Therefore

   B(m) + SUM_{O in X_A} f(O)
     = SUM over d | m, p not | d, d < m, of phi(m/d) * [ SUM_{T in E_d n X_B} 1/N(T) + SUM_{O in E_d n X_A} G_n(K(O))/N(O) ].  (**)

Enumeration. For each such d run the DFS of Lemma 6 (roots d^k, k = 1..m/d - 1, then elements > d in nondecreasing
order, all prefix checks of Lemma 6) with the allowed alphabet {x : gcd(x, m) >= d, x not in H}.
 (a) Its nodes are exactly the zsf multisets S over Z_m \ H with pivot d and S in E_d. [E_d is prefix-closed along
     the DFS order: a nondecreasing prefix S' of S in E_d contains d^k, has C_d-multiplicities <= k, the same r if
     set, and top(S') in top(S) (an element with multiplicity k in S' has multiplicity k in S), so every ratio
     pair of S' is a ratio pair of S; and Lemma 6 shows the checks passed at a node are the definition of E_d for
     that node's multiset.] At a node U* = top(S), so N(S) = #{x in U* : r o x in supp S} (1 if r is unset) is
     available at the node. So every node S with sigma(S) in H is an element of E_d n X_A; it emits the key K(S)
     (canonicalised by S4) with weight phi(m/d)/N(S). Such a node has g = -sigma(S) in H, hence no type-B leaf.
 (b) Type B: at a node with g = -sigma(S) not in H, T = S.g is tested exactly as in zsc (`leaf`): g >= last,
     gcd(g, m) >= d, Lemma 6 checks, weight phi(m/d)/N(T); T = d^{m/d} in closed form (weight phi(m/d)).
     These are exactly E_d n X_B by Lemma 6 (the DFS enumerates E_d \ {d^{m/d}} among MZS over the allowed alphabet).
Weights are rationals 1/N; the code scales by D = lcm(1..40), so it needs N <= 40. N <= |supp S| <= 43 for m <= 201
(the size bound after Lemma 6), so N > 40 is not excluded a priori: sgmemo reads phi(m/d) D/N from a 41-entry table (an index
N > 40 is a bounds-check panic), sgg sets g_fail for N outside 1..40 (Lemma 15, B4). Either way the run aborts
without a value. The code asserts that the total is divisible by D. Level >= 1 weights are sums of these, multiplied through unchanged.

RESULT.  F(m) = F(m/p) + (**), with G evaluated by the chain of S3 and memoised on canonical keys (S4). For m prime
(p = m, H = {0}) no key is ever emitted and (**) is zsc's formula, so the counter falls back to zsc's method.

Slicing (memory bound). (**) is linear in the keys, so the keys may be partitioned by any function of the canonical
key (the code: a hash mod S); slice s re-runs level 0 keeping only its keys and runs levels >= 1 on them. The type-B
term and F(m/p) are added once.
```

## Lemma 11 (unit-group congruence; a checksum only)
Let m be prime and U = (Z/m)* (cyclic of order m-1) act on the set 𝓜 of MZS over Z_m \ {0} by x -> ux.
If uT = T for some u ≠ 1, the multiplicities of T are constant on the orbits of K = <u> on Z_m \ {0}. These
orbits are the cosets gK. Each coset sums to g·Σ_{k∈K} k = 0, because K is a subgroup of order > 1 of the cyclic
group F_m*. T contains a whole coset, which is a zero-sum sub-multiset, so by minimality T is exactly that coset
with multiplicity 1. The coset gK is an MZS iff K itself is (multiply by g^{-1}). Its stabiliser is exactly K,
since u·gK = gK iff u ∈ K. So the atoms with non-trivial stabiliser are the cosets of the subgroups K > 1 that are
minimal zero-sum sets. Each such K gives one orbit of size (m-1)/|K|. All other orbits are free, of size m-1, so
   F(m) ≡ Σ_{K ≤ U, |K| > 1, K minimal zero-sum} (m-1)/|K|   (mod m-1).   ∎
Use: a cheap necessary check (tag UC in values.csv). It cannot detect a lost free orbit, and an orbit-reduced DFS
loses whole orbits, so it is weak against enumeration bugs and catches only bookkeeping and transcription errors.
Checked on every prime m ≤ 193 computed here.

---

# Part II: the GPU subgroup memo (`gpu/sgg.cu`)

`sgg` computes the formula of Lemma 10 on the GPU. Lemmas 12–14 are reductions that change the work but not the
total; Lemma 15 lists the bookkeeping, Lemma 16 the slot claim on GPUs without 128-bit atomics, and Lemma 17 the
handling of a full key table. Notation is that of Lemma 10 (S1–S5). Each of these lemmas was read against the code
by an independent review, which found no counting error.

## Lemma 12 (dead-end filter at level 0 of the memo)
Setting: the level-0 DFS of Lemma 10 S5 (the ratio-rule DFS of Lemma 6 over the alphabet {x : gcd(x,m) >= d, x ∉ H},
same `child()` code as `zsg`). A node S·b contributes its type-B leaf (`leafN2`), an emission iff σ(S·b) ∈ H = pZ_m,
and its subtree. Let b ∈ C(S) (Lemma 9 notation, g = m − σ(S)) with
  (i)   (g − b mod m) < b,
  (ii)  (b + x mod m) ∈ N(S) for every x ∈ C(S) with x >= b,
  (iii) σ(S) + b mod m ∉ pZ_m.
Then S·b has no type-B leaf, emits nothing and has no children, so dropping b from C(S) changes no total.

*Proof.* (i) and (ii) are the hypotheses of Lemma 9. Its proof uses only N(S·b) = N ∪ (N − b), the leaf test g' >= last
and the fact that `forb` only grows along a path. `child()` is unchanged, and the smaller alphabet does not affect the
argument: C(S·b) is still a subset of {x ∈ C(S) : x >= b, b + x ∉ N}, which (ii) makes empty, and (i) kills the leaf.
(iii) says that S·b fails the emission test. ∎
Partial application (the DE0_K = 3 largest candidates) is sound by Lemma 9 remark 2. The filter runs in the same
candidate routine on the host frontier and on the GPU.

## Lemma 13 (leaf counted in the parent, and dead children, at levels >= 1)
Setting: level i >= 1 of Lemma 10 (S3, Chain). A DFS over Z_n from a root (V, c, last = 0) with weight w, alphabet
A = Z_n ∖ H' with H' = p'Z_n (at the last level nothing is emitted; take H' = {0}). A node S has state (N, s, last);
0 ∈ N and −s ∈ N. Its children are S·x for x ∈ C(S) = {x ∈ A : x >= last, x ∉ N}, with N(S·x) = N ∪ (N − x),
s(S·x) = s + x (Lemma 3c). Its contribution is own(S) = w·[s ∉ H' and (n − s) >= last] (the first term of the Chain
formula), plus an emission (K'(S), w) iff s ∈ H'. The level's output is the sum over all nodes, the root included.

**(a) Leaf in the parent.** For x ∈ C(S) and g = n − s ∈ [1, n−1],
  own(S·x) = w·[(s + x) ∉ H' and x ∈ LM(g)],  LM(g) = {1 <= x <= ⌊g/2⌋} ∪ {g < x <= ⌊(g+n)/2⌋}.
*Proof.* own(S·x) needs g' := n − (s + x mod n) >= x. x = g is impossible (g = −s ∈ N, x ∉ N). If x < g then
g' = g − x, and g' >= x iff x <= g/2. If x > g then g' = g − x + n, and g' >= x iff x <= (g+n)/2. ∎
So Σ_{x∈C(S)} own(S·x) = w·|C(S) ∩ LM(g) ∩ {x : x ≢ −s mod p'}|. The code adds this popcount when it visits S and
does not add own(S·x) again at S·x. The root's own term is added at the root. Every own() is added exactly once.

**(b) Dead child.** Let x ∈ C(S) with (i) s + x ∉ H' and (ii) (x + y mod n) ∈ N for every y ∈ C(S) with y >= x. Then
the subtree of S·x is S·x alone and contributes only own(S·x).
*Proof.* C(S·x) = {y ∈ A : y >= x, y ∉ N ∪ (N − x)} = {y ∈ C(S) : y >= x, x + y ∉ N}, which (ii) makes empty. (i) says
S·x emits nothing. ∎
Given (a), own(S·x) is already counted at S, so removing such an x from C(S) loses nothing; only the node counter
changes. Testing only the K largest candidates (DE1_K = 3) removes a subset of the dead children (Lemma 9 remark 2).
Unlike Lemma 9, (b) needs no "no own leaf" condition, because (a) has moved the leaf to the parent.

## Lemma 14 (inline evaluation of dense keys)
Let (V, c) be a key over Z_n emitted at any level, with weight w and k = |Z_n ∖ V|. Then
 (a) G_n(V, c) is the leaf count of the plain DFS of Lemma 10 S3 over Z_n ∖ {0} from (V, c, last = 0);
 (b) every node of that DFS has depth <= k, so a stack of k + 1 frames suffices;
 (c) adding w·G_n(V, c) to the level total, instead of emitting (key, w), leaves the final total unchanged.
*Proof.* (a) is Lemma 10 S3; the chain only regroups the leaves of this DFS.
(b) Along a path S_0, S_1 = S_0·x_1, …, let σ_j = σ(O·S_j) and N_j the state. −σ_j ∈ N_j because σ_j ∈ A(O·S_j).
Suppose −σ_j ∈ N_{j−1}. Then σ_{j−1} + x_j = σ(Y) for some Y ⊆ O·S_{j−1}, so x_j = −σ(O·S_{j−1} ∖ Y). The complement
is non-empty because x_j ≠ 0, so −x_j ∈ A(O·S_{j−1}), i.e. x_j ∈ N_{j−1}, and x_j was not a candidate. Contradiction.
So |N_j| >= |N_0| + j = n − k + j. A node with a candidate has N_j ≠ Z_n, so it has depth <= k − 1, and every node
has depth <= k.
(c) The level total is linear in the emissions (Lemma 10 (*) and Chain), and (a) computes G exactly. Inline terms do
not depend on the slice. They are added with the level's leaf sum, which is added in slice 0 (sub-slice 0) only
(Lemma 15, B3), and they are computed the same way in every slice pass. ∎
Code: `small_G`, KINL = 2 (keys with k <= 2), stack of KINL + 1 frames. A push past it sets g_fail; by (b) this cannot
happen.

## Lemma 15 (GPU memo bookkeeping B1–B9)
These are implementation facts with one-line justifications. None adds mathematics to Lemma 10.
* B1 (hash table, sm >= 90). Open addressing. A 128-bit key is claimed by a 128-bit atomicCAS from the all-zero word;
  used keys have bit 127 set and need <= 107 bits, so no used key is zero. Probes read the key with one single-copy
  atomic 128-bit load. Hence a key occupies exactly one slot and every emission adds its weight to that slot.
  (For sm < 90 see Lemma 16.)
* B2 (weights). Two u64 words per slot. atomicAdd on the low word returns the old value, which detects a wrap; the
  carry is added to the high word. So the stored pair is the exact u128 sum. The final sum is < 2^127 (D-divisibility
  check and the size of F).
* B3 (slicing). Level-1 keys are sliced by a hash of the canonical key, and the output of each level >= 1 is
  sub-sliced by hash. The totals are linear in the keys, so any partition gives the same total. The leaves of the
  level that produces the sub-sliced keys are added in sub-slice 0 only; the type-B part and the closed form in
  slice 0 only.
* B4 (aborts). A table past its load limit sets g_full; that pass is discarded and redone with twice the slices
  (Lemma 17). A probe that finds no slot, a frame that cannot be stored, a weight index outside 1..40 or a malformed
  root key sets g_fail, and the program exits without printing a value.
* B5 (warp DFS). As in `zsg`, every frame is stored exactly once (shared stack, spill stack or out queue), and a
  frame's remaining candidates are handed on unchanged. So every node of every DFS is visited exactly once.
* B6. Level-1 roots are read from the table: each used slot is one root with its key and weight.
* B7 (raw-key cache). Emissions with equal raw (V, c) are combined per warp before canonicalisation. canon() is a
  function of the raw key (Lemma 10 S4 fixes the representative), so canon(raw) receives the same total weight either
  way. Evicted entries are queued per warp and canonicalised in batches; cache and queue are flushed at the end of
  every kernel launch, so every emission reaches the table exactly once.
* B8 (arithmetic). x·u mod n by the reciprocal ⌈2^32/n⌉, checked at start-up for every x·u < 2^16 and every n used.
  uV is computed from the complement when V is dense (u permutes Z_n, so u(Z_n ∖ V) = Z_n ∖ uV). Bit extraction at
  multiples of p is a bit compress for p = 2 and a loop over the selected bits otherwise. All compute the same
  function as `sgmemo`'s canonicalisation.
* B9 (gather throttle). A step takes lim = max(1, min(32, RTH − used)) (frame, candidate) pairs, where used is the
  shared plus spill stack depth and RTH = SPILL − DMAX, DMAX = 256 > m. This changes only which pairs a step takes;
  B5 still holds. A step started below RTH ends at <= RTH. A step started at or above RTH takes one candidate of the
  top frame, so each frame above RTH is a proper descendant of the one below it, and there are fewer than m < DMAX of
  them. Hence used < SPILL always and the overflow paths are never reached; g_fail stays as an assertion.

## Lemma 16 (slot claim on GPUs without 128-bit compare-and-swap)
Compute capability below 9.0 (the Jetson AGX Orin is sm_87) has no 128-bit atomicCAS. `gpu/sgg.cu` selects this
protocol with `#if __CUDA_ARCH__ < 900`; for sm_120 it compiles B1 unchanged. A slot holds key words (lo, hi) and two
weight words. Empty slot: hi = 0. Used slot: hi has bit 63 set. SLOT_LOCK = 1 is neither 0 nor a used hi value.
* Writer: CAS(hi, 0 → 1). The winner stores lo = k0, executes `__threadfence()`, then `atomicExch(hi, k1)`, counts
  the slot and adds its weight.
* Reader (and CAS loser): read hi (volatile); while hi = 1, re-read; then `__threadfence()`, read lo, and compare
  (lo, hi) with (k0, k1).

**Claim.** Each key is stored in exactly one slot, and every weight is added to the slot of its key.
*Proof.* (i) Only the CAS winner writes lo and hi of a slot, and hi moves 0 → 1 → k1 once, so a slot holds at most
one key. (ii) A thread that reads hi = k1 ≠ 1 reads it after the winner's atomicExch. The winner's store of lo
precedes its fence, and the reader's load of lo follows its own fence, so by fence–fence synchronisation in the PTX
memory model (membar.gl before the publishing atomic, membar.gl after observing it) the reader's load returns k0.
(iii) So every comparison uses the slot's final key, and the linear probe behaves exactly as with a 128-bit CAS:
equal keys reach the same slot (the first slot along the deterministic probe sequence of h that is claimed for that
key), and different keys never share a slot. Weight additions are B2. ∎
*Liveness.* The lock holder runs three straight-line instructions. Independent thread scheduling (sm >= 70) lets it
progress while other lanes of its warp spin. A hang would be a timeout without a value, never a wrong value.
*Check.* The acceptance range m = 4..140 equals values.csv on the Jetson AGX Orin build.

## Lemma 17 (a full key table: discarded slices cannot change a counted value)
`sgg` sets g_full when a table passes its load limit (B4). Two changes in the production code act on g_full:
 P1. `tab_add` returns at once when g_full is set (it neither claims a slot nor adds a weight);
 P2. the warp DFS stops when g_full is set, and the host stops launching rounds for that pass.
A *pass* is one level-0 DFS for one slice, or one level-i DFS for one sub-slice.

**Claim.** The printed F is computed only from passes in which g_full was never set. In those passes P1 and P2 never
act, so F equals the value of the program without P1 and P2, which Lemmas 10 and 12–16 prove exact.
*Proof.* The host clears g_full at the start of every pass and reads it after the pass's kernels have finished.
 - Level 0 (`count`): if g_full is set after the level-0 pass of any slice, the running total over all slices is
   dropped and the whole slice loop restarts with twice the slices. The check precedes the level-1 processing of that
   slice.
 - Level i >= 1 (`process_level`): if g_full is set after a sub-slice pass, the running sum over all sub-slices is
   dropped and that level restarts with twice the sub-slices. A deeper level starts (and clears g_full) only after
   the shallower pass has been checked. It returns only from an iteration in which all its own passes were clean,
   and it reads the shallower table read-only, so a discarded deeper pass leaves nothing behind.
P1 and P2 do something only after g_full is set in the current pass, and such a pass, with every sum that includes it,
is discarded. A reader that sees a stale g_full = 0 just runs the unpatched code. No value is printed until the
outermost loop has completed with every pass clean; a restart limit (4096 slices, 1024 sub-slices) ends in FATAL
without a value. ∎
Without P1 a table kept accepting keys past the limit until it was 100 % full, after which each insert probed the
whole table: a hang, not a wrong value. P1 and P2 make the discarded pass end early. Check: the acceptance range
m = 4..140 (105 composites) equals values.csv with the patched code, and so do the calibration runs at 143, 155, 160,
161, 166, 170, 175, 176, 177 and 178 (170, 176 and 178 restarted automatically from one slice to two).

## Lemma 18 (`zsg` on sm_87 needs no code change)
`gpu/zsg.cu` uses only 32/64-bit atomicAdd, 32-bit atomicCAS/atomicOr, warp shuffles, ballot, `__syncwarp`, popcount
and bit-scan intrinsics, dynamic shared memory and the occupancy API. All exist for sm_70 and later; there are no
sm_90 features (clusters, distributed shared memory, TMA, wgmma, 128-bit atomics). The unchanged source compiles for
sm_87 and for sm_120, so Lemmas 6, 6', 9 and 19 apply to both binaries. The host side uses `unsigned __int128`, which
gcc supports on aarch64 and x86-64.

---

# Part III: prime m

For prime m = p there is no subgroup to memoise. `zsg` (orbit DFS, Lemmas 6 and 9) produced F(191) and F(193);
the double merge (Lemma 19) is an optional speed-up of `zsg`; `rfg` (Lemmas 20–24) produced F(197) and F(199) with
a different canonical rule.

## Lemma 19 (double merge; `gpu/zsg.cu -DDMERGE`)
Active only when m = p is prime, p >= 11, pivot d = 1 and rule ratio. Notation of Lemmas 2, 3, 5, 6, 9. For d = 1,
ρ(y, x) = y·x^{-1} mod p and x∘j = jx mod p.

**O1 (the r = 2 branch).** (a) Every ratio y/x with y ≠ x lies in [2, p−1], so R(T) >= 2, and R(T) = 2 iff some
x ∈ top(T) has 2x ∈ supp T (2x ≠ x, p odd). (b) The DFS branch r = 2 (root child b = 2, or the root leaf closing
with g = 2) holds the T ∈ E_1 whose least element other than 1 is 2. For such T, R(T) <= ρ(2, 1) = 2, so the ratio
condition holds automatically: the branch is B2 := {T ∈ 𝓜 : 1 ∈ top(T), 2 ∈ supp T}. Q_2[x] is empty, so forb = 0
there, and N(T) = #{x ∈ top(T) : 2x mod p ∈ supp T} (Lemma 6, check 5). (c) For prime p,
F = (p−1)·[1 + Σ_n h[n]/n] with h[n] = #{T ∈ E_1 ∖ {1^p} : N(T) = n}. Split h = h_rest + h_2 with h_2 counting B2.
DMERGE removes B2 from the DFS and adds h_2[n] into the same h[n]; the host's exact u128 rational sum and its
integrality assertion are unchanged. (d) Removal: a node with r = 2 is the root 1^{p−2} closing with g = 2, or a
descendant of the root child b = 2. `leafN2` returns 0 for a root with g = 2, and the candidate routine clears bit 2
at the roots 1^k after the dead-end filter (any subset of candidates may be filtered, Lemma 9 remark 2; removing
b = 2 changes no test for b' > 2, which reads only candidates >= b'). Every other leaf has r >= 3 and keeps its
weight.

**O2 (prefix interval).** Write T ∈ B2 as T = P·τ with P = 1^k 2^l 3^a 4^b (k >= 1, l >= 1; l, a, b <= k because
1 ∈ top) and τ the part with labels >= 5; U := k + 2l + 3a + 4b. The integer subset sums of P are exactly [0, U]:
1^k 2^l gives every n ∈ [0, k + 2l] (take j = min(l, ⌊n/2⌋) twos and n − 2j ones), and adding v <= S + 1 to a
multiset with sums [0, S] gives [0, S + v]; here S >= 3. Consequences: U > p is impossible (p would be a proper
zero-sum sub-sum); U = p forces τ = ∅ and every such P is an MZS (Lemma 7); for U < p, A(P) = [0, U], N(P) =
{0} ∪ [p−U, p−1], σ(P) = U, τ ≠ ∅, and by Lemma 4 the tail search depends on P only through U.

**O2' (tail search, 3 <= U <= p−5).** Root state N = {0} ∪ [p−U, p−1], σ = U, last = 4, candidates > 4. Children
use the Lemma 3 step plus multiplicity bookkeeping (M = max tail multiplicity, the labels at M, the support); a leaf
needs g = −σ with g >= last and g >= 5. The leaves are exactly the non-empty tails τ (labels >= 5, multiplicities
<= U − 2) such that P·τ is an MZS for every P of mass U, each once. *Proof:* Lemma 2 with S = P·τ', τ = τ'·g; g >= 5
makes g a tail label, so (k, l, a, b) is the same for T and P; Lemma 3(d) from the root state. The cap U − 2 is
necessary because k <= U − 2 for every prefix (l >= 1), and multiplicities only grow. The dead-end filter is Lemma 9
verbatim (forb = 0 and every label allowed on tail nodes). Roots U ∈ [p−4, p−1] have no candidates and g < 5. ∎

**O3 (N is exhaustive).** With M the maximum tail multiplicity (M <= k), top(T) = {1} ∪ {x ∈ {2,3,4} : mult = k} ∪
{x ∈ τ : mult = k}. For x ∈ top(T), 2x ∈ supp T holds: always for x = 1; for x = 2 (l = k) iff b > 0; for x = 3 (a = k)
iff 6 ∈ τ; for x = 4 (b = k) iff 8 ∈ τ (p >= 11, so 2, 4, 6, 8 are distinct labels); for x ∈ τ with mult k, y = 2x is
never 0, 2 or 4 (x would be 1 or 2), is 1 for x = (p+1)/2 (always present), is 3 for x = (p+3)/2 (present iff a > 0),
and otherwise present iff y ∈ τ. So
  N(T) = 1 + hp + [k = M]·(t + e3·[a > 0]),  hp = [l = k][b > 0] + [a = k]·e6 + [b = k]·e8,
with t = #{x ∈ τ : mult M, 2x mod p ∈ τ or 2x mod p = 1}, e3 = [(p+3)/2 ∈ τ with mult M], e6 = [6 ∈ τ], e8 = [8 ∈ τ]. ∎

**O4 (accumulation).** For each U the host enumerates every (k, l, a, b) of mass U with the caps of O2, and tabulates,
per (k, e6, e8, e3), the prefix counts by hp and by hp + e3·[a > 0]. dmA[U][M][e6,e8][n−1] = Σ_{k > M} (prefixes with
N = n) covers k > M (tail labels not in top; descending running sum); dmB[U][M][e][j] covers k = M with N = 1 + j + t.
The U = p term (τ = ∅, M = 0) is added once on the host. A tail leaf with key (U, M, e, t) adds dmA and dmB into h[n].
By O2, O2', O3 each T ∈ B2 is counted once in h[N(T)] through its unique (U, P, τ). Entries are prefix counts below
2^32 (host check) and the histogram is integer.

**O5 (denominators).** Nothing is scaled by lcm(1..40): DMERGE adds exact integer counts to h[N], and the host forms
(p−1)·Σ h[n]/n with the exact rational sum and its integrality check. The only bound used is N < NMAX = 64 for the
histogram index, checked at every merged leaf (device: g_fail, exit 3; host: exit 3). By the bound after Lemma 6,
N <= 43 for p <= 201, so the check never fires. (The non-merged `zsg` leaves index the histogram without a device
check of N < 64; they rely on the same bound.)

**O6 (canon unchanged).** h_2 is added per N exactly, so canon = Σ h[n] = |E_1 ∖ {1^p}| and every h[n] equal the
non-merged program. Checks: canon(merged) = canon(non-merged) at every m timed; the h_2 histogram alone equals the
r = 2 leaves of a CPU reference at 71, 83, 101, 113 (and 11, 13, 29 on the host).

## Lemma 20 (peak-ratio rule with first-gap split; `rfg`, R1–R6)
This canonical rule is different from Lemma 6: ratios are taken only between labels of peak multiplicity. Its weights
are never mixed with the histograms of Lemmas 6, 6' or 19.

Setting: p an odd prime, H = Z_p^* acting on 𝓜 by multiplication (every non-zero label is a unit). For T ∈ 𝓜 let
U(T) be the set of labels of maximal multiplicity (the *peak*). For x ∈ U let f_T(x) = min_{y ∈ U, y ≠ x} (y/x mod p),
as the least positive residue (f = ∞ if |U| = 1), and W(T) = argmin_{x ∈ U} f_T(x). The canonical set is
E = {T : 1 ∈ W(T)}.

**R1 (weight).** F = Σ_{T ∈ E} (p−1)/|W(T)|.
*Proof.* W(T) ≠ ∅. U(uT) = u·U(T) and f_{uT}(ux) = f_T(x) (ratios are invariant), so W(uT) = u·W(T) and |W| is
constant on an orbit O. The map (T, x) ↦ (x^{-1}T, x) is a bijection from {(T, x) : T ∈ O, x ∈ W(T)} to
(E ∩ O) × H, with inverse (T', u) ↦ (uT', u), because 1 ∈ W(x^{-1}T) iff x ∈ W(T). Hence |O|·|W| = (p−1)·|E ∩ O|, and
summing |O| = Σ_{T ∈ E∩O} (p−1)/|W(T)| over orbits gives the claim. H acts freely on labels, so atoms with a
non-trivial stabiliser need no special case. ∎

**R2 (test inside E).** Let 1 ∈ U. If U = {1}, T ∈ E and |W| = 1. Otherwise a := f(1) = min(U ∖ {1}), and
1 ∈ W iff safe(U, a) := (no x ≠ y in U with y/x < a). Then |W(T)| = e(U, a) := #{x ∈ U : ax ∈ U}.
*Proof.* y/1 = y, so f(1) = min(U ∖ {1}). 1 ∈ W iff f(x) >= a for all x ∈ U, which is safe(U, a). Then f(x) = a iff
ax ∈ U (ax ≠ x since a ≠ 1), so W = {x ∈ U : ax ∈ U}. ∎

**R3 (first-gap split).** Sort the labels of T as integers in nondecreasing order. Let P be the longest initial run in
which each element is at most 1 + (sum of the earlier ones), and u its integer sum. By induction (as in Lemma 19 O2)
the integer subset sums of P are exactly [0, u]; the next label, if any, is >= u + 2, and P contains every copy of each
of its labels. 1 ∈ T is needed for 1 ∈ U; then P starts with the k = mult(1) ones. 1 ∈ U iff every multiplicity is
<= k, and then U = S ⊔ T_k with S the prefix labels of multiplicity k (1 ∈ S) and T_k the tail labels of
multiplicity k, the closing label counted like any tail label. Cases: u > p is impossible (p would be a proper
zero-sum sub-sum); u = p forces an empty tail and every such prefix is an atom (Lemma 7); u < p needs a non-empty
tail with labels >= u + 2, and by Lemma 4 the tail search depends on the prefix only through u (A(P) = [0, u],
σ(P) = u).

**R4 (join).** For S ⊆ [1, u], T ⊆ [u+2, p−1] and a = min((S ∪ T) ∖ {1}):
  safe(S ∪ T, a) iff safe(S, a) and safe(T, a) and T ∩ bad(S, a) = ∅,  bad(S, a) = ∪_{d=2}^{a−1} (dS ∪ d^{-1}S);
  e(S ∪ T, a) = e(S, a) + e(T, a) + |T ∩ aS| + |T ∩ a^{-1}S|.
*Proof.* Pairs inside S or inside T give safe(S, a) and safe(T, a). For a cross pair x ∈ S, y ∈ T the ratio is not 1;
y/x = d iff y ∈ dS, and x/y = d iff y ∈ d^{-1}S, so a cross ratio below a means y ∈ bad(S, a). For e, split x ∈ S ∪ T by
whether x and ax lie in S or T: x ∈ S with ax ∈ T counts |T ∩ aS| and x ∈ T with ax ∈ S counts |T ∩ a^{-1}S|, since
x ↦ ax is injective. A label y in both aS and a^{-1}S is counted twice, for two different x, which is correct. Masks can
be restricted to [u+2, p−1] because T lies there. If S = {1} (a "a = 0" job), a = min T and bad({1}, a) =
{d, d^{-1} : 2 <= d < a} does not depend on the prefix, and e({1} ∪ T, a) = 1 + e(T, a) + [a^{-1} ∈ T] (x = 1
contributes a ∈ T; x ∈ T contributes ax ∈ T or ax = 1). So all such prefixes of mass u and peak k join a tail with the
same weight, and they are joined by their count pc0(u, k). ∎

**R5 (shared tail search is exact).** Tail jobs are (k, a) per mass u, with a = min(S ∖ {1}) <= u, or a = 0 for S = {1}.
In the sorted DFS all copies of a label are consecutive and multiplicities only grow, so: (i) a label at multiplicity
> k kills job k for every completion; (ii) a label that reaches multiplicity k is in the final T_k of every completion
in which the job is alive; for a = 0 the labels of T_k arrive in increasing order, so a = min T_k is fixed at the first
arrival; (iii) a violation of safe(T, a), a label in ∩_S bad(S, a) over the job's prefixes (a >= 2; every such job holds
at least one prefix, since it is created only from a safe prefix), or 1/x < a for a = 0 (the pair (1, x)) persists in
every completion, because each is a condition on pairs of a set that only grows. So pruned subtrees hold no accepted
(prefix, tail) pair. A child is skipped only if all jobs are dead, or if it cannot close and has no candidate under the
largest live cap (smaller caps only shrink the candidate set). Leaves record T ∩ R (R = union over the job's prefixes of
bad, aS, a^{-1}S, final before the search starts) and e(T, a); the host join applies R4 exactly. The closing label
g = −σ is never 0, satisfies g >= last, and enters T_k through the same test as any other label (Lemma 2 needs only
g >= last).

**R6 (empty mass range).** If u < p and p − u < u + 2, no tail exists: every tail label x >= u + 2 has p − x ∈ [1, u−1],
a subset sum of P, so the prefix part with that sum plus x is a zero-sum sub-multiset; it is proper, because
otherwise u = p − x and x = p − u < u + 2. These roots are skipped.

*Checks.* A brute force over all atoms at p = 5..37 (direct computation of U, f, W) agrees with `rfg` per
(k, |U|, |W|). Per (k, t) bin, (p−1)·Σ_w B[k,t,w]/w equals the first-gap top-rule count at every prime 11..53, with
every bin integral. F equals values.csv at every prime 5..139 (host and GPU builds), and the production binary
reproduces F at 113, 131 and 139.

## Lemma 21 (`rfg` prefix DP and job roots; R7, R7', R8, R9)
**R7 (prefix DP).** Fix the peak K. A complete prefix is 1^K followed by labels j_1 < j_2 < … with multiplicities
z_i ∈ [1, K], j_i <= u_{i−1} + 1 and u_i = u_{i−1} + z_i j_i <= p; S = {1} ∪ {j_i : z_i = K}. The state
s = (u, jmin, a, e(S, a), |S|, bad|_{>=jmin}, aS|_{>=jmin}, a^{-1}S|_{>=jmin}), kept only for safe(S, a), determines the
emitted job summary and the successor states.
*Proof.* Emission at mass u reads masks on [u+2, p), and jmin = j + 1 <= u + 1, so [u+2, p) ⊆ [jmin, p). A transition
adds j >= jmin. If z < K, S is unchanged and the masks are cut to [j+1, p). If z = K and a = 0, then a := j,
safe({1, j}, j) iff 1/j >= j (j/1 = j), and the masks and e are recomputed from S = {1, j}. If z = K and a > 0, safe
and e follow from R4 with T = {j}, read at bit j >= jmin, and the images of j are added. An unsafe S stays unsafe as it
grows (safe is a pairwise condition), so dropping it loses no emitted prefix. So equal states have equal futures and
are merged with summed counts; the per-job summary multiset equals that of explicit prefix enumeration. ∎
*Check:* an order-independent checksum of all jobs equals the explicit enumeration at every prime 5..53.
**R7' (trimming).** If u = p, only (a, e, |S|) is read: masks cleared, no transitions. If u < p and p − u < u + 2, no
later mass emits a job (R6), and transitions read only bits j <= p − u (u' + j <= p), so masks are cut to
[jmin, p − u]. *Check:* job checksum unchanged at 101 and 113.
**R8 (one root per job).** The shared search of R5 visits a frame iff some job is alive in it. Running each job (u, k, a)
as its own root with only its own kills visits, for that job, exactly the frames where it is alive, and each accepted
(prefix, tail) pair belongs to one job. So the leaves per job are the same; only the frame count changes. Per job, T is
the set of tail labels at multiplicity k; e(T, a) is kept incrementally (x entering T adds [ax ∈ T] + [x/a ∈ T]); the
pairwise test is "T meets qq[a][x] = {dx, x/d : 2 <= d < a}". For a = 0 the leaf weight is w = 1 + e(T, a) + [a^{-1} ∈ T]
(R4). Leaves with a >= 2 insert (job, e(T, a), |T|, T ∩ R) into a hash table that the host joins by R4 with exact u128
products; a = 0 leaves add pc0 into a histogram.
**R9 (one merged a = 0 root per mass u).** The a = 0 jobs (u, k, 0) differ only in k: same root and label order; their
kills differ only in "mult <= k" and in the test on T_k. Let M be the maximum tail multiplicity so far and T the labels
at multiplicity M. For job k: if k > M, T_k = ∅, the job is alive, and at a leaf w = 1, |T_k| = 0; if k = M, T_k = T
(labels reach M in increasing order, and a label reaching M+1 makes M' = M+1 and T' = {that label}); if k < M the job
is dead. The merged node keeps (M, T, e(T, a), dead_M), where dead_M means job (u, M, 0) is absent or failed; the test
and e are updated as in R8 for job M and reset when M grows. A child is kept iff some job is alive: !dead_M or
Σ_{k > M} pc0(u, k) > 0. This is the union of the per-job frame sets of R8, so each job's leaves are visited once, at
the same tail leaf. Leaf: add Σ_{k > M'} pc0(u, k) at w = 1 and, if !dead_{M'}, pc0(u, M') at w = 1 + e + [a^{-1} ∈ T];
these are the per-job contributions summed over k. A label b may repeat iff some job k >= mult(b) + 1 exists, which
is a superset of each job's candidates; `child_rfg` rejects the dead ones. When ml > M (ml = new multiplicity), then
ml = M + 1, and the step is allowed only if Σ_{k >= ml} pc0(u, k) > 0, which is the "zsuf(u, ml) ≠ 0" test of Lemma 23.
The original a = 0 jobs are not run as roots, so nothing is counted twice.
*Check:* per (k, |U|, w) histograms equal to the unmerged build at every prime 11..43.
**Barrett reduction.** x mod p for 0 <= x < 2^16 and p <= 255 is computed as x − ⌊x·⌈2^32/p⌉ / 2^32⌋·p. With
⌈2^32/p⌉ = (2^32 + e)/p, 0 <= e < p, the quotient estimate is x/p + x·e/(p·2^32) and the error term is < 2^16/2^32 < 1/p,
which cannot carry x/p past the next integer (its fractional part is at most (p−1)/p). The host also checks all 2^16
inputs against `%` at start-up and aborts on a mismatch.

## Lemma 22 (`rfg` candidate filters and host-side reorganisation; P1, Q0, Q1, P1', P2, I4)
Notation: s a node, cc = rfg_cands(s, lo_s) its candidate set, `child_rfg(s, b)` the child test, ml(b) = mlast + 1 if
b = last, else 1.
**P1 (dead-end prefilter).** `child_rfg(s, b)` returns false at its last test iff m − σ' < lo'(b) and
rfg_cands(t, lo'(b)) = ∅, where σ' = σ + b mod m and lo'(b) = b + full(b), full(b) depending only on the job and ml(b)
(full = [Σ_{k >= ml+1} pc0(u, k) = 0] for a merged a = 0 root, [ml = K] otherwise; the same expressions as in the child
test). t.n = n ∪ rot_down(n, b), so x ∉ t.n iff x ∉ n and x + b mod m ∉ n. Every candidate of t is >= lo'(b) >= b >= lo_s
and is outside n, so it is in cc. For the largest candidates x_0 > x_1 > … of cc and b = x_j, the x >= b in cc are exactly
x_0..x_j, so rfg_cands(t, lo'(b)) = {x_i : i <= j, x_i >= lo'(b), x_i + b mod m ∉ n}. The filter drops b = x_j
(j < DE_RK) iff m − σ' < lo'(b) and this set is empty, i.e. iff `child_rfg(s, b)` would fail at that test or earlier.
So the visited nodes, the leaves and all counts are unchanged (node counts equal the unfiltered build at 113 and 131).
**Q0 (forbidden-label mask).** The pairwise test fails for x iff (a > 0 and x ∈ cbad), or (a = 0, T ≠ ∅ and 1/x < min T),
or T meets qq[a][x]. qq is symmetric (t ∈ qq[a][x] iff x ∈ qq[a][t]), so T meets qq[a][x] iff x ∈ ∪_{t ∈ T} qq[a][t].
The node keeps forb = cbad ∪ ∪_{t∈T} qq[a][t] for a job with a >= 2, and forb = ilt[a] ∪ ∪_{t∈T} qq[a][t] (ilt[a] =
{x : 1/x < a}) for a live merged root with T ≠ ∅ (set when T is reset to {x}, extended on each later entry; min T is
fixed because entries arrive in increasing order). In both cases x ∈ forb iff the test fails for x.
**Q1 (prefilter by forb).** Let pk = K for a job with a >= 2, pk = M for a live merged root with M >= 1 and
Σ_{k >= M+1} pc0(u, k) = 0, and no filter otherwise. A candidate b with ml(b) = pk and b ∈ forb is a rejected child (the
test runs and fails; for the merged root the failure sets dead and the step returns false since no job above M
remains). If pk = 1, every b ≠ last has ml = 1, and b = last either has ml = 1 = pk (the root, mlast = 0) or is not a
candidate at all (multiplicity full). So cc ∖ forb removes only rejected children. If pk > 1, only b = last can have
ml = pk, and it is removed iff mlast + 1 = pk and last ∈ forb.
**P1' (P1 after Q1).** P1 runs on the Q1-filtered set. For b = x_j, a removed x_i (i < j, x_i > b >= last, so ml = 1 at s
and at t = s·b, and pk = 1 at s) is a rejected child of t as well: for a K job forb_t ⊇ forb_s; for a merged root b
enters with ml = 1 = M, and either the test fails (t is not a node) or forb_t ⊇ forb_s and pk_t = 1. For i = j, b as a
child of t has ml = 2 > pk = 1 and is full. So every b that P1' removes is a rejected child or a node with no leaf and no
accepted child. Leaves, F and every per-(k, t) bin are unchanged; only the node count can drop.
**P2 (parallel prefix DP).** The DP for each K is independent (local state, read-only tables). Its emit calls are
recorded per K and replayed serially in K order, in the per-K order of the serial code, so jobs, job indices, prefixes
and the u = p histogram are identical (job checksums equal the serial run at 113 and 131).
**I4 (fewer DP records).** emit(u, …) with u < p and p − u < u + 2 returns at once with no side effect (R6). The DP no
longer records those calls; the replay order of the others is unchanged, so jobs, prefixes and checksums are equal.
*Checks.* Host per-(k, t) bins equal the top rule at every prime 11..53, at the native word count W and at W = 4, all
bins integral. GPU F equals values.csv at every prime 53..139, at W = 3 and W = 4.

## Lemma 23 (`rfg` table and range rules; Z1, T1)
**Z1 (zk per merged job).** zsuf(u, k) = Σ_{k <= k' <= p} pc0(u, k') is built with an overflow-checked add (a wrap aborts),
so with pc0 >= 0 it is 0 iff pc0(u, k') = 0 for all k' ∈ [k, p]. Let zk(u) = max{k : pc0(u, k) ≠ 0}, stored in the
merged root job of mass u. Then zsuf(u, k) = 0 iff k > zk(u) for 1 <= k <= p + 1 (entry p + 1 is 0); the host checks
this equivalence for every merged u and every k = 1..p+1 and aborts on a mismatch. The step raises M to ml only after
zsuf(u, ml) ≠ 0, so M <= zk <= p and every ml, mlast and length is <= M; the tested k are ml, ml+1, M+1, mlast+1, mlast+2,
len+1 and 2, all >= 1. For k = p + 2 (mlast = p) the old table read returned the never-written (zero) entry, and the new
test also says zero. So every "zsuf = 0" test gives the same answer; zsuf values used as counts are still read from the
table.
**T1 (top 32 bits, W = 4).** Every bitset the code builds lies in [0, m): masks, qq, ilt, cbad, R, roots, and t.n via
rot_down and the mask. For m <= 224, bits 224..255 are therefore 0, and clearing them is the identity on every value it
is applied to. The host aborts for W = 4 with m > 224. The operation does not depend on the data, so a W = 4 run at 139
executes the same instructions as at 197 and 199.

## Lemma 24 (`rfg` rewrites W1–W8: each computes the same value)
Each item replaces a routine by another that returns the same value on every input that occurs; each has a compile
switch back to the old code. An all-old build gives the same F, canon, node count, hash-slot count and job checksum as
the production build at 139 with W = 4.
* W1 `has(i)`: word chosen by a binary tree over q = i >> 6; q >= W or i < 0 gives 0, as before.
* W2 `rot_down`: the same set {x − s mod m : x ∈ a} ∩ mask, computed on 2W 32-bit words: stage st moves words by st when
  bit st of the word shift is set (stages 1, 2, 4 cover shifts up to 2W − 1), then a funnel shift by r = s & 31 (r = 0
  returns the word). Valid for 1 <= s <= m − 1 with m < 64W, since s >> 5 and (m − s) >> 5 are <= 2W − 1. A device test
  compares it with a naive rotate for every s at m = 193, 197, 199.
* W3 candidate mask and gather drop: gemask(lo, i) = shl.b64(~0, max(lo − 64i, 0)), and PTX gives 0 for shift >= 64, so it
  is {x in word i : x >= lo} for every lo. The gather keeps a partly used frame's bits from its (32 − start)-th set bit
  upward, i.e. drops exactly the 32 − start lowest candidates that the lanes took, as the old loop did.
* W4 `nth_bit`: the word holding the n-th set bit is the first i with n < popc(w_0..w_i), then the half-word, then a
  16/8/4/2/1 popcount bisection; −1 if n >= popc. Same value as the old loop for n >= 0.
* W5 `lowbitB`: lowest non-zero word via ffs of the non-zero-word mask, then ctz; −1 for the empty set.
* W6 extraction of the top candidates for P1: x_0 > x_1 > … are read from the current top non-zero word, then the next
  non-zero word; the same sequence as the old W-word scan; −1 when exhausted. DE_RK = 2 instead of 3 tests fewer
  candidates, which P1 allows for any DE_RK.
* W7 warp OR by `__reduce_or_sync` equals the five xor-shuffles. The per-lane tail-key cache moved from registers to a
  per-thread shared-memory slot after the frame stacks: same reads and writes, one slot per thread.
* W8 `child_rfg` computes t.n = s.n ∪ rot_down(s.n, b) before the T/forb updates: pure computations reordered; the early
  returns happen on the same conditions, and a rejected child is never used.
*Device tests at m = 193, 197, 199 with W = 4* (the only runs where word 3 is non-zero): `nth_bit` (also after the T1
mask), the gather drop, `lowbitB`, `has`, popcount, `rfg_cands` on edge and random sets (about 258 000 cases per m),
device against host `child_rfg` on about 300 000 (node, b) pairs per m from random walks over 56 jobs (K jobs, merged
roots, real qq/ilt tables), every node field, forb soundness, `leaf_rfg` and `cands_rfg` on every walk node, and hash
inserts of all tail keys twice concurrently. All mismatches 0.

## Review status of Lemmas 12–24
Independent reviews read Lemmas 12–17 and 19–24 against the code and found no counting error, no silent drop and
no double count. Their findings and how each was closed:
* Peak-ratio rule: no guard on p and 128-bit masks (closed: masks widened to W words, T1 guard, F checked through 139);
  non-integral bins and u64 F printed without a range check (closed: the host aborts on a non-integral bin, a counter
  overflow or an F overflow); the prefix DP needed its own lemma (closed: R7 with a checksum against explicit
  enumeration); the brute-force and per-bin checks C1 and C2 (done, Lemma 20 checks).
* W = 4 had never executed (closed: device tests of Lemma 24 at 193, 197, 199, and F at 113, 131, 139 with W = 4);
  hash-table size at 199 (closed: 2^23 slots for p > 181; the host aborts if the table is more than half full); DP record volume (closed: I4).
* Comment errors in the code (closed). The hash-insert spin is liveness only (a hang is a timeout, never a value).
* Still open: F(197) and F(199) have no second, independent rule. They are labelled accordingly in values.csv. A
  join-event-counter check (each mask-join path exercised at least once) and failure-injection runs were proposed and
  have not been run.
