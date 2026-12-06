import A002956.Profiles
import A002956.Sieve

namespace A002956.LiftedParts
open Records Finset
noncomputable section

variable {g q b J H C r : ℕ}

def smallTypes (n q J : ℕ) : Finset (Fin n) := univ.filter (fun i => size q i ≤ J)
def longTypes (n q C : ℕ) : Finset (Fin n) := univ.filter (fun i => C < size q i)

def rejected (n q b J C r : ℕ) :=
  Sieve.failures (@size n q) (q+b) 1 r (smallTypes n q J) ∪
    ((Sieve.restricted (@size n q) (q+b) 0 ∅).filter
      (fun v => ∃ i∈longTypes n q C, 0<v i))

structure Window (q b J H C r : ℕ) : Prop where
  height : 1≤H
  range : 18*C<q
  product : 4*C*C<H*q
  small : 2*J≤q
  many : 2*r+H≤J
  neg : b≤C

/-- When fewer than r small types are absent, more than half the weights
in [1,J] have every lift present. This gives both the dense set and an
occupied pair one quotient period apart. -/
theorem regular_of_pass (hg : 0<g) (h : Window q b J H C r) (a : Local (g*q) q b)
    (pass : positive q a.val.val ∉ rejected (g*q) q b J C r) :
    RegularAt g q J H C a.val.val := by
  classical
  let v := positive q a.val.val
  let U := smallTypes (g*q) q J
  let E := U.filter (fun i => v i<1)
  let W := Icc 1 J \ E.image (size q)
  have hq : 0<q := by have := h.range; omega
  have whole : q≤g*q := Nat.le_mul_of_pos_left _ hg
  have hw (i : Fin (g*q)) := (size_bounds hq i).1
  have few : E.card<r := by
    by_contra! hh
    exact pass (mem_union_left _ ((Sieve.mem_failures _ hw _ _ _ _ _).mpr
      ⟨positive_mass a,hh⟩))
  have dense : J+H<2*W.card := by
    have hh := Finset.le_card_sdiff (E.image (size q)) (Icc 1 J)
    rw [Nat.card_Icc] at hh
    have he : (E.image (size q)).card≤E.card := card_image_le
    have := h.many
    dsimp [W]
    omega
  have occur (j : ℕ) (hj : j∈W) (i : Fin (g*q)) (hi : i.val%q=j) :
      a.val.val i≠0 ∧ rep q i.val=j := by
    obtain ⟨mem,good⟩ := mem_sdiff.mp hj
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp mem
    have hs : size q i = j := by simp [size,hi,show j≠0 by omega]
    have hu : i∈U := mem_filter.mpr ⟨mem_univ _,hs.trans_le hj2⟩
    constructor
    · intro zero
      have he : i∈E := mem_filter.mpr ⟨hu,by simp [v,positive,zero]⟩
      exact good (mem_image.mpr ⟨i,he,hs⟩)
    · rw [rep_eq_centered,hi,if_neg (by have := h.small; omega),sub_zero]
  have capped (i : Fin (g*q)) (hi : a.val.val i≠0) : |rep q i.val| ≤ (C:ℤ) := by
    by_cases hp : 0<rep q i.val
    · rw [abs_of_pos hp,← pos_size i hp]
      by_contra! big
      have hh : C<size q i := by exact_mod_cast big
      have hm : v ∈ Sieve.restricted (size q) (q+b) 0 ∅ :=
        (Sieve.mem_restricted _ hw _ _ _ _).mpr ⟨positive_mass a,by simp⟩
      have lt : i∈longTypes (g*q) q C := mem_filter.mpr ⟨mem_univ _,hh⟩
      apply pass
      exact mem_union_right _ (mem_filter.mpr ⟨hm,i,lt,by simp [v,positive,hp,Nat.pos_of_ne_zero hi]⟩)
    · have hneg := neg_entry a i
      have hb := h.neg
      rw [max_eq_right (by omega : 0 ≤ -rep q i.val)] at hneg
      have hm : (1:ℤ) ≤ a.val.val i := by omega
      rw [abs_of_nonpos (le_of_not_gt hp)]
      have hc : (b:ℤ)≤C := by exact_mod_cast hb
      nlinarith [mul_le_mul_of_nonneg_left hm (show 0≤ -rep q i.val by omega)]
  have js (j : ℕ) (hj : j∈W) : j<q := by
    have := (mem_Icc.mp (mem_sdiff.mp hj).1).2
    have := h.small
    omega
  refine ⟨h.height,h.range,h.product,capped,⟨W,sdiff_subset,dense,?_⟩,?_⟩
  · intro j hj
    let i : Fin (g*q) := ⟨j,(js j hj).trans_le whole⟩
    exact ⟨i,occur j hj i (Nat.mod_eq_of_lt (js j hj))⟩
  · intro hg2
    obtain ⟨j,hj⟩ := card_pos.mp (show 0<W.card by omega)
    have htwo := Nat.mul_le_mul_right q hg2
    have lt := js j hj
    let i : Fin (g*q) := ⟨j,lt.trans_le whole⟩
    let k : Fin (g*q) := ⟨j+q,by omega⟩
    have hmod : k.val%q=j := by simp [k,Nat.mod_eq_of_lt lt]
    exact ⟨i,k,(occur j hj i (Nat.mod_eq_of_lt lt)).1,(occur j hj k hmod).1,rfl⟩

def badLocal (n g q b J H C : ℕ) :=
  Nat.card {a : Local n q b // ¬RegularAt g q J H C a.val.val}

theorem bad_injection (hg : 0<g) (h : Window q b J H C r) :
    badLocal (g*q) g q b J H C ≤ Nat.card (KernelCode g) * partitions g b * (rejected (g*q) q b J C r).card := by
  classical
  have room : 2*b<q := by have := h.range; have := h.neg; omega
  let X := {a : Local (g*q) q b // ¬RegularAt g q J H C a.val.val}
  let encode (a : X) : Profile g b × ↥(rejected (g*q) q b J C r) :=
    ⟨profile hg room a.val,positive q a.val.val.val,
      by by_contra hp; exact a.property (regular_of_pass hg h a.val hp)⟩
  have inj : Function.Injective encode := by
    intro a c e
    have hr := profile_determines_rest hg room (a:=a.val) (c:=c.val) (congrArg Prod.fst e)
    have hp : positive q a.val.val.val = positive q c.val.val.val :=
      congrArg Subtype.val (congrArg Prod.snd e)
    exact Subtype.ext (Subtype.ext (Subtype.ext ((split q a.val.val.val).symm.trans
      ((congrArg₂ (· + ·) hr hp).trans (split q c.val.val.val)))))
  have hh := Nat.card_le_card_of_injective encode inj
  rw [Nat.card_prod,profile_card,Nat.card_eq_fintype_card (α:=↥(rejected (g*q) q b J C r)),
      Fintype.card_coe] at hh
  exact hh

/-- An explicit bound depending only on the part alphabet and a generating
function parameter. There are no atom counts on the right-hand side. -/
def sieveBound (n q b J C r : ℕ) (x : ℝ) : ℝ :=
  ((Nat.choose (smallTypes n q J).card r : ℝ)*(1-x^J)^r +
    ∑ a ∈ longTypes n q C, x^(size q a)) *
      (∏ i : Fin n, (1-x^(size q i))⁻¹) / x^(q+b)

theorem rejection_bound {n : ℕ} (hq : 0<q) {x : ℝ} (hx : 0<x) (hx' : x<1) :
    ((rejected n q b J C r).card:ℝ) ≤ sieveBound n q b J C r x := by
  classical
  let w := @size n q
  let U := smallTypes n q J
  let V := longTypes n q C
  let A := Sieve.failures w (q+b) 1 r U
  let B := (Sieve.restricted w (q+b) 0 ∅).filter (fun v => ∃ i∈V, 0<v i)
  have hw (i : Fin n) := (size_bounds hq i).1
  have a := Sieve.many_missing w hw (q+b) 1 J r U (fun i hi => (mem_filter.mp hi).2) hx hx'
  have c := Sieve.large_parts w hw (q+b) V hx hx'
  rw [mul_one] at a
  have hu : ((rejected n q b J C r).card:ℝ) ≤ (A.card:ℝ)+B.card := by
    exact_mod_cast card_union_le A B
  unfold sieveBound
  rw [le_div_iff₀ (by positivity),add_mul]
  exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans (by rw [add_mul]; exact add_le_add a c)

def rowSieve (g q b J C r : ℕ) (x : ℝ) : ℝ :=
  ((Nat.card (KernelCode g) * partitions g b : ℕ):ℝ) * sieveBound (g*q) q b J C r x

theorem bad_bound (hg : 0<g) (h : Window q b J H C r) {x : ℝ} (hx : 0<x) (hx' : x<1) :
    (badLocal (g*q) g q b J H C : ℝ) ≤ rowSieve g q b J C r x := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (bad_injection hg h)
  rw [Nat.cast_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (rejection_bound (by have := h.range; omega) hx hx')
    (by positivity))

def duplicateBound (n J C r : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ g : divisors n, ((n/g.val).totient : ℝ) *
    ∑ b : Fin (maxDefect g.val+1), rowSieve g.val (n/g.val) b.val J C r (x g.val)

theorem irregular_bound {n : ℕ} (x : ℕ → ℝ)
    (hw : ∀ g : divisors n, ∀ b : Fin (maxDefect g.val+1), Window (n/g.val) b.val J H C r)
    (hx : ∀ g : divisors n, 0<x g.val ∧ x g.val<1) :
    (irregular J H C n : ℝ) ≤ duplicateBound n J C r x := by
  rw [irregular_formula]
  unfold duplicateBound
  push_cast
  apply Finset.sum_le_sum
  intro g _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro b _
  have hg := Finset.mem_filter.mp g.property
  have he : g.val * (n/g.val) = n := Nat.mul_div_cancel' hg.2
  have ht := bad_bound (Finset.mem_Icc.mp hg.1).1 (hw g b) (hx g).1 (hx g).2
  rw [he] at ht
  exact ht

theorem duplicate_bound {n : ℕ} [NeZero n] (x : ℕ → ℝ)
    (hw : ∀ g : divisors n, ∀ b : Fin (maxDefect g.val+1), Window (n/g.val) b.val J H C r)
    (hx : ∀ g : divisors n, 0<x g.val ∧ x g.val<1) :
    (excess (@forget n _) : ℝ) ≤ duplicateBound n J C r x :=
  (Nat.cast_le.mpr (excess_bound J H C)).trans (irregular_bound x hw hx)

/-- A common choice working for all retained divisors and all their defects.
Taking k on the scale n^(1/5) gives a small-type cutoff on the scale n^(2/5)
and a large-type cutoff on the scale n^(3/5). -/
theorem window_all {n k : ℕ} (hk : 2≤k) (hn : 100*k^5≤n)
    (d : divisors n) (b : Fin (maxDefect d.val+1)) :
    Window (n/d.val) b.val (4*k^2) (k^2) (k^3) (k^2) := by
  have hd := Finset.mem_filter.mp d.property
  have hg := (Finset.mem_Icc.mp hd.1).2
  have hdiv : n ≤ 9*(n/d.val) :=
    (Nat.mul_div_cancel' hd.2).symm.trans_le (Nat.mul_le_mul_right _ hg)
  have hb : b.val ≤ 7 := by
    refine (Nat.le_of_lt_succ b.isLt).trans ?_
    unfold maxDefect
    split_ifs <;> norm_num
  have h2 : 4 ≤ k^2 := by nlinarith
  have h3 : 8 ≤ k^3 := by nlinarith [Nat.mul_le_mul hk h2]
  have h4 : 2*k^3≤k^4 := by nlinarith [Nat.mul_le_mul_right (k^3) hk]
  have h5 : 2*k^4≤k^5 := by nlinarith [Nat.mul_le_mul_right (k^4) hk]
  have h23 : 2*k^2 ≤ k^3 := by nlinarith [Nat.mul_le_mul_right (k^2) hk]
  have hh : 4*k^4 < n/d.val := by omega
  refine ⟨by omega,by omega,?_,by omega,by omega,by omega⟩
  calc
    4*k^3*k^3 = k^2*(4*k^4) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hh (by omega)

theorem duplicate_bound_all {n k : ℕ} [NeZero n] (hk : 2≤k) (hn : 100*k^5≤n)
    (x : ℕ → ℝ) (hx : ∀ g : divisors n, 0<x g.val ∧ x g.val<1) :
    (excess (@forget n _) : ℝ) ≤ duplicateBound n (4*k^2) (k^3) (k^2) x :=
  duplicate_bound x (window_all hk hn) hx

end
end A002956.LiftedParts
