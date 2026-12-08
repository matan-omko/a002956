import A002956.Conclusion
import A002956.Classification

namespace A002956.Deep
open Finset
noncomputable section

def kept (L g : ℕ) := (range L).filter (fun b => quarterCost g b < L)
def divisors (L n : ℕ) := (Icc 1 L).filter (· ∣ n)

def localRow (L g n : ℕ) : ℝ :=
  if g∣n then ((n/g).totient:ℝ) * ∑ b ∈ kept L g, (localCount g b (n/g):ℝ) else 0

def localSum (L n : ℕ) := ∑ g ∈ Icc 1 L, localRow L g n

def dropped (L : ℕ) (K : ℕ → ℕ) (g : ℕ) :=
  (range (K g)).filter (fun b => L ≤ quarterCost g b)

def omittedBound (L n : ℕ) (K : ℕ → ℕ) (M : ℕ → ℕ → ℕ) : ℕ :=
  ∑ g ∈ n.divisors, (n/g).totient * ∑ b ∈ dropped L K g, Majorant.partBound g (n/g) b (M g b)

def omitted (L : ℕ) (M : ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℝ :=
  omittedBound L n (Near.K (SieveRates.heights n)) (M n)

def duplicateBound (L n J C r : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ g : divisors L n, ((n/g.val).totient : ℝ) * ∑ b : kept L g.val,
    LiftedParts.rowSieve g.val (n/g.val) b.val J C r (x g.val)

theorem keep_bounds {g b L : ℕ} (h : quarterCost g b < L) : g ≤ L ∧ b < L := by
  unfold quarterCost at h
  split at h <;> omega

theorem mem_kept {g b L : ℕ} : b ∈ kept L g ↔ quarterCost g b < L := by
  rw [kept,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨(keep_bounds h).2,h⟩⟩

end
end A002956.Deep

namespace A002956.Deep
open Records
noncomputable section

abbrev Packet (L n : ℕ) := Σ g : divisors L n, Fin (Nat.totient (n/g.val)) ×
  (Σ b : kept L g.val, Local n (n/g.val) b.val)

theorem count (L n : ℕ) : (Nat.card (Packet L n) : ℝ) = localSum L n := by
  classical
  unfold localSum Deep.localRow
  simp only [← Finset.sum_filter]
  unfold Packet
  rw [Nat.card_sigma]
  push_cast
  rw [Finset.sum_coe_sort (divisors L n) (fun g => (Nat.card (Fin (n/g).totient × (Σ b : kept L g, Local n (n/g) b.val)) : ℝ))]
  apply Finset.sum_congr rfl
  intro g hg
  have hd : g ∣ n := (Finset.mem_filter.mp hg).2
  rw [Nat.card_prod, Nat.card_sigma, Nat.cast_mul]
  simp only [Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin, Nat.cast_sum]
  congr 1
  rw [← Finset.sum_coe_sort (kept L g) (fun b => (localCount g b (n/g) : ℝ))]
  simp only [localCount,Nat.mul_div_cancel' hd]
  rfl

variable {L n : ℕ} [NeZero n]

def asFull (g : divisors L n) : n.divisors :=
  ⟨g.val,Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp g.property).2,NeZero.ne n⟩⟩

def read (r : Packet L n) : Atom n :=
  orient (fullLift (asFull r.1) r.2.1) r.2.2.2.val

abbrev Omitted (L : ℕ) (K : ℕ → ℕ) (n : ℕ) :=
  Σ g : n.divisors, Fin (Nat.totient (n/g.val)) ×
    (Σ b : Deep.dropped L K g.val, Local n (n/g.val) b.val)

def extraCount (L : ℕ) (K : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ g ∈ n.divisors, (n/g).totient * ∑ b ∈ Deep.dropped L K g, localCount g b (n/g)

theorem count_extra (L : ℕ) (K : ℕ → ℕ) (n : ℕ) : Nat.card (Omitted L K n) = extraCount L K n := by
  unfold Omitted extraCount
  rw [Nat.card_sigma]
  simp only [Nat.card_prod,Nat.card_sigma,Nat.card_eq_fintype_card (α := Fin _),Fintype.card_fin]
  rw [← Finset.sum_coe_sort n.divisors (fun g =>
    (n/g).totient * ∑ b ∈ Deep.dropped L K g, localCount g b (n/g))]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.sum_coe_sort (Deep.dropped L K g.val) (fun b => localCount g.val b (n/g.val))]
  simp only [localCount,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors g.property)]
  rfl

def projectOmitted {K : ℕ → ℕ} (r : Omitted L K n) : Atom n :=
  orient (fullLift r.1 r.2.1) r.2.2.2.val

/-- Every uncovered atom possessing a core has an omitted representation.
The construction uses exactly one lift per quotient unit. -/
theorem omitted_of_core {K : ℕ → ℕ} {a : Atom n} (h : CoreFound K a) (lost : ¬∃ r : Packet L n, read r = a) :
    ∃ r : Omitted L K n, projectOmitted r = a := by
  obtain ⟨g,u,core⟩ := h
  obtain ⟨ht,hm⟩ := core_local core
  let q := n/g.val
  let mass := negativeMass q (orient u a).val
  have hp : 0 ≤ mass := Finset.sum_nonneg fun i _ => mul_nonneg (le_max_left _ _) (by positivity)
  have he : mass = (mass.toNat:ℤ) := (Int.toNat_of_nonneg hp).symm
  have hsmall : mass.toNat < K g.val := by
    change mass < (K g.val:ℤ) at hm
    omega
  let i := (unitIndex g).symm (ZMod.unitsMap (full_div g) u⁻¹)
  let v := (fullLift g i)⁻¹
  have hu : ZMod.unitsMap (full_div g) v = ZMod.unitsMap (full_div g) u := by
    simp only [v,map_inv,fullLift_spec,i,Equiv.apply_symm_apply,inv_inv]
  have hs : signedTotal q (orient v a).val = q :=
    (reorient (full_div g) hu a id).trans ht
  have hn : negativeMass q (orient v a).val = (mass.toNat:ℤ) :=
    (reorient (full_div g) hu a (fun z => max 0 (-z))).trans he
  let localRec : Local n (n/g.val) mass.toNat := ⟨orient v a,hs,hn⟩
  by_cases low : quarterCost g.val mass.toNat < L
  · let d : divisors L n := ⟨g.val, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors g.property,(keep_bounds low).1⟩,
        Nat.dvd_of_mem_divisors g.property⟩⟩
    exact (lost ⟨⟨d,i,⟨mass.toNat,mem_kept.mpr low⟩,localRec⟩,orient_inv (fullLift g i) a⟩).elim
  let b : Deep.dropped L K g.val :=
    ⟨mass.toNat,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsmall,le_of_not_gt low⟩⟩
  exact ⟨⟨g,i,b,localRec⟩,orient_inv (fullLift g i) a⟩

theorem missing_bound (K : ℕ → ℕ) :
    missing (@read L n _) ≤ Nat.card {a : Atom n // ¬CoreFound K a} + extraCount L K n := by
  classical
  rw [← count_extra]
  let D := {a : Atom n // ¬CoreFound K a} ⊕ Omitted L K n
  let decode : D → Atom n := Sum.elim Subtype.val projectOmitted
  have repr (a : {a : Atom n // ¬∃ r : Packet L n, read r = a}) : ∃ r : D, decode r=a.val := by
    by_cases h : CoreFound K a.val
    · obtain ⟨r,e⟩ := omitted_of_core h a.property
      exact ⟨Sum.inr r,e⟩
    · exact ⟨Sum.inl ⟨a.val,h⟩,rfl⟩
  choose encode hencode using repr
  have inj : Function.Injective encode := fun a b e =>
    Subtype.ext ((hencode a).symm.trans ((congrArg decode e).trans (hencode b)))
  exact (Nat.card_le_card_of_injective encode inj).trans_eq Nat.card_sum


theorem omitted_le (L n : ℕ) (K : ℕ → ℕ) (M : ℕ → ℕ → ℕ)
    (room : ∀ g ∈ n.divisors, ∀ b ∈ Deep.dropped L K g, 2*b<n/g) :
    extraCount L K n ≤ omittedBound L n K M :=
  Finset.sum_le_sum fun g hg => Nat.mul_le_mul_left _ (Finset.sum_le_sum fun b hb =>
    Majorant.local_le (Nat.pos_of_mem_divisors hg) (room g hg b hb) _)

end
end A002956.Deep

namespace A002956.Deep
open Records LiftedParts
noncomputable section

variable {L n : ℕ} [NeZero n]

theorem period_pos (g : divisors L n) : 0 < n/g.val := by
  have hg := Finset.mem_filter.mp g.property
  exact Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hg.2) (Finset.mem_Icc.mp hg.1).1

def Regular (J H C : ℕ) (r : Packet L n) :=
  RegularAt r.1.val (n/r.1.val) J H C r.2.2.2.val.val

theorem period_le {J H C : ℕ} (hsize : ∀ d : divisors L n, 2*L*C < n/d.val)
    {r t : Packet L n} (hr : Regular J H C r)
    (ht : Regular J H C t) (e : read r = read t) : n/t.1.val ≤ n/r.1.val := by
  by_cases h : 1 < r.1.val
  · obtain ⟨i,j,hi,hj,step⟩ := hr.pair h
    have tr := transfer (u := fullLift (asFull r.1) r.2.1) (v := fullLift (asFull t.1) t.2.1)
      (a := r.2.2.2.val) (b := t.2.2.2.val) e
    have hg := Finset.mem_Icc.mp (Finset.mem_filter.mp r.1.property).1
    have size : 2*r.1.val*C < n/t.1.val :=
      lt_of_le_of_lt (Nat.mul_le_mul_right C (Nat.mul_le_mul_left 2 hg.2)) (hsize t.1)
    have hp := pair_period (full_div (asFull t.1)) (Nat.mul_div_cancel' (Finset.mem_filter.mp r.1.property).2)
      hg.1 size ((fullLift (asFull t.1) t.2.1)⁻¹*fullLift (asFull r.1) r.2.1) i j step
      (ht.cap _ (by rw [tr]; exact hi)) (ht.cap _ (by rw [tr]; exact hj))
    exact Nat.le_of_dvd (period_pos r.1) hp
  · have hg := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.1.property).1).1
    rw [show r.1.val=1 by omega,Nat.div_one]
    exact Nat.div_le_self _ _

theorem same_divisor {J H C : ℕ} (hsize : ∀ d : divisors L n, 2*L*C < n/d.val)
    {r t : Packet L n} (hr : Regular J H C r)
    (ht : Regular J H C t) (e : read r = read t) : r.1 = t.1 := by
  have hq := le_antisymm (period_le hsize ht hr e.symm) (period_le hsize hr ht e)
  have a := Nat.mul_div_cancel' (Finset.mem_filter.mp r.1.property).2
  have b := Nat.mul_div_cancel' (Finset.mem_filter.mp t.1.property).2
  rw [hq] at a
  exact Subtype.ext (Nat.eq_of_mul_eq_mul_right (period_pos t.1) (a.trans b.symm))

/-- The actual record-to-atom map is injective on records satisfying the
finite regularity test. This includes the choices of lift and defect. -/
theorem regular_injective (J H C : ℕ) (hsize : ∀ d : divisors L n, 2*L*C < n/d.val) :
    Function.Injective (fun r : {r : Packet L n // Regular J H C r} => read r.val) := by
  rintro ⟨⟨g,u,b,a⟩,hr⟩ ⟨⟨g',v,b',a'⟩,ht⟩ he
  have hg : g=g' := same_divisor hsize hr ht he
  subst g'
  change orient (fullLift (asFull g) u) a.val = orient (fullLift (asFull g) v) a'.val at he
  have hu := same_unit (full_div (asFull g)) hr ht a.property.1 a'.property.1 he
  rw [fullLift_spec,fullLift_spec] at hu
  have hv := (unitIndex (asFull g)).injective hu
  subst v
  have ha := orient_injective _ he
  have hb : b=b' := by
    apply Subtype.ext
    have e := a.property.2
    rw [ha,a'.property.2] at e
    exact_mod_cast e.symm
  subst b'
  have hh := Subtype.ext ha
  subst a'
  rfl

def irregular (L J H C n : ℕ) : ℕ :=
  Nat.card {r : Packet L n // ¬Regular J H C r}

theorem excess_bound (J H C : ℕ) (hsize : ∀ d : divisors L n, 2*L*C < n/d.val) :
    excess (@read L n _) ≤ irregular L J H C n :=
  excess_le_irregular _ (Regular J H C) (regular_injective J H C hsize)

/-- Local coordinates suffice for counting failures, with the totient as
the exact orientation multiplicity. -/
theorem irregular_formula (L J H C n : ℕ) :
    irregular L J H C n = ∑ g : divisors L n, (n/g.val).totient *
      ∑ b : kept L g.val,
        Nat.card {a : Local n (n/g.val) b.val //
          ¬RegularAt g.val (n/g.val) J H C a.val.val} := by
  let D := Σ g : divisors L n, Fin (n/g.val).totient ×
    (Σ b : kept L g.val,
      {a : Local n (n/g.val) b.val // ¬RegularAt g.val (n/g.val) J H C a.val.val})
  let equiv : {r : Packet L n // ¬Regular J H C r} ≃ D := {
    toFun := fun r => ⟨r.val.1,r.val.2.1,r.val.2.2.1,r.val.2.2.2,r.property⟩
    invFun := fun r => ⟨⟨r.1,r.2.1,r.2.2.1,r.2.2.2.val⟩,r.2.2.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  unfold irregular
  rw [Nat.card_congr equiv]
  simp only [D,Nat.card_sigma,Nat.card_prod,Nat.card_eq_fintype_card (α := Fin _),Fintype.card_fin]

variable {J H C r : ℕ}

theorem irregular_bound {n : ℕ} (x : ℕ → ℝ)
    (hw : ∀ g : divisors L n, ∀ b : kept L g.val, Window (n/g.val) b.val J H C r)
    (hx : ∀ g : divisors L n, 0<x g.val ∧ x g.val<1) :
    (irregular L J H C n : ℝ) ≤ Deep.duplicateBound L n J C r x := by
  rw [irregular_formula]
  unfold Deep.duplicateBound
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
    (hsize : ∀ d : divisors L n, 2*L*C < n/d.val)
    (hw : ∀ g : divisors L n, ∀ b : kept L g.val, Window (n/g.val) b.val J H C r)
    (hx : ∀ g : divisors L n, 0<x g.val ∧ x g.val<1) :
    (excess (@read L n _) : ℝ) ≤ Deep.duplicateBound L n J C r x :=
  (Nat.cast_le.mpr (excess_bound J H C hsize)).trans (irregular_bound x hw hx)

end
end A002956.Deep

namespace A002956.Deep
open Filter Finset SieveRates Descent Euler LiftedParts
noncomputable section

theorem room_at {n : ℕ} (h : 12*(n:ℝ)^(1/2-1/420:ℝ) ≤ n) (L : ℕ) :
    ∀ g ∈ n.divisors, ∀ b ∈ Deep.dropped L (Near.K (heights n)) g, 2*b<n/g := by
  have hr : 12*Sparse.cutoff (1/2-1/420) n ≤ n := by
    have he : 12*(Sparse.cutoff (1/2-1/420) n:ℝ) ≤ n :=
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0≤(n:ℝ)^(1/2-1/420:ℝ)))
        (by norm_num : (0:ℝ)≤12)).trans h
    exact_mod_cast he
  intro g _ b hb
  have hh := mem_range.mp (mem_filter.mp hb).1
  have hc : 12*heights n g ≤ n/g := by
    by_cases hg : g=0
    · simp [heights,hg]
    apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hg)).mpr
    rw [mul_assoc,mul_comm (heights n g)]
    exact (Nat.mul_le_mul_left 12 (Nat.mul_div_le _ _)).trans hr
  unfold Near.K at hh
  omega

theorem room (L : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ g ∈ n.divisors, ∀ b ∈ Deep.dropped L (Near.K (heights n)) g,
    2*b<n/g := by
  filter_upwards [power_gap (by norm_num : (1/2-1/420:ℝ)<1) 12] with n h
  rw [Real.rpow_one] at h
  exact room_at h L

theorem window_all {n L k : ℕ} (hk : 2≤k) (hn : 100*k^5≤n) (hL : L≤k)
    (d : divisors L n) :
    2*L*k^3 < n/d.val ∧ ∀ b : kept L d.val,
      Window (n/d.val) b.val (4*k^2) (k^2) (k^3) (k^2) := by
  have hg := mem_Icc.mp (mem_filter.mp d.property).1
  have hq : 100*k^4 ≤ n/d.val := (Nat.le_div_iff_mul_le hg.1).mpr
    ((Nat.mul_le_mul_left _ (hg.2.trans hL)).trans (by rw [mul_assoc,←pow_succ]; exact hn))
  have h2 : 4 ≤ k^2 := by nlinarith
  have h3 : 8 ≤ k^3 := by nlinarith [Nat.mul_le_mul hk h2]
  have h4 : 2*k^3≤k^4 := by nlinarith [Nat.mul_le_mul_right (k^3) hk]
  have h23 : 2*k^2 ≤ k^3 := by nlinarith [Nat.mul_le_mul_right (k^2) hk]
  have hh : 4*k^4 < n/d.val := by omega
  constructor
  · calc
      2*L*k^3 ≤ 2*k*k^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL)
      _ = 2*k^4 := by ring
      _ < _ := by omega
  intro b
  have hb := (keep_bounds (mem_kept.mp b.property)).2
  have hk2 : k≤k^2 := by nlinarith
  refine ⟨by omega,by omega,?_,by omega,by omega,by omega⟩
  calc
    4*k^3*k^3 = k^2*(4*k^4) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hh (by omega)

end
end A002956.Deep

namespace A002956.Deep
open Filter Finset Records Descent SieveRates Euler
noncomputable section

theorem incidence {L n : ℕ} [NeZero n] :
    |actual n - localSum L n| ≤ (missing (@read L n _) : ℝ) + excess (@read L n _) := by
  have h : actual n + excess (@read L n _) =
      (Nat.card (Packet L n) : ℝ) + missing (@read L n _) := by
    change (↑(Nat.card (Atom n)):ℝ) + _ = _
    exact_mod_cast incidence_balance (@read L n _)
  rw [Deep.count] at h
  have hm : 0 ≤ (missing (@read L n _):ℝ) := by positivity
  have he : 0 ≤ (excess (@read L n _):ℝ) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- A single geometric input handles any feasible depth and any marking rule. -/
theorem discrepancy_at {n L : ℕ} [NeZero n] (M : ℕ → ℕ → ℕ → ℕ)
    (hn : 2 ≤ n) (hcut : 0 < cutoff n)
    (hs : StructureAt n (scrap n) (cutoff n) (rounds n))
    (hk : 2 ≤ k n) (hn' : 100*k n^5 ≤ n) (hl' : L ≤ k n)
    (hr : ∀ g ∈ n.divisors, ∀ b ∈ Deep.dropped L (Near.K (heights n)) g, 2*b < n/g) :
    |actual n - localSum L n| ≤
      (Near.failCount n (scrap n) (heights n) : ℝ) + Deep.omitted L M n +
      duplicateBound L n (4*k n^2) (k n^3) (k n^2) (radius n) +
      (n:ℝ)^cost (cutoff n) (rounds n)*previous n := by
  have hw := Deep.window_all hk hn' hl'
  have many := Deep.duplicate_bound (radius n) (fun d => (hw d).1) (fun d => (hw d).2)
    (fun d => radius_mem (NeZero.pos n) (mem_Icc.mp (mem_filter.mp d.property).1).1)
  have rare : missing (@read L n _) ≤ Majorant.noCore n (Near.K (heights n)) +
      omittedBound L n (Near.K (heights n)) (M n) := by
    simp only [Majorant.noCore, dif_neg (NeZero.ne n)]
    exact (Deep.missing_bound _).trans (Nat.add_le_add_left (omitted_le L n _ (M n) hr) _)
  have split := split_count hn (scrap n) (cutoff n) (rounds n) (heights n)
  rw [no_residual (m:=cutoff n) hn hcut (rounds_ok n) hs,zero_add] at split
  have rare' := Nat.cast_le (α:=ℝ) |>.mpr (rare.trans (Nat.add_le_add_right split _))
  apply incidence.trans
  unfold Deep.omitted
  push_cast at rare'
  linarith

/-- The same threshold works simultaneously for all depths through ⌊n^(9/50)⌋. -/
theorem discrepancy_uniform :
    ∀ᶠ n : ℕ in atTop, ∀ L ≤ k n, ∀ M : ℕ → ℕ → ℕ → ℕ,
      |actual n - localSum L n| ≤
      (Near.failCount n (scrap n) (heights n) : ℝ) + Deep.omitted L M n +
      duplicateBound L n (4*k n^2) (k n^3) (k n^2) (radius n) +
      (n:ℝ)^cost (cutoff n) (rounds n)*previous n := by
  have hp := parameters (β:=1/2-3/128) (by norm_num) (by norm_num)
  filter_upwards [hp,Shape.classification,eventually_ge_atTop (2:ℕ),k_lower,k_size,
    power_gap (by norm_num : (1/2-1/420:ℝ)<1) 12] with n h hs hn hk hn' hr
  letI : NeZero n := ⟨by omega⟩
  rw [Real.rpow_one] at hr
  exact fun L hl M => discrepancy_at M hn h.1 hs hk.2 hn' hl (room_at hr L)

/-- At any fixed depth, missing and multiply represented atoms are controlled
by a finite sum of partition and sieve bounds, plus the smaller-order recurrence. -/
theorem discrepancy (L : ℕ) (_hL : 0<L) (M : ℕ → ℕ → ℕ → ℕ) :
    ∀ᶠ n : ℕ in atTop, |actual n - localSum L n| ≤
      (Near.failCount n (scrap n) (heights n) : ℝ) + Deep.omitted L M n +
      duplicateBound L n (4*k n^2) (k n^3) (k n^2) (radius n) +
      (n:ℝ)^cost (cutoff n) (rounds n)*previous n := by
  filter_upwards [discrepancy_uniform,large_power (by norm_num : (0:ℝ)<9/50) L] with n h hl
  exact h L (Nat.le_floor hl) M

end
end A002956.Deep
