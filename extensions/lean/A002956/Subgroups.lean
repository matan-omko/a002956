import A002956.Order

namespace A002956.Descent
open Records Near Finset Fourier Filter Asymptotics
noncomputable section
variable {n g q S m d L : ℕ}

/-- At most L distinct labels escape a proper subgroup. There is no
restriction on how many times each escaping label occurs. -/
def SubgroupCase [NeZero n] (L : ℕ) (a : Atom n) :=
  ∃ (g : n.divisors) (u : (ZMod n)ˣ), 1<n/g.val ∧ (outside (n/g.val) (orient u a)).card≤L

abbrev Fiber (n L q : ℕ) := {a : Atom n // 1<q ∧ (outside q a).card≤L}

theorem fiber_le (hn : 1<n) (hg : g∈n.divisors) (L : ℕ) :
    Nat.card (Fiber n L (n/g)) ≤ previous n * n * n^(3*L) := by
  have eq := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)).symm
  by_cases big : 1<n/g
  · have half : g≤n/2 := (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
      ((Nat.mul_le_mul_left _ big).trans_eq eq.symm)
    have hmax : a g ≤ previous n := le_sup (mem_range.mpr (by omega : g<n/2+1))
    have hq : 0<n/g := by omega
    let D := (Atom g × Option (Fin g)) × Scrap n L
    let f (z : D) := expand eq hq (decode z.1) + z.2.val.val
    have has (b : Fiber n L (n/g)) : ∃ z : D, f z=b.val.val := by
      obtain ⟨r,hr⟩ := kernel_code eq (Nat.pos_of_mem_divisors hg) hq b.val
      obtain ⟨z,hz⟩ := scrap eq hq b.val b.property.2
      exact ⟨(r,z),by change expand eq hq (decode r)+z.val.val=_; rw [hr,hz.symm]⟩
    choose enc he using has
    have inj : Function.Injective enc := fun a b e =>
      Subtype.ext (Subtype.ext ((he a).symm.trans ((congrArg f e).trans (he b))))
    apply (Nat.card_le_card_of_injective enc inj).trans
    rw [Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card (α:=Option (Fin g)),
      Fintype.card_option,Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.mul_le_mul hmax (by omega)) (scrap_le hn L)
  · haveI : IsEmpty (Fiber n L (n/g)) := ⟨fun b => big b.property.1⟩
    simp

abbrev SubCode (n L : ℕ) [NeZero n] :=
  (ZMod n)ˣ × (Σ g : n.divisors, Fiber n L (n/g.val))

theorem subgroup_le [NeZero n] (hn : 1<n) (L : ℕ) :
    Nat.card {a : Atom n // SubgroupCase L a} ≤ n^(3*L+3)*previous n := by
  let f (z : SubCode n L) := orient z.1 z.2.2.val
  have has (b : {a : Atom n // SubgroupCase L a}) : ∃ z : SubCode n L, f z=b.val := by
    obtain ⟨g,u,hq,hs⟩ := b.property
    refine ⟨(u⁻¹,⟨g,⟨orient u b.val,hq,hs⟩⟩),?_⟩
    simpa only [inv_inv] using orient_inv u⁻¹ b.val
  choose enc he using has
  have inj : Function.Injective enc := fun a b e =>
    Subtype.ext ((he a).symm.trans ((congrArg f e).trans (he b)))
  apply (Nat.card_le_card_of_injective enc inj).trans
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=(ZMod n)ˣ),
    ZMod.card_units_eq_totient,Nat.card_sigma]
  rw [sum_coe_sort n.divisors (fun g => Nat.card (Fiber n L (n/g)))]
  apply (Nat.mul_le_mul (Nat.totient_le n) (sum_le_sum (fun g hg => fiber_le hn hg L))).trans
  rw [sum_const,smul_eq_mul]
  apply (Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n))).trans_eq
  rw [pow_add]; ring

def budgetLabels (m d : ℕ) := d*d*m*(2*d)+1

def Residual [NeZero n] (S m d : ℕ) (a : Atom n) :=
  ¬Fits S a ∧ ¬SubgroupCase (budgetLabels m d) a

theorem residual_interval [NeZero n] (hn : 1<n) (hm : 0<m) (hd : n<2^d) {a : Atom n}
    (h : Residual S m d a) :
    ∃ (q : ℕ) (u : (ZMod n)ˣ), 1<q ∧ q∣n ∧ m≤d*q ∧
      outliers q m d (orient u a) ≤ budgetLabels m d ∧
      budgetLabels m d < (outside q (orient u a)).card := by
  obtain ⟨q,hq,qn,u,hu⟩ := quotient_interval a hn hm hd
  have ne : budgetLabels m d < (outside q (orient u a)).card := by
    apply lt_of_not_ge
    intro small
    let g : n.divisors := ⟨n/q,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd qn,by omega⟩⟩
    apply h.2
    refine ⟨g,u,?_⟩
    rw [show n/g.val=q from Nat.div_div_self qn (by omega)]
    exact ⟨hq,small⟩
  refine ⟨q,u,hq,qn,?_,hu,ne⟩
  exact le_of_not_gt (fun short => not_le_of_gt ne ((outside_le (orient u a) (by omega) short).trans hu))

def residualCount (n S m d : ℕ) :=
  if h : n=0 then 0 else
    letI : NeZero n := ⟨h⟩
    Nat.card {a : Atom n // Residual S m d a}

theorem split_count (hn : 1<n) (S m d : ℕ) (H : ℕ → ℕ) :
    Majorant.noCore n (K H) ≤ residualCount n S m d + failCount n S H +
      n^(cost m d)*previous n := by
  classical
  letI : NeZero n := ⟨by omega⟩
  let X := {a : Atom n // ¬CoreFound (K H) a}
  let Y := ({a : Atom n // Residual S m d a} ⊕ FailCode n S H) ⊕
    {a : Atom n // SubgroupCase (budgetLabels m d) a}
  let f : Y → Counts n := Sum.elim (Sum.elim (fun r => r.val.val) unpack) (fun r => r.val.val)
  have rep (a : X) : ∃ r : Y, f r=a.val.val := by
    by_cases h : Fits S a.val
    · obtain ⟨r,e⟩ := encode_failure a.property h
      exact ⟨.inl (.inr r),e⟩
    by_cases h' : SubgroupCase (budgetLabels m d) a.val
    · exact ⟨.inr ⟨a.val,h'⟩,rfl⟩
    exact ⟨.inl (.inl ⟨a.val,h,h'⟩),rfl⟩
  choose enc he using rep
  have inj : Function.Injective enc := fun a b e =>
    Subtype.ext (Subtype.ext ((he a).symm.trans ((congrArg f e).trans (he b))))
  simp only [Majorant.noCore,residualCount,dif_neg (NeZero.ne n)]
  apply (Nat.card_le_card_of_injective enc inj).trans
  rw [Nat.card_sum,Nat.card_sum]
  exact Nat.add_le_add (Nat.add_le_add_left (fail_le hn S H) _) (subgroup_le hn _)

/-- A sufficient structural statement on normalized atoms only. -/
def StructureAt (n S m d : ℕ) [NeZero n] : Prop :=
  ∀ (q : ℕ) (a : Atom n), 1<q → q∣n → m≤d*q →
    outliers q m d a ≤ budgetLabels m d →
    budgetLabels m d < (outside q a).card →
    Fits S a ∨ SubgroupCase (budgetLabels m d) a

theorem no_residual [NeZero n] (hn : 1<n) (hm : 0<m) (hd : n<2^d)
    (h : StructureAt n S m d) : residualCount n S m d=0 := by
  haveI : IsEmpty {a : Atom n // Residual S m d a} := by
    constructor
    intro a
    obtain ⟨q,u,hq,qn,large,few,many⟩ := residual_interval hn hm hd a.property
    obtain hf|hs := h q (orient u a.val) hq qn large few many
    · exact unfit_orient a.property.1 u hf
    obtain ⟨g,v,proper,out⟩ := hs
    rw [Dense.compose] at out
    exact a.property.2 ⟨g,v*u,proper,out⟩
  simp [residualCount,NeZero.ne n]

def numeric (n k S : ℕ) (H : ℕ → ℕ) (M : ℕ → ℕ → ℕ) (x : ℕ → ℝ) : ℝ :=
  ((failCount n S H + Majorant.omittedBound n (K H) M:ℕ):ℝ) +
    LiftedParts.duplicateBound n (4*k^2) (k^3) (k^2) x

theorem structured_bound [NeZero n] {k : ℕ} {H : ℕ → ℕ} {M : ℕ → ℕ → ℕ} {x : ℕ → ℝ}
    (hn : 1<n) (hm : 0<m) (hd : n<2^d) (h : StructureAt n S m d)
    (ok : Majorant.Admissible n k (K H) x) :
    |actual n-total localRow n| ≤ numeric n k S H M x + (n:ℝ)^cost m d*previous n := by
  apply (Majorant.discrepancy_bound ok M).trans
  have hh := split_count hn S m d H
  rw [no_residual hn hm hd h,zero_add] at hh
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hh
  unfold Majorant.bound numeric
  push_cast at hc ⊢
  linarith

theorem structured_targets (tr : Elementary.Truncation) {β : ℝ} (hb : 0≤β) (ht : β<1/2)
    {k S : ℕ → ℕ} {H : ℕ → ℕ → ℕ} {x : ℕ → ℕ → ℝ} {M : ℕ → ℕ → ℕ → ℕ}
    (ok : ∀ᶠ n in atTop, Majorant.Admissible n (k n) (K (H n)) (x n))
    (shape : ∀ᶠ n in atTop, ∀ [NeZero n], StructureAt n (S n) (Sparse.cutoff β n) (rounds n))
    (bound : (fun n => numeric n (k n) (S n) (H n) (M n) (x n)) =O[atTop] remainderScale)
    (raw : ∀ g ∈ rows, (fun n => localRow g n - rawRow g n) =O[atTop] remainderScale) :
    Target E ∧ Target F := by
  apply Elementary.targets tr _ raw
  have hp := parameters hb ht
  apply absorb tr bound (e:=fun n => cost (Sparse.cutoff β n) (rounds n)) (hp.mono fun _ h => h.2)
  filter_upwards [ok,hp,shape,eventually_ge_atTop (2:ℕ)] with n hn h hs hn2
  letI : NeZero n := ⟨by omega⟩
  exact structured_bound hn2 h.1 (rounds_ok n) hs hn

end
end A002956.Descent
