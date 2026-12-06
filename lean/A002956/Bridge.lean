import A002956.Band

namespace A002956.Descent
open Records Near Finset Sparse LiftedParts CoreTypes Filter Asymptotics
noncomputable section
variable {n q g S m d : ℕ}

theorem mult_mem {a : Atom n} {U : Finset (Occ a)} {i : Fin n}
    (h : mult a U i ≠ 0) : i ∈ labels U := by
  by_contra bad
  apply h
  rw [mult,sum_apply]
  apply sum_eq_zero
  intro j hj
  exact Pi.single_eq_of_ne (show i≠j.1 by
    intro e
    exact bad (mem_image.mpr ⟨j,hj,e.symm⟩)) _

theorem mult_mass {a : Atom n} {U : Finset (Occ a)} (p : ∀ i∈U, 0<wt q a i) :
    (Packets.mass (size q) (mult a U):ℤ) = ∑ i∈U, wt q a i := by
  have h : Packets.mass (size q) (mult a U) = ∑ i∈U, size q i.1 := by
    simp only [Packets.mass,mult,sum_apply,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp [Pi.single_apply,mul_ite]
  rw [h,Nat.cast_sum]
  exact sum_congr rfl fun i hi => pos_size _ (p i hi)

/-- From a full strip near zero to a positive subpartition. The cost of
all omitted occurrences is measured in distinct residue labels. -/
theorem strip_partition {a : Atom n} {C X : Finset (Occ a)} {lo hi B : ℕ} {hd : q∣n}
    (hn : n=g*q) (hg : 0<g) (hp : 0<lo) (ht : hi<q) (band : Strip hd a C lo hi)
    (apart : Disjoint C X) (proper : C ∪ X ≠ univ)
    (cap : ∀ i ∈ X, |wt q a i| ≤ (hi:ℤ)-lo+1) (bp : 0<B)
    (budget : (labels (univ \ X)).card + ((B-1)*g + lo/B) +
      supportLimit (rounds g) (Nat.sqrt g+1) ≤ S) :
    ∃ (v : Counts n) (s : ℕ), s≤q ∧ v≤a.val ∧ Positive q v s ∧
      (support (a.val-v)).card≤S := by
  let P := X.filter (fun i => 0<wt q a i)
  let N := X.filter (fun i => wt q a i<0)
  let Z := (support a.val).filter (fun i => i.val%q=0)
  let E := labels (univ \ X)
  have pos (i : Occ a) (hi : i ∈ P) : 0<wt q a i := (mem_filter.mp hi).2
  have limits := strip_mass hp ht band apart proper cap
  have hq : 0<q := by omega
  have nc := negative_labels hn hq N bp (fun _ hi => (mem_filter.mp hi).2)
    (limits N (filter_subset _ _)).1
  have pc := (limits P (filter_subset _ _)).2
  rw [← mult_mass pos] at pc
  have hsum : mult a (univ \ P) + mult a P = a.val := by
    unfold mult
    rw [sum_sdiff (subset_univ P)]
    exact mult_univ a
  have le : mult a P ≤ a.val := by
    intro i
    have hh := congrFun hsum i
    rw [Pi.add_apply] at hh
    exact (Nat.le_add_left _ _).trans_eq hh
  refine ⟨mult a P,Packets.mass (size q) (mult a P),by omega,le,⟨?_,rfl⟩,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mult_mem hi)
    exact pos j hj
  have sub : support (a.val-mult a P) ⊆ (E ∪ labels N) ∪ Z := by
    intro i hi
    have hz : a.val i - mult a P i ≠ 0 := (mem_filter.mp hi).2
    have he := congrFun hsum i
    rw [Pi.add_apply] at he
    have hh : mult a (univ \ P) i ≠ 0 := by omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mult_mem hh)
    by_cases h : j∈X
    · have hnp : ¬0<wt q a j := fun h' => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨h,h'⟩)
      by_cases neg : wt q a j<0
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨h,neg⟩,rfl⟩))
      have zero : rep q j.1.val=0 := by change wt q a j=0; omega
      rw [rep_eq_centered] at zero
      have lt := Nat.mod_lt j.1.val hq
      refine mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,?_⟩)
      split at zero <;> omega
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨j,mem_sdiff.mpr ⟨mem_univ _,h⟩,rfl⟩))
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply le_trans _ budget
  exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left nc _))
    (kernel_support a hn hg hq)

def HasStrip [NeZero n] (S : ℕ) (a : Atom n) : Prop :=
  ∃ (g : n.divisors) (u : (ZMod n)ˣ) (C X : Finset (Occ (orient u a))) (lo hi B : ℕ),
    0<lo ∧ lo≤hi ∧ hi<n/g.val ∧ Strip (full_div g) (orient u a) C lo hi ∧
    Disjoint C X ∧ C ∪ X ≠ univ ∧
    (∀ i∈X, |wt (n/g.val) (orient u a) i| ≤ (hi:ℤ)-lo+1) ∧ 0<B ∧
    (labels (univ \ X)).card + ((B-1)*g.val + lo/B) +
      supportLimit (rounds g.val) (Nat.sqrt g.val+1) ≤ S

theorem strip_fits [NeZero n] {a : Atom n} (h : HasStrip S a) : Fits S a := by
  obtain ⟨g,u,C,X,lo,hi,B,hp,_,ht,band,apart,proper,cap,bp,budget⟩ := h
  refine ⟨g,u,?_⟩
  exact strip_partition (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors g.property)).symm
    (Nat.pos_of_mem_divisors g.property) hp ht band apart proper cap bp budget

/-- Remaining combinatorial construction, with only the short-interval
and distinct-label conditions on its input. -/
def StripAt (n S m d : ℕ) [NeZero n] : Prop :=
  ∀ (q : ℕ) (a : Atom n), 1<q → q∣n → m≤d*q →
    Fourier.outliers q m d a ≤ budgetLabels m d →
    budgetLabels m d < (outside q a).card →
    HasStrip S a ∨ SubgroupCase (budgetLabels m d) a

theorem strip_structure [NeZero n] (h : StripAt n S m d) : StructureAt n S m d := by
  intro q a hq hd hm few many
  exact (h q a hq hd hm few many).imp strip_fits id

theorem strip_targets (tr : Elementary.Truncation) {β : ℝ} (hb : 0≤β) (ht : β<1/2)
    {k S : ℕ → ℕ} {H : ℕ → ℕ → ℕ} {x : ℕ → ℕ → ℝ} {M : ℕ → ℕ → ℕ → ℕ}
    (ok : ∀ᶠ n in atTop, Majorant.Admissible n (k n) (K (H n)) (x n))
    (shape : ∀ᶠ n in atTop, ∀ [NeZero n], StripAt n (S n) (Sparse.cutoff β n) (rounds n))
    (bound : (fun n => numeric n (k n) (S n) (H n) (M n) (x n)) =O[atTop] remainderScale)
    (raw : ∀ g ∈ rows, (fun n => localRow g n - rawRow g n) =O[atTop] remainderScale) :
    Target E ∧ Target F := by
  apply structured_targets tr hb ht ok _ bound raw
  filter_upwards [shape] with n hs
  intro inst
  exact strip_structure hs

end
end A002956.Descent
