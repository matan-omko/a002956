import A002956.Coefficient

namespace A002956.Euler
open Finset Real LiftedParts Descent Elementary
noncomputable section

/-- Discarding indices above k loses no information at mass k. -/
theorem bounded_head {α : Type*} {k m : ℕ} (hk : k≤m)
    (f : α → Counts m) (hm : ∀ a, mass (f a) = k) (hf : Function.Injective f) :
    Nat.card α ≤ partitions 1 k := by
  classical
  let ix (i : Fin k) : Fin m :=
    ⟨if partSize i=m then 0 else partSize i,by
      have hp := size_pos i
      have hh : partSize i≤k := by unfold partSize; split <;> omega
      split <;> omega⟩
  have sizeIx (i : Fin k) : partSize (ix i)=partSize i := by
    have := size_pos i
    simp only [ix,partSize] at *
    split_ifs <;> omega
  have inj {l : ℕ} : Function.Injective (@partSize l) := by
    intro i j e
    apply Fin.ext
    unfold partSize at e
    split_ifs at e <;> omega
  have hi : Function.Injective ix := by
    intro i j h
    apply inj
    rw [← sizeIx i,← sizeIx j,h]
  have bound (a : α) (i : Fin m) : partSize i * f a i ≤ k :=
    (single_le_sum (s:=univ) (fun j _ => Nat.zero_le (partSize j * f a j))
      (mem_univ i)).trans_eq (hm a)
  have missing (a : α) (i : Fin m) (h : ¬∃ j, ix j=i) : f a i=0 := by
    by_contra hp
    have hh := (Nat.le_mul_of_pos_right (partSize i) (Nat.pos_of_ne_zero hp)).trans (bound a i)
    have hpos := size_pos i
    let j : Fin k := ⟨if partSize i=k then 0 else partSize i,by split <;> omega⟩
    apply h
    refine ⟨j,inj ?_⟩
    rw [sizeIx]
    change (if (if partSize i=k then 0 else partSize i)=0 then k else
      (if partSize i=k then 0 else partSize i)) = _
    split_ifs <;> omega
  let v (a : α) : Colored 1 k := fun i =>
    ⟨f a (ix i.1),Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ (size_pos _)).trans (bound a _))⟩
  have eq (a : α) : partWeight (v a)=k := by
    have h : (∑ i ∈ univ.image ix, partSize i*f a i) = mass (f a) := by
      apply sum_subset (subset_univ _)
      intro i _ hn
      rw [missing a i (by simpa using hn),mul_zero]
    rw [sum_image hi.injOn] at h
    rw [← ordinary_mass]
    apply Eq.trans _ (h.trans (hm a))
    apply sum_congr rfl
    intro i _
    rw [sizeIx]
    rfl
  let pack (a : α) : {p : Colored 1 k // partWeight p=k} := ⟨v a,eq a⟩
  apply Nat.card_le_card_of_injective pack
  intro a b h
  apply hf
  funext i
  by_cases hm' : ∃ j, ix j=i
  · obtain ⟨j,rfl⟩ := hm'
    exact congrArg (fun p : {p : Colored 1 k // partWeight p=k} => (p.val (j,0)).val) h
  rw [missing a i hm',missing b i hm']

def tailColors {g m : ℕ} (p : Colored (g+1) m) : Colored g m :=
  fun i => p (i.1,i.2.succ)

def firstColor {g m : ℕ} (p : Colored (g+1) m) : Counts m :=
  fun i => (p (i,0)).val

theorem split_colors {g m : ℕ} (p : Colored (g+1) m) :
    partWeight p = mass (firstColor p)+partWeight (tailColors p) := by
  unfold partWeight mass
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  rfl

abbrev ColorClass {g m : ℕ} (z : Colored g m) :=
  {p : {p : Colored (g+1) m // partWeight p=m} // tailColors p.val=z}

theorem fiber_bound {g m : ℕ} (z : Colored g m) :
    Nat.card (ColorClass z) ≤ partitions 1 (m-partWeight z) := by
  apply bounded_head (m:=m) (Nat.sub_le m (partWeight z)) (fun p => firstColor p.val.val)
  · intro p
    have h := p.val.property
    rw [split_colors,p.property] at h
    exact Nat.eq_sub_of_add_eq h
  · intro p r h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    obtain ⟨j,l⟩ := i
    cases l using Fin.cases with
    | zero => exact Fin.ext (congrFun h j)
    | succ l => exact congrFun (p.property.trans r.property.symm) (j,l)

theorem total_weight (g m : ℕ) {x : ℝ} (hx : 0<x) (hx' : x<1) :
    (∑ z : Colored g m, x^partWeight z) ≤ eulerBox g m x := by
  let f := fun i : Fin m × Fin g => fun j : Fin (m+1) => (x^partSize i.1)^j.val
  have he (z : Colored g m) : x^partWeight z = ∏ i, f i (z i) := by
    simp only [f,← pow_mul,prod_pow_eq_pow_sum,partWeight]
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  apply prod_le_prod (fun i _ => sum_nonneg (fun j _ => by unfold f; positivity))
  intro i _
  unfold f
  rw [Fin.sum_univ_eq_sum_range (fun j => (x^partSize i.1)^j),← one_div,
    le_div_iff₀ (sub_pos.mpr (pow_lt_one₀ hx.le hx' (size_pos i.1).ne')),geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

theorem strip_color (g m : ℕ) {x A : ℝ} (hx : 0<x) (hx' : x<1) (ha : 0≤A)
    (hh : ∀ k : ℕ, (partitions 1 k:ℝ) * x^k ≤ A) :
    (partitions (g+1) m:ℝ)*x^m ≤ A * eulerBox g m x := by
  classical
  let Q := {p : Colored (g+1) m // partWeight p=m}
  let f (p : Q) := tailColors p.val
  have he : (partitions (g+1) m:ℝ)*x^m = ∑ p : Q, x^m := by
    simp [Q,partitions,Nat.card_eq_fintype_card]
  rw [he,← Fintype.sum_fiberwise f]
  apply le_trans _ (mul_le_mul_of_nonneg_left (total_weight g m hx hx') ha)
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  by_cases h : Nonempty (ColorClass z)
  · obtain ⟨p⟩ := h
    have hp := p.val.property
    rw [split_colors,p.property] at hp
    have hle : partWeight z ≤ m := by omega
    have hc : (Fintype.card {p : Q // f p=z}:ℝ) ≤ (partitions 1 (m-partWeight z):ℝ) := by
      rw [← Nat.card_eq_fintype_card]
      exact_mod_cast fiber_bound z
    rw [sum_const,card_univ,nsmul_eq_mul]
    calc
      _ ≤ (partitions 1 (m-partWeight z):ℝ)*x^m := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (partitions 1 (m-partWeight z):ℝ)*x^(m-partWeight z)*x^partWeight z := by
        rw [mul_assoc,← pow_add,Nat.sub_add_cancel hle]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hh _) (by positivity)
  · haveI : IsEmpty {p : Q // f p=z} := not_nonempty_iff.mp h
    rw [Fintype.sum_empty]
    positivity

end
end A002956.Euler
