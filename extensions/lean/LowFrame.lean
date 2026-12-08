import FullTail
import SieveFrame
import SieveGeometric

namespace A002956.ColorSieve
open LiftedParts GeometricSieve Finset Balance
noncomputable section

private theorem rectangle {α β ι : Type*} [Fintype α] [Finite β] [Fintype ι]
    (p : α → β) (v : α → ι → ℕ) (w : ι → ℕ) (hw : ∀ i, 0<w i)
    (hi : ∀ x y, p x = p y → v x = v y → x=y)
    {r : ℝ} (hr : 0<r) (hu : r<1) :
    (∑ x, r^(∑ i, w i*v x i)) ≤ (Nat.card β:ℝ)*∏ i, (1-r^w i)⁻¹ := by
  classical
  letI := Fintype.ofFinite β
  let B := (univ : Finset (α × ι)).sup (fun t => v t.1 t.2) + 1
  let enc (x : α) : β × (ι → Fin B) := (p x, fun i =>
    ⟨v x i, Nat.lt_succ_of_le (le_sup (f:=fun t : α × ι => v t.1 t.2) (mem_univ (x,i)))⟩)
  have inj : Function.Injective enc := by
    intro x y h
    apply hi x y (congrArg Prod.fst h)
    exact funext fun i => congrArg (fun z => (z.2 i).val) h
  let F (z : β × (ι → Fin B)) := ∏ i, (r^w i)^(z.2 i).val
  have he (x : α) : r^(∑ i, w i*v x i) = F (enc x) := by
    simp only [F,enc,←pow_mul,prod_pow_eq_pow_sum]
  simp_rw [he]
  rw [← sum_image inj.injOn]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => ?_)).trans ?_
  · unfold F; positivity
  rw [Fintype.sum_prod_type]
  unfold F
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Fintype.prod_sum (fun i : ι => fun k : Fin B => (r^w i)^k.val)]
  exact prod_le_prod (fun i _ => by positivity) (fun i _ =>
    geom_le (by positivity) (pow_lt_one₀ hr.le hu (hw i).ne') _)

theorem low_sum {g q b : ℕ} [Fintype (Balance.Pool g b q)] (hg : 0<g) (room : 2*b<q)
    {r : ℝ} (hr : 0<r) (hu : r<1) :
    (∑ l ∈ (Finset.univ : Finset (Balance.Pool g b q)).image (fun v => frame q b v.val), r^(pm q l))
      ≤ (Nat.card (LiftedParts.Profile g b):ℝ) *
        ∏ i : {i : Fin (g*q) // ¬ High q b i}, (1-r^(LiftedParts.size q i.val))⁻¹ := by
  classical
  let S := (univ : Finset (Pool g b q)).image (fun v => frame q b v.val)
  have pick (x : S) : ∃ v : Pool g b q, frame q b v.val = x.val := by
    obtain ⟨v,_,h⟩ := mem_image.mp x.property
    exact ⟨v,h⟩
  choose f hf using pick
  let I := {i : Fin (g*q) // ¬ High q b i}
  let p (x : S) := poolProfile hg room (f x)
  let v (x : S) (i : I) := positive q x.val i.val
  have hi (x y : S) (he : p x = p y) (hv : v x = v y) : x=y := by
    have hh := poolProfile_rest hg room (v:=f x) (w:=f y) he
    apply Subtype.ext
    funext i
    by_cases h : High q b i
    · rw [← hf x,← hf y]
      simp [frame,h]
    by_cases ha : 0 < rep q i.val
    · simpa [v,positive,ha] using congrFun hv (⟨i,h⟩ : I)
    · rw [← hf x,← hf y]
      simpa [frame,h,rest,ha] using congrFun hh i
  have hm (x : S) : pm q x.val = ∑ i : I, size q i.val * v x i := by
    unfold pm Packets.mass
    rw [← Fintype.sum_subtype_add_sum_subtype (High q b)]
    have hz : (∑ i : {i : Fin (g*q) // High q b i}, size q i.val * positive q x.val i.val) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [←hf x]
      simp [positive,frame,i.property]
    rw [hz,zero_add]
  rw [← sum_coe_sort S (fun l => r^pm q l)]
  simp_rw [hm]
  exact rectangle p v (fun i => size q i.val) (fun i => (size_bounds (by omega) i.val).1) hi hr hu
end
end A002956.ColorSieve
