import A002956.IndividualSeparation

/-! A sparse Laurent sum with distinct absolute exponents has no cancellation
at a transcendental parameter. We keep the constant term on the positive side. -/
namespace A002956.Power.Specialize
open Finset
noncomputable section

private theorem endpoint {t : ℝ} (ht : Transcendental ℚ t)
    {s : Finset ℕ} {a b : ℕ → ℝ} {e : ℕ → ℕ} {i : ℕ}
    (ha : ∀ j, Rel t (a j) (a j)) (hb : ∀ j, Rel t (b j) (b j))
    (hi : i ∈ s) (hmax : ∀ j ∈ s, j ≠ i → e j < e i)
    (h0 : e i = 0 → b i = 0)
    (hz : (∑ j ∈ s, (a j*(t⁻¹)^e j + b j*t^e j)) = 0) : a i = 0 := by
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hh : Rel t ((∑ j ∈ s, (a j*(t⁻¹)^e j + b j*t^e j))*t^e i) (a i) := by
    rw [sum_mul]
    have heq : (∑ j ∈ s, if j=i then a i else 0) = a i := by simp [hi]
    refine heq ▸ ?_
    apply Rel.sum_on
    intro j hj
    have hle : e j ≤ e i := by
      by_cases h : j=i
      · rw [h]
      · exact (hmax j hj h).le
    have he : (t⁻¹)^e j*t^e i = t^(e i-e j) := by
      rw [inv_pow,mul_comm,← pow_sub₀ _ ht0 hle]
    rw [add_mul,mul_assoc,mul_assoc (b j),he,← pow_add]
    have h := ((ha j).mul ((Rel.param t).pow (e i-e j))).add
      ((hb j).mul ((Rel.param t).pow (e j+e i)))
    by_cases hji : j=i
    · subst j
      by_cases hp : e i = 0
      · simpa [hp,h0 hp] using h
      · simpa [zero_pow (show e i + e i ≠ 0 by omega)] using h
    · have hlt := hmax j hj hji
      simpa [hji,zero_pow (show e i-e j ≠ 0 by omega),
        zero_pow (show e j+e i ≠ 0 by omega)] using h
  refine Classical.byContradiction fun hn => ?_
  exact hh.ne ht hn (by rw [hz,zero_mul])

theorem laurent_eq_zero_iff {t : ℝ} (ht : Transcendental ℚ t) {s : Finset ℕ}
    {a b : ℕ → ℝ} {e : ℕ → ℕ}
    (ha : ∀ t j, Rel t (a j) (a j)) (hb : ∀ t j, Rel t (b j) (b j))
    (hi : Set.InjOn e ↑s) (h0 : ∀ i ∈ s, e i = 0 → b i = 0) :
    (∑ j ∈ s, (a j*t^e j + b j*(t⁻¹)^e j)) = 0 ↔
      ∀ j ∈ s, a j = 0 ∧ b j = 0 := by
  classical
  constructor
  · intro hz
    let u := s.filter fun j => ¬(a j = 0 ∧ b j = 0)
    by_contra! hc
    obtain ⟨j,hj,hne⟩ := hc
    have hu : u.Nonempty := ⟨j,mem_filter.mpr ⟨hj,by tauto⟩⟩
    obtain ⟨i,his,him⟩ := u.exists_max_image e hu
    have hsub : u ⊆ s := filter_subset _ _
    have hm (j) (hj : j ∈ u) (hn : j ≠ i) : e j < e i :=
      lt_of_le_of_ne (him j hj) (fun h => hn (hi (hsub hj) (hsub his) h))
    have hz' : (∑ j ∈ u, (a j*t^e j + b j*(t⁻¹)^e j)) = 0 := by
      refine Eq.trans ?_ hz
      apply sum_filter_of_ne
      intro j _ h
      rintro ⟨h₁,h₂⟩
      simp [h₁,h₂] at h
    have hti : Transcendental ℚ t⁻¹ := fun h => ht (by simpa using h.inv)
    have h₁ : a i = 0 := endpoint hti (ha _) (hb _) his hm (h0 _ (hsub his))
      (by simpa only [inv_inv] using hz')
    have h₂ : b i = 0 := endpoint ht (hb _) (ha _) his hm (fun _ => h₁)
      (by simpa only [add_comm] using hz')
    exact (mem_filter.mp his).2 ⟨h₁,h₂⟩
  · intro h
    exact sum_eq_zero fun j hj => by simp [(h j hj).1,(h j hj).2]

end
end A002956.Power.Specialize
