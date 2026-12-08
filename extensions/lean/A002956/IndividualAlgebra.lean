import A002956.IndividualTaylor

/-! Distinct pole orders give linear independence over the real algebraic numbers. -/
namespace A002956.Power.Specialize
open Finset Elementary
noncomputable section

theorem Rel.pow {t a b : ℝ} (h : Rel t a b) (n : ℕ) : Rel t (a^n) (b^n) := by
  induction n with
  | zero => simpa using Rel.one t
  | succ i ih => simpa only [pow_succ] using ih.mul h

theorem Rel.sum_on {t : ℝ} {f g : ℕ → ℝ} (s : Finset ℕ)
    (h : ∀ i ∈ s, Rel t (f i) (g i)) : Rel t (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Rel.zero t
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-- The value has a Laurent representative with pole order exactly d. -/
def Pole (t : ℝ) (d : ℕ) (a : ℝ) : Prop :=
  ∃ b : ℝ, b ≠ 0 ∧ Rel t (a * t^d) b

theorem Pole.scale {t a c : ℝ} {d : ℕ} (h : Pole t d a)
    (hc : IsAlgebraic ℚ c) (hn : c ≠ 0) : Pole t d (a*c) := by
  obtain ⟨b,hb,he⟩ := h
  exact ⟨b*c,mul_ne_zero hb hn,by rw [mul_right_comm]; exact he.mul (Rel.alg _ hc)⟩

theorem Pole.sum_ne {t : ℝ} (ht : Transcendental ℚ t) {s : Finset ℕ} (hs : s.Nonempty)
    {f : ℕ → ℝ} {d : ℕ → ℕ} (hi : Set.InjOn d ↑s)
    (h : ∀ i ∈ s, Pole t (d i) (f i)) : (∑ i ∈ s, f i) ≠ 0 := by
  obtain ⟨i,his,him⟩ := s.exists_max_image d hs
  obtain ⟨b,hb,he⟩ := h i his
  have hm : Rel t ((∑ j ∈ s, f j)*t^(d i)) b := by
    rw [sum_mul]
    have heq : (∑ j ∈ s, if j=i then b else 0) = b := by simp [his]
    refine heq ▸ ?_
    apply Rel.sum_on
    intro j hj
    by_cases hji : j=i
    · subst j; simpa using he
    have hlt : d j < d i := lt_of_le_of_ne (him j hj) (fun e => hji (hi hj his e))
    obtain ⟨c,_,hc⟩ := h j hj
    have hh := hc.mul ((Rel.param t).pow (d i-d j))
    rw [zero_pow (by omega : d i-d j ≠ 0),mul_zero,mul_assoc,←pow_add,
      Nat.add_sub_of_le hlt.le] at hh
    simpa [hji] using hh
  intro h0
  exact hm.ne ht hb (by rw [h0,zero_mul])

theorem sqrt_alg {x : ℝ} (ha : IsAlgebraic ℚ x) (hx : 0 ≤ x) :
    IsAlgebraic ℚ (Real.sqrt x) :=
  IsAlgebraic.of_pow (by decide : 0 < 2) (by rw [Real.sq_sqrt hx]; exact ha)

private theorem quarter_alg {x : ℝ} (ha : IsAlgebraic ℚ x) (hx : 0 ≤ x) (n : ℕ) :
    IsAlgebraic ℚ (x ^ ((n:ℝ)/4)) := by
  apply IsAlgebraic.of_pow (by decide : 0 < 4)
  rw [← Real.rpow_mul_natCast hx,show (n:ℝ)/4 * (↑(4:ℕ):ℝ) = n by norm_num,
    Real.rpow_natCast]
  exact ha.pow n

theorem factor_alg (g : ℕ) : IsAlgebraic ℚ (factor g) := by
  have hk : IsAlgebraic ℚ Leading.K := by
    rw [Leading.K,one_div]
    exact ((show IsAlgebraic ℚ (4:ℝ) by simpa using (isAlgebraic_nat (R:=ℚ) (A:=ℝ) 4)).mul
      (sqrt_alg (by simpa using (isAlgebraic_nat (R:=ℚ) (A:=ℝ) 3)) (by norm_num))).inv
  rw [factor,div_eq_mul_inv,show colorOrder g+1 = (↑(g+3:ℕ):ℝ)/4 by
    unfold colorOrder; push_cast; ring]
  exact (quarter_alg (isAlgebraic_nat _) (by positivity) _).mul hk.inv

theorem amplitude_alg (g : ℕ) : IsAlgebraic ℚ (Leading.amplitude g) := by
  have hh : 2*Real.pi*H g = Real.pi^2*(Real.sqrt g/3) := by unfold H; ring
  have hlead : lead g = 2*(g:ℝ)^A g / Real.sqrt (Real.sqrt g/3) := by
    rw [lead,hh,Real.sqrt_mul (sq_nonneg Real.pi),Real.sqrt_sq Real.pi_pos.le]
    have hpi := Real.pi_ne_zero
    rw [show 2*Real.pi*(g:ℝ)^A g = Real.pi * (2*(g:ℝ)^A g) by ring,
      mul_div_mul_left _ _ hpi]
  have hn (n : ℕ) : IsAlgebraic ℚ (n:ℝ) := isAlgebraic_nat n
  have h2 : IsAlgebraic ℚ (2:ℝ) := by simpa using hn 2
  have h3 : IsAlgebraic ℚ (3:ℝ) := by simpa using hn 3
  have hs : IsAlgebraic ℚ (Real.sqrt g/3) := by
    rw [div_eq_mul_inv]; exact (sqrt_alg (hn g) (by positivity)).mul h3.inv
  rw [Leading.amplitude,hlead,div_eq_mul_inv,show A g = (↑(g+2:ℕ):ℝ)/4 by simp [A],
    show B g = (↑(g+3:ℕ):ℝ)/4 by unfold B colorOrder; push_cast; ring]
  exact ((h2.mul (quarter_alg (hn g) (by positivity) _)).mul
    (sqrt_alg hs (by positivity)).inv).mul
      (quarter_alg (by simpa using (isAlgebraic_rat ℚ (A:=ℝ) (1/24))) (by norm_num) _)

theorem lam_ratio_alg (g : ℕ) : IsAlgebraic ℚ (lam g / Real.pi) := by
  have hpi := Real.pi_ne_zero
  have he : lam g / Real.pi = Real.sqrt g * Real.sqrt 24 * (1/6) := by
    unfold lam H; field_simp; ring
  rw [he]
  exact ((sqrt_alg (isAlgebraic_nat _) (by positivity)).mul
    (sqrt_alg (by simpa using (isAlgebraic_nat (R:=ℚ) (A:=ℝ) 24)) (by norm_num))).mul
      (by simpa using (isAlgebraic_rat ℚ (A:=ℝ) (1/6)))

end
end A002956.Power.Specialize
