import SignedTaylor
import ScaledWatson

/-! The Taylor coefficients of the elementary germ work for the exact
positive kernel at the same order and on the same disk. -/
namespace A002956.Power.Gevrey
open Elementary Real Finset Filter Asymptotics
noncomputable section
variable {g q t d L : ℕ} {s : ℝ}

private theorem exponential_budget (hL : 0 < L) :
    (18:ℝ)^L * 18^L + 2*18^L ≤ 972^L := by
  have h₁ : (18:ℝ)^L ≤ 324^L := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₂ : (3:ℝ) ≤ 3^L := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hL)
  rw [← mul_pow,show (18:ℝ)*18=324 by norm_num,show (972:ℝ)=3*324 by norm_num,mul_pow]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (324:ℝ)^L by positivity)]

theorem signed_error (hg : 0 < g) (hd : g+2*d ≤ L) (hs : |s| ≤ window g L)
    (hq : 0 < q) (ht : g ≤ t) (he : (t:ℝ)=q+s) (hx : 2*(1/√(q:ℝ)) ≤ radius g L)
    {P : ℝ} (hP : |prefactor g q * Deep.basis g d t - P| ≤
      2*(|lead g| *18^L)*((1/√(q:ℝ))/radius g L)^(d+1)) :
    |prefactor g q * PositiveStencil.bessel g 0 1 ((t:ℝ)-g/24) - P| ≤
      |lead g| *972^L*((1/√(q:ℝ))/radius g L)^(d+1) := by
  obtain ⟨hX,hm⟩ := signed_disk hg (by omega) hs hq ht he hx
  have hB := PositiveStencil.bessel_watson_scaled hg hq ht hd hX
  have h₀ : 0 ≤ prefactor g q := by unfold prefactor Descent.Z; positivity
  have h₁ : 0 ≤ ((1/√(q:ℝ))/radius g L)^(d+1) := by unfold radius; positivity
  apply (abs_sub_le _ (prefactor g q * Deep.basis g d t) _).trans
  rw [← mul_sub, abs_mul,abs_of_nonneg h₀]
  apply (add_le_add (mul_le_mul_of_nonneg_left hB h₀) hP).trans
  rw [← mul_assoc]
  apply (add_le_add (mul_le_mul_of_nonneg_right hm
    (mul_nonneg (by positivity : 0 ≤ (18:ℝ)^L) h₁)) le_rfl).trans
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exponential_budget (show 0 < L by omega)) (abs_nonneg (lead g))) h₁]

theorem signed_fit_basis {s : ℤ} {a : ℕ → ℝ} (hg : 0 < g) (hd : g+2*d ≤ L)
    (ht : ∀ q t : ℕ, 0 < q → g ≤ t → (t:ℝ) = q+(s:ℝ) → 2*(1/√(q:ℝ)) ≤ radius g L →
        |prefactor g q * Deep.basis g d t - ∑ i ∈ range (d+1), a i * (1/√(q:ℝ))^i| ≤
          2*(|lead g| * 18^L)*((1/√(q:ℝ))/radius g L)^(d+1)) :
    Fit (fun q : ℕ => prefactor g q * Deep.basis g d ((q:ℤ)+s).toNat) a d := by
  have hl : 0 < L := by omega
  have hr : 0 < radius g L := by unfold radius; positivity
  refine isBigO_iff.mpr ⟨2*(|lead g| * 18^L) / (radius g L)^(d+1), ?_⟩
  filter_upwards [parameter_limit.eventually (eventually_lt_nhds
    (show 0<radius g L/2 by linarith)),eventually_ge_atTop (g+s.natAbs)] with q hx hq
  have he : (((q:ℤ)+s).toNat:ℝ) = (q:ℝ)+(s:ℝ) := by
    rw [← Int.cast_natCast (R:=ℝ) ((q:ℤ)+s).toNat,Int.toNat_of_nonneg (by omega)]
    push_cast
    rfl
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
  refine (ht q _ (by omega) (by omega) he (by linarith)).trans_eq ?_
  rw [div_pow]
  ring

end
end A002956.Power.Gevrey
