import A002956.AllColorsParity
import A002956.AllColorsTerms

namespace A002956.AllColors
open Elementary Filter Topology Asymptotics
noncomputable section

/-- All fixed positive numbers of colors and arbitrary finite truncation
depth, with an explicit finite product for each term. -/
theorem explicit_estimate {g : ℕ} (hg : 0<g) (d : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ m : ℕ in atTop,
      |partitionPart g m - Polar.scale g m * expansion g d (X g m)| ≤
        C * partitionPart g m / (m:ℝ)^(((d:ℝ)+1)/2) := by
  simpa only [expansion,Watson.series_formula] using partition_estimate hg d

theorem explicit_next {g : ℕ} (hg : 0<g) (d : ℕ) :
    Tendsto (fun m : ℕ => (X g m)^(d+1) *
      (partitionPart g m / Polar.scale g m - expansion g d (X g m)))
      atTop (𝓝 (term g (d+1) 1)) := by
  simpa only [expansion,Watson.series_formula,Watson.coefficient_formula] using
    next_term_limit hg d

theorem coefficient_zero_iff (g h : ℕ) :
    Watson.coefficient g h = 0 ↔ Odd g ∧ (g+1)/2 < h := by
  rw [Watson.coefficient_formula,term_zero_iff]

/-- For odd g the same finite formula works to every algebraic order.
Its normalized error multiplied by any fixed power of m tends to zero. -/
theorem odd_normalized_decay {g : ℕ} (hg : Odd g) (k : ℕ) :
    Tendsto (fun m : ℕ => (m:ℝ)^k *
      (partitionPart g m / Polar.scale g m - expansion g ((g+1)/2) (X g m)))
      atTop (𝓝 0) := by
  have gp : 0<g := by obtain ⟨r,hr⟩ := hg; omega
  let d := (g+1)/2 + 2*k
  obtain ⟨C,hC,he⟩ := normalized_estimate gp d
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simp only [Function.comp_def]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    ((X_limit gp).const_div_atTop C)
  filter_upwards [he,eventually_ge_atTop g,(X_limit gp).eventually
    (eventually_ge_atTop (1:ℝ))] with m hm hgm hx
  have hx0 : 0 < X g m := by linarith
  have hpow : (m:ℝ)^k * X g m ≤ X g m^(d+1) := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg m),← pow_mul]
    calc
      _ ≤ X g m^(2*k) * X g m := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Polar.lower_x gp hgm) _) hx0.le
      _ ≤ _ := by
        rw [←pow_succ]
        exact pow_le_pow_right₀ hx (by unfold d; omega)
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(m:ℝ)^k),
    ← odd_stabilization hg (show (g+1)/2 ≤ d by unfold d; omega),
    show expansion g d = Watson.series g d from funext fun x => (Watson.series_formula g d x).symm]
  apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (m:ℝ)^k)).trans
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) hx0]
  exact (show (m:ℝ)^k * C * X g m = C * ((m:ℝ)^k * X g m) by ring).trans_le
    (mul_le_mul_of_nonneg_left hpow hC.le)

end
end A002956.AllColors
