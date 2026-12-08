import A002956.ColoredDiff
import A002956.Reduction

open Filter Asymptotics
namespace A002956.Differences
open LiftedParts
noncomputable section

def top (k t q : ℕ) := q+t+k+Nat.sqrt q*(k*(2*k+1))

theorem top_window (k t q : ℕ) (hq : 1≤q) :
    q ≤ top k t q ∧ (top k t q:ℝ) ≤ q +
      ((t:ℝ)+k+k*(2*k+1:ℝ))*Real.sqrt q := by
  have hs : (Nat.sqrt q:ℝ) ≤ Real.sqrt q :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' q)
  have h1 : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by exact_mod_cast hq)
  unfold top
  refine ⟨by omega,?_⟩
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ)≤(t:ℝ)+k by positivity),
    mul_le_mul_of_nonneg_right hs (show (0:ℝ)≤(k:ℝ)*(2*k+1) by positivity)]

/-- Uniform in q, for each fixed difference order and offset. -/
theorem local_diff {g : ℕ} (hg : 0<g) (win : WindowGrowth g) (k t : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ q : ℕ in atTop,
      |delta (partitionPart g) k (q-44+t)| * (q:ℝ)^(colorOrder g+(k:ℝ)/2) ≤
        C*partitionPart 1 (g*q) := by
  obtain ⟨D,hD,hb⟩ := win (top k t) _ (by positivity) (top_window k t)
  refine ⟨2^k*D,by positivity,?_⟩
  filter_upwards [hb,eventually_ge_atTop (2*k+45)] with q h hq
  have h0 : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hf := finite_bound (k:=k) (s:=q-44+t) (M:=Nat.sqrt q) (N:=top k t q)
    hg (by omega) (by unfold top; omega)
  have hs := (mul_le_mul_of_nonneg_left (sqrt_factor q k)
    (abs_nonneg (delta (partitionPart g) k (q-44+t)))).trans hf
  rw [Real.rpow_add h0,mul_comm ((q:ℝ)^colorOrder g),← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (q:ℝ)^colorOrder g)).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem diff_rate {g : ℕ} (hg : g∈rows) (win : WindowGrowth g) (s : ℤ) :
    diffAt g s =O[atTop] remainderScale := by
  have rangeG := Finset.mem_Icc.mp hg
  have gp : 0<g := rangeG.1
  have rg : (0:ℝ)<g := by exact_mod_cast gp
  obtain ⟨C,hC,hb⟩ := local_diff gp win (degree g+1) (44+s).toNat
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  apply isBigO_iff.mpr
  refine ⟨(g:ℝ)^(9/4:ℝ)*C, eventually_atTop.mpr ⟨g*(N+1),?_⟩⟩
  intro n hn
  by_cases hd : g∣n
  · obtain ⟨q,rfl⟩ := hd
    have hh := Nat.le_of_mul_le_mul_left hn gp
    have hq : 0<q := by omega
    have rq : (1:ℝ)≤q := by exact_mod_cast hq
    have qp : (0:ℝ)<q := by exact_mod_cast hq
    have hc : (9/4:ℝ) ≤ colorOrder g + ((degree g+1:ℕ):ℝ)/2 := by
      simpa [omittedOrder] using order_sum rangeG.1 rangeG.2
    have h := hN q (by omega)
    have hp := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le rq hc)
      (abs_nonneg _)).trans h
    have tg : (q.totient:ℝ)/g ≤ (g*q).totient := by
      apply (div_le_self (by positivity) (by exact_mod_cast gp : (1:ℝ)≤g)).trans
      exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos gp hq))
        (Nat.totient_dvd_of_dvd (dvd_mul_left q g))
    have hpos : 0 ≤ remainderScale (g*q) := by unfold remainderScale scale rate; positivity
    have hpos' : 0 ≤ partitionPart 1 (g*q) := by unfold partitionPart; positivity
    have compare := mul_le_mul tg hp (by positivity) (by positivity)
    simp only [diffAt,if_pos (dvd_mul_right g q),Nat.mul_div_cancel_left _ gp,
      Real.norm_eq_abs,abs_of_nonneg hpos,abs_mul,abs_of_nonneg
      (by positivity : (0:ℝ)≤(q.totient:ℝ)/g)]
    unfold remainderScale scale rate
    rw [← mul_div_assoc,mul_one,← mul_div_assoc,le_div_iff₀ (by positivity)]
    rw [Nat.cast_mul,Real.mul_rpow rg.le qp.le]
    unfold partitionPart at compare ⊢
    convert mul_le_mul_of_nonneg_left compare (by positivity : (0:ℝ) ≤ (g:ℝ)^(9/4:ℝ)) using 1 <;> ring
  · simp only [diffAt,if_neg hd,norm_zero]
    positivity

theorem tail_rate {g : ℕ} (hg : g∈rows) (win : WindowGrowth g) :
    tailRow g =O[atTop] remainderScale :=
  tail_of_differences g (fun t _ => diff_rate hg win t.1)

theorem tail_of_growth {c : ℝ} (growth : Growth c) (g : ℕ) (hg : g∈rows) :
    tailRow g =O[atTop] remainderScale :=
  tail_rate hg (window_of_bounds growth.nonneg (Finset.mem_Icc.mp hg).1 growth.lower
    (growth.upper g (Finset.mem_Icc.mp hg).1))

end
end A002956.Differences
