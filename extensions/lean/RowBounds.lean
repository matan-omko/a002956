import RowPoint
import CostUniform

/-! # Sharp worst-case bounds as consequences of the arithmetic law
The upper bound sums the nonnegative rows. The lower bound keeps a
single divisor throughout a fixed central band. -/
noncomputable section
namespace A002956.ArithmeticLaw
open Filter Real Finset PolarEnvelope.Balanced

private theorem round_band {u v G δ : ℝ} {n g : ℕ}
    (hu : 0 < u) (hs : u*v = √(n:ℝ))
    (hd : 0 < δ) (hG : G / √pole ≤ u) (hδ : 3*√pole / δ ≤ v) (hv : 3*√pole ≤ v)
    (hg : √pole * u ≤ (g:ℝ)) (hgu : (g:ℝ) ≤ 3*√pole*u) :
    (g:ℝ) ≤ √(n:ℝ) ∧ G ≤ (g:ℝ) ∧ (g:ℝ) ≤ δ * √(n:ℝ) := by
  have h0 := sqrt_pos.mpr pole_pos
  refine ⟨hgu.trans ?_, ((div_le_iff₀' h0).mp hG).trans hg, hgu.trans ?_⟩
  · rw [← hs, mul_comm u v]
    exact mul_le_mul_of_nonneg_right hv hu.le
  · rw [← hs, mul_comm u v, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hd).mp hδ) hu.le

private theorem rowUpper {K L G δ b u v : ℝ} {n g : ℕ} {t : ℝ}
    (hn : 0 < n) (hg : g ∈ small n)
    (hh : δ * exp (8*K) ≤ 1) (hG : 4*K ≤ pole * G)
    (hv : 1 < v) (hL : 0 < L) (hs : u*v = √(n:ℝ)) (hbu : √pole ≤ b*u)
    (hu : 0 < u)
    (bound : 4*K ≤ pole*g → 8*K ≤ log (√(n:ℝ)/g) →
      √pole*v - L*u ≤ cost n g - K*uncertainty n g)
    (mid : G ≤ (g:ℝ) ∧ (g:ℝ) ≤ δ * √(n:ℝ) →
      t ≤ exp (-cost n g + K * uncertainty n g))
    (edge : (g:ℝ) < G ∨ δ * √(n:ℝ) < g → t ≤ exp (-b * √(n:ℝ))) :
    t ≤ exp (-(√pole*v) + L*u) := by
  by_cases hi : G ≤ (g:ℝ) ∧ (g:ℝ) ≤ δ * √(n:ℝ)
  · have hp : 0 < (g:ℝ) := by exact_mod_cast small_pos hg
    have hb : 8*K ≤ log (√(n:ℝ) / g) := by
      apply (Real.le_log_iff_exp_le (by positivity)).mpr
      apply (le_div_iff₀ hp).mpr
      calc
        _ ≤ exp (8*K) * (δ * √(n:ℝ)) := mul_le_mul_of_nonneg_left hi.2 (exp_pos _).le
        _ = (δ * exp (8*K)) * √(n:ℝ) := by ring
        _ ≤ √(n:ℝ) := mul_le_of_le_one_left (sqrt_nonneg _) hh
    have hcost := bound (hG.trans (mul_le_mul_of_nonneg_left hi.1 pole_pos.le)) hb
    exact (mid hi).trans (exp_le_exp.mpr (by linarith only [hcost]))
  · have he : (g:ℝ) < G ∨ δ * √(n:ℝ) < g := by
      simpa only [not_and_or, not_le] using hi
    apply (edge he).trans
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hbu (zero_le_one.trans hv.le)
    rw [mul_assoc, hs] at h
    linarith only [h, mul_pos hL hu]

private theorem reduce_sum {u v L : ℝ} {n : ℕ} {a : ℕ → ℝ}
    (hn : 0 < n) (hnlog : log (n:ℝ) ≤ 4*u)
    (hh : ∀ g ∈ small n, a g ≤ exp (-(√pole*v) + L*u)) :
    ∑ g ∈ small n, a g ≤ exp (-(√pole*v) + (L+4)*u) := by
  have hcard : (small n).card ≤ n :=
    (Finset.card_filter_le _ _).trans (Nat.card_divisors_le_self _)
  have h := sum_le_card_nsmul (small n) a _ hh
  rw [nsmul_eq_mul] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_right (show ((small n).card:ℝ) ≤ n by exact_mod_cast hcard)
    (exp_pos _).le).trans
  rw [← exp_log (by positivity : (0:ℝ) < n), ← exp_add]
  exact exp_le_exp.mpr (by linarith only [hnlog])

set_option maxHeartbeats 600000 in
theorem RawRows.sharp {a : ℕ → ℕ → ℝ} {V : ℕ → ℝ}
    (h : RawRows a) (hv : Tendsto V atTop atTop)
    (hs : ∀ᶠ n : ℕ in atTop, U (V n)*V n=√(n:ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      (∀ᶠ n : ℕ in atTop, 0 ≤ secondary a n ∧
        secondary a n ≤ exp (-(√pole * V n) + K*U (V n))) ∧
      (∀ᶠ n : ℕ in atTop, ∀ g : ℕ, g ∣ n → √pole*U (V n) ≤ g →
        (g:ℝ) ≤ 3*√pole*U (V n) →
        exp (-PolarEnvelope.cost (√pole) n g - K*U (V n)) ≤ secondary a n) := by
  obtain ⟨K,G,δ,b,hK,_,hδ,hb,hδ',hG',rows⟩ := h
  obtain ⟨L,hL,hcost⟩ := uniform_cost hK
  let C := max (L+4) (bandConstant K)
  have hC : 0 < C := lt_of_lt_of_le (by linarith : 0 < L+4) (le_max_left _ _)
  have hu := U_infty.comp hv
  refine ⟨C,hC,?_,?_⟩
  · filter_upwards [rows,hs,eventually_gt_atTop 0,hv.eventually (eventually_gt_atTop 1),
      hv.eventually uniform_scale, hv.eventually hcost,
      hu.eventually (eventually_ge_atTop (√pole / b))] with n hrow hr hn hvn hscale hc hbu
    have ht := scale_identity hvn
    obtain ⟨hp,_,hl⟩ := hscale _ _ hr ht
    refine ⟨sum_nonneg (fun g hg => (hrow g hg).1),?_⟩
    have hpoint : ∀ g ∈ small n, a n g ≤ exp (-(√pole*V n) + L*U (V n)) := by
      intro g hg
      exact rowUpper (G:=G) (δ:=δ) (K:=K) (b:=b) hn hg hδ' hG' hvn hL hr
        ((div_le_iff₀' hb).mp hbu) hp (hc _ _ _ hr ht)
        (fun hi => ((hrow g hg).2.1 hi).2) (hrow g hg).2.2
    exact (reduce_sum hn hl hpoint).trans (exp_le_exp.mpr (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (show L+4 ≤ C from le_max_left _ _) hp.le)))
  · filter_upwards [rows,hs,eventually_gt_atTop 0,hv.eventually (eventually_gt_atTop 1),
      hv.eventually uniform_scale,hu.eventually (eventually_ge_atTop (G / √pole)),
      hv.eventually (eventually_ge_atTop (3*√pole / δ)),
      hv.eventually (eventually_ge_atTop (3*√pole))] with n hrow hr hn hvn hscale hgu hd h3
    intro g hg hlo hhi
    have ht := scale_identity hvn
    obtain ⟨hp,hlog,hl⟩ := hscale _ _ hr ht
    obtain ⟨hs',hmid⟩ := round_band hp hr hδ hgu hd h3 hlo hhi
    have hmem := (mem_small hn).mpr ⟨hg,hs'⟩
    apply le_trans _ (single_le_sum (f := a n) (fun i hi => (hrow i hi).1) hmem)
    apply le_trans _ (((hrow g hmem).2.1 hmid).1)
    apply exp_le_exp.mpr
    have hbnd := point_bound hn hp hr ht hlog hl hK hlo hhi
    have hmul := mul_le_mul_of_nonneg_right (show bandConstant K ≤ C from le_max_right _ _) hp.le
    linarith only [hbnd,hmul]

end A002956.ArithmeticLaw
