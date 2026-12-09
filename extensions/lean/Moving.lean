import Concentration
import TiltOpt

namespace Tilt
noncomputable section
open Real Filter
open scoped Topology
variable {x S : ℕ → ℝ} {m i N : ℕ} {u v a L : ℝ}

theorem Law.tail_le (_h : Law x S L) (N : ℕ) {B : ℝ} (hp : ∀ n, N ≤ n → mass x S m n ≤ B) :
    tail (mass x S m) N ≤ B := by
  refine csSup_le ⟨_,N,le_rfl,rfl⟩ ?_
  rintro _ ⟨n,hn,rfl⟩
  exact hp _ hn

theorem Law.to_tail (_h : Law x S L) (hb : BddAbove (Set.range (mass x S m)))
    {n : ℕ} (hn : N ≤ n) : mass x S m n ≤ tail (mass x S m) N := by
  refine le_csSup (hb.mono ?_) ⟨n,hn,rfl⟩
  rintro _ ⟨i,_,rfl⟩
  exact ⟨i,rfl⟩

theorem Law.tail_nn (h : Law x S L) (hb : BddAbove (Set.range (mass x S m))) (N : ℕ) :
    0 ≤ tail (mass x S m) N :=
  (h.nn m N).trans (h.to_tail hb le_rfl)

theorem Law.cap (h : Law x S L) (hm : 1 < m) (hi : m ≤ i)
    (hb : BddAbove (Set.range (mass x S i))) (hu : 0 < u) (hn : u ≤ scale m * x N) :
    scale m * tail (mass x S m) N ^ ((m:ℝ)⁻¹) ≤ peak x S m i * u ^ (1-(i:ℝ)/m) := by
  have hm' : 0 < m := by omega
  have h0 : 0 ≤ peak x S m i := (norm_nonneg hm i (h.nn i 0)).trans (h.le_peak hm hb 0)
  rw [← norm_self hm]
  refine norm_sup_le (T:={y | ∃ n, N ≤ n ∧ mass x S m n = y}) hm ⟨_,N,le_rfl,rfl⟩ (by positivity) ?_ ?_
  · rintro _ ⟨n,_,rfl⟩
    exact h.nn _ _
  rintro _ ⟨n,hn',rfl⟩
  have hle := hn.trans (mul_le_mul_of_nonneg_left (h.mono hn') (scale_pos hm).le)
  have cmp := h.compare hm hm' hb hu (.inr ⟨hi,hle⟩)
  rw [div_self (by positivity : (m:ℝ) ≠ 0)] at cmp
  exact cmp

theorem Law.raw_cap (h : Law x S L) (_hm : 0 < m) (hi : m ≤ i)
    (hb : BddAbove (Set.range (mass x S i))) (hu : 0 < u) (hn : u ≤ x N) :
    tail (mass x S m) N ≤ u ^ ((m:ℝ) - (i:ℝ)) * moment x S i := by
  apply h.tail_le
  intro n hn'
  have hu' := hn.trans (h.mono hn')
  have hx := hu.trans_le hu'
  calc
    _ = x n ^ ((m:ℝ)-(i:ℝ)) * mass x S i n := by
      rw [Real.rpow_sub hx,Real.rpow_natCast,Real.rpow_natCast,mass,mass,
        ← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_nonpos hu hu'
      (sub_nonpos.mpr (by exact_mod_cast hi))) (le_csSup hb ⟨n,rfl⟩) (h.nn i n) (by positivity)

theorem Law.uncap (h : Law x S L) {t : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun m => scale m * x (N m)) atTop (𝓝 t)) (ha : 1 < a)
    (ht : t < exp 1*a*L) (hv : exp 1*a*L < v) :
    ∀ᶠ m in atTop, peak x S m (k a m) * v ^ (1-(k a m:ℝ)/m) ≤
      scale m * tail (mass x S m) (N m) ^ ((m:ℝ)⁻¹) := by
  have hL := h.hL
  have ha' : 0 < a := by linarith
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt ht (by positivity : (0:ℝ) < exp 1*a*L))
  have hv' : 0 < v := (mul_pos (mul_pos (exp_pos 1) ha') hL).trans hv
  filter_upwards [h.focus ha' (lt_of_le_of_lt (le_max_right _ _) hu) hu' hv,
    eventually_gt_atTop 1,h.bounded,hN.eventually_lt_const (lt_of_le_of_lt (le_max_left _ _) hu)]
    with m hf hm hb hn
  have hm' : 0 < m := by omega
  have hmR : (m:ℝ) ≠ 0 := by positivity
  have hmk : m ≤ k a m := Nat.le_floor (by nlinarith [show (0:ℝ) ≤ m by positivity])
  let T := tail (mass x S m) (N m)
  have ht0 := h.tail_nn hb (N m)
  have hval : 0 ≤ norm m m T := norm_nonneg hm m ht0
  have hcmp := hf (norm m m T * v ^ ((k a m:ℝ)/m - 1)) (by positivity) (by
    intro n hc
    have hnn : N m ≤ n := by
      by_contra! hbad
      exact (not_le.mpr hc.1)
        ((mul_le_mul_of_nonneg_left (h.mono hbad.le) (scale_pos hm).le).trans hn.le)
    have hy : 0 < scale m * x n := ((le_max_right _ _).trans_lt hu).trans hc.1
    calc
      _ = height x S m m n * (scale m * x n) ^ ((k a m:ℝ)/m - 1) := by
        rw [h.height_eq hm,h.height_eq hm,div_self hmR,mul_assoc,← Real.rpow_add hy]
        ring_nf
      _ ≤ _ := mul_le_mul (norm_mono hm m (h.nn m n) (h.to_tail hb hnn))
        (Real.rpow_le_rpow hy.le hc.2.le (sub_nonneg.mpr ((one_le_div (by positivity)).mpr
          (by exact_mod_cast hmk)))) (by positivity) hval)
  refine (mul_le_mul_of_nonneg_right hcmp (by positivity : 0 ≤ v ^ (1-(k a m:ℝ)/m))).trans ?_
  rw [mul_assoc,← Real.rpow_add hv',sub_add_sub_cancel,sub_self,Real.rpow_zero,mul_one,norm_self hm]

theorem Law.moving (h : Law x S L) {t : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun m => scale m * x (N m)) atTop (𝓝 t)) :
    Tendsto (fun m : ℕ => scale m * tail (mass x S m) (N m) ^ ((m:ℝ)⁻¹))
      atTop (𝓝 (curve L t)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro r hr
    obtain ⟨a,v,ha,ht,hv,hr'⟩ := curve_lower h.hL hr
    have ha' : 0 < a := by linarith
    have hv' := lt_trans (mul_pos (mul_pos (exp_pos 1) ha') h.hL) hv
    exact ((h.peaks ha').mul (tilt_power ha' hv')).eventually_const_lt hr' |>.mp
      ((h.uncap hN ha ht hv).mono fun m hle hlt => hlt.trans_le hle)
  intro r hr
  by_cases ht : t ≤ exp 1 * L
  · rw [curve,if_pos ht] at hr
    filter_upwards [h.rate.eventually_lt_const hr,h.bounded,eventually_gt_atTop 1] with m he hb hm
    have ht' := h.tail_le (m:=m) (N m) (B:=moment x S m) (fun n _ => le_csSup hb ⟨n,rfl⟩)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (h.tail_nn hb _) ht' (by positivity)) (scale_pos hm).le) he
  rw [curve_eq h.hL (lt_of_not_ge ht)] at hr
  have he := mul_pos (exp_pos 1) h.hL
  have ht' := he.trans (lt_of_not_ge ht)
  let a := t / (exp 1 * L)
  have ha : 1 < a := (one_lt_div he).mpr (lt_of_not_ge ht)
  have ha' : 0 < a := by linarith
  have hlim := (h.peaks ha').mul (hN.rpow
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (k_ratio ha')) (Or.inl ht'.ne'))
  filter_upwards [hlim.eventually_lt_const hr,eventually_gt_atTop 1,
    (k_top ha').eventually h.bounded,hN.eventually_const_lt ht'] with m he' hm hb hp
  have hmk : m ≤ k a m := Nat.le_floor (by nlinarith [show (0:ℝ) ≤ m by positivity])
  exact (h.cap hm hmk hb hp le_rfl).trans_lt he'
end
end Tilt
