import A002956.LowOmission
import A002956.LowScale

namespace A002956.Low
open Real Descent Elementary LiftedParts Majorant Euler Finset
noncomputable section
variable {n g q b : ℕ}

theorem q_log (h : (1000000:ℝ) ≤ log n) (eq : n=g*q) (hg : 0<g) (hi : g≤41600000) :
    (900000:ℝ) ≤ log q := by
  have hn := (log_pos_iff (Nat.cast_nonneg n)).mp (show 0 < log (n:ℝ) by linarith)
  have hp : (0:ℝ)<q := by
    have : 0<n := Nat.cast_pos.mp (lt_trans zero_lt_one hn)
    exact_mod_cast Nat.pos_of_mul_pos_left (eq ▸ this : 0<g*q)
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have hu : log (g:ℝ) ≤ 100 := by
    rw [log_le_iff_le_exp gp]
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2)
      (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) 100
    rw [←exp_nat_mul] at h2
    norm_num at h2
    linarith [show (g:ℝ) ≤ 41600000 by exact_mod_cast hi]
  rw [eq,Nat.cast_mul,log_mul gp.ne' hp.ne'] at h
  linarith

theorem low_price (hg : 0<g) (b : ℕ) : price g b ≤ exp (10*((g:ℝ)+b)) := by
  have hk : (Nat.card (KernelCode g):ℝ) ≤ (4:ℝ)^g := by exact_mod_cast kernel_card g
  apply (mul_le_mul hk (coefficient_simple hg b) (by positivity) (by positivity)).trans
  have he : (4:ℝ)^g = exp (g*log 4) := by rw [exp_nat_mul,exp_log (by norm_num)]
  rw [he,Z,← exp_add,exp_le_exp]
  have hs : √(↑(g*b):ℝ) ≤ (g:ℝ)+b := sqrt_le_iff.mpr ⟨by positivity,by
    push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) g]⟩
  linarith [mul_le_mul Explicit.constants.2 hs (sqrt_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)) (Nat.cast_nonneg g),
    Nat.cast_nonneg (α:=ℝ) g,Nat.cast_nonneg (α:=ℝ) b]

private theorem pay (hg : 0<g) (drop : 9≤quarterCost g b)
    (hq : (900000:ℝ)≤log q) :
    price g b * exp (100*(b:ℝ)) * exp (10000*(g:ℝ)) ≤
      exp 110000 * (q:ℝ)^(((quarterCost g b:ℝ)-9)/4) := by
  have hp := (log_pos_iff (Nat.cast_nonneg q)).mp (show 0 < log (q:ℝ) by linarith)
  have ht : g+b ≤ quarterCost g b + 1 := by unfold quarterCost; split <;> omega
  have ht' : (g:ℝ)+b ≤ (quarterCost g b:ℝ)+1 := by exact_mod_cast ht
  have hd : (9:ℝ)≤quarterCost g b := by exact_mod_cast drop
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (low_price hg b)
    (exp_pos _).le) (exp_pos _).le).trans
  rw [rpow_def_of_pos (lt_trans zero_lt_one hp),←exp_add,←exp_add,←exp_add,exp_le_exp]
  linarith only [ht',hd,Nat.cast_nonneg (α:=ℝ) b,
    mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hd)]

theorem part (h : (1000000:ℝ)≤log n) (eq : n=g*q)
    (hg : 0<g) (hi : g≤41600000) (hb : b≤41600000) (drop : 9≤quarterCost g b) :
    (partBound g q b (marks q):ℝ) ≤ exp 110000 * Z n / (q:ℝ)^(13/4:ℝ) := by
  have hl := q_log h eq hg hi
  have hq := log_q (n:=q) (by linarith)
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  obtain ⟨hm,hs⟩ := arg_range hb hq
  have hu := uniform hq eq hg hi hm hs
  have hp : 0 ≤ price g b := by unfold price; positivity
  have h1 := (marked (g:=g) hb hq).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc (↑(partBound _ _ _ _):ℝ),
    ←rpow_add qp,←mul_assoc] at h1
  have hk := cost_eq hg b
  rw [show (depth b:ℝ)/2+((g:ℝ)+3)/4 =
      13/4+((quarterCost g b:ℝ)-9)/4 by unfold colorOrder at hk; linarith,
      rpow_add qp,←mul_assoc] at h1
  rw [le_div_iff₀ (by positivity)]
  have hh := h1.trans (mul_le_mul_of_nonneg_right (pay hg drop hl) (zpos n).le)
  rw [mul_right_comm (exp 110000)] at hh
  exact (mul_le_mul_iff_of_pos_right (by positivity)).mp hh
end
end A002956.Low
