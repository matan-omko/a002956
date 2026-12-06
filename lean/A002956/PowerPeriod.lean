import A002956.Leading
import Mathlib.Algebra.Ring.Periodic

namespace A002956.Power
noncomputable section

/-- The totient quotient on multiples of g. Its continuation at zero
agrees with every positive multiple of g². -/
def w (g n : ℕ) : ℝ :=
  if n=0 then 1/(g:ℝ) else if g ∣ n then ((n/g).totient:ℝ) / n.totient else 0

theorem w_pos_arg (g : ℕ) {n : ℕ} (hn : 0<n) :
    w g n = if g ∣ n then ((n/g).totient:ℝ) / n.totient else 0 := by
  rw [w,if_neg hn.ne']

theorem w_nonneg (g n : ℕ) : 0 ≤ w g n := by
  unfold w; split_ifs <;> positivity

theorem w_le (g n : ℕ) : |w g n| ≤ 1 := by
  rw [abs_of_nonneg (w_nonneg _ _),w]
  by_cases hg : g=0
  · subst g; simp
  have gp := Nat.pos_of_ne_zero hg
  split
  · exact (div_le_one (by positivity : 0<(g:ℝ))).mpr (by exact_mod_cast gp)
  · next hn =>
    split
    · next h =>
      have ht := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
      apply (div_le_one (by exact_mod_cast ht : 0<(n.totient:ℝ))).mpr
      exact_mod_cast Nat.le_of_dvd ht (Nat.totient_dvd_of_dvd (Nat.div_dvd_of_dvd h))
    · exact zero_le_one

theorem w_mul {g : ℕ} (hg : 0<g) (q : ℕ) :
    w g (g*q) = ((g.gcd q).totient:ℝ) / ((g.totient:ℝ)*g.gcd q) := by
  have ht : (0:ℝ)<g.totient := by exact_mod_cast Nat.totient_pos.mpr hg
  by_cases hq : q=0
  · subst q
    simp only [w,mul_zero,if_true,Nat.gcd_zero_right]
    field_simp
  have hn := Nat.mul_pos hg (Nat.pos_of_ne_zero hq)
  have hd : 0<g.gcd q := Nat.gcd_pos_of_pos_left q hg
  have hp : (0:ℝ)<(g*q).totient := by exact_mod_cast Nat.totient_pos.mpr hn
  rw [w_pos_arg g hn,if_pos (dvd_mul_right g q),Nat.mul_div_cancel_left _ hg,
    div_eq_div_iff hp.ne' (by positivity)]
  rw [← mul_assoc,mul_comm (q.totient:ℝ)]
  exact_mod_cast (Nat.totient_gcd_mul_totient_mul g q).symm

theorem w_of_not_dvd {g n : ℕ} (h : ¬g∣n) : w g n = 0 := by
  have hn : n≠0 := fun e => h (e ▸ dvd_zero _)
  rw [w,if_neg hn,if_neg h]

theorem w_periodic {g : ℕ} (hg : 0<g) : Function.Periodic (w g) (g^2) := by
  intro n
  rw [sq]
  by_cases h : g∣n
  · obtain ⟨q,rfl⟩ := h
    rw [← mul_add,w_mul hg,w_mul hg,Nat.gcd_add_self_right]
  · rw [w_of_not_dvd h,w_of_not_dvd (fun hd => h
      ((Nat.dvd_add_left (dvd_mul_right g g)).mp hd))]

theorem w_periodic_of_dvd {g p : ℕ} (hg : 0<g) (hp : g^2∣p) :
    Function.Periodic (w g) p := by
  obtain ⟨k,rfl⟩ := hp
  rw [mul_comm]
  exact (w_periodic hg).nat_mul k

end
end A002956.Power

namespace A002956.Power
open Finset

theorem w_one (n : ℕ) : w 1 n = 1 := by
  by_cases hn : n=0
  · simp [w,hn]
  have ht : (0:ℝ)<n.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [w_pos_arg 1 (Nat.pos_of_ne_zero hn),if_pos (one_dvd _),Nat.div_one,div_self ht.ne']

theorem w_diag {g : ℕ} (hg : 0<g) : w g g = 1/(g.totient:ℝ) := by
  rw [w_pos_arg g hg,if_pos dvd_rfl,Nat.div_self hg,Nat.totient_one,Nat.cast_one]

/-- Testing the first k positive arguments already suffices to recover every
coefficient, since the evaluation matrix is triangular with positive diagonal. -/
theorem independent_on {k : ℕ} (u : ℕ → ℝ)
    (h : ∀ n ∈ Icc 1 k, (∑ g ∈ Icc 1 k, u g * w g n) = 0)
    {g : ℕ} (hg : g ∈ Icc 1 k) : u g = 0 := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    have gp : 0<g := (mem_Icc.mp hg).1
    have he := h g hg
    rw [sum_eq_single_of_mem g hg] at he
    · have ht : (0:ℝ)<g.totient := by exact_mod_cast Nat.totient_pos.mpr gp
      rw [w_diag gp] at he
      exact (mul_eq_zero.mp he).resolve_right (by positivity)
    · intro a ha hn
      by_cases hd : a ∣ g
      · rw [ih a (lt_of_le_of_ne (Nat.le_of_dvd gp hd) hn) ha,zero_mul]
      · rw [w_of_not_dvd hd,mul_zero]

theorem independent {k : ℕ} (u : ℕ → ℝ)
    (h : ∀ n : ℕ, 0<n → (∑ g ∈ Icc 1 k, u g * w g n) = 0)
    {g : ℕ} (hg : g ∈ Icc 1 k) : u g = 0 :=
  independent_on u (fun n hn => h n (mem_Icc.mp hn).1) hg

end A002956.Power
