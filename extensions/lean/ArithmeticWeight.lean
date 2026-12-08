import Dictionary
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The totient divisor dictionary

The weight identities are adapted from Matan Sokolovsky's A002956
formalization (PowerPeriod, PowerArithmetic, WeightNorm and Progression).
This module has no dependence on the counting theorem. -/
namespace Minimax.Arithmetic
open Finset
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

theorem w_one (n : ℕ) : w 1 n = 1 := by
  by_cases hn : n=0
  · simp [w,hn]
  have ht : (0:ℝ)<n.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [w_pos_arg 1 (Nat.pos_of_ne_zero hn),if_pos (one_dvd _),Nat.div_one,div_self ht.ne']

theorem w_diag {g : ℕ} (hg : 0<g) : w g g = 1/(g.totient:ℝ) := by
  rw [w_pos_arg g hg,if_pos dvd_rfl,Nat.div_self hg,Nat.totient_one,Nat.cast_one]

def stepFactor (p : ℕ) : ℝ := 1-(p:ℝ)⁻¹

theorem w_factors {g : ℕ} (hg : 0<g) (q : ℕ) :
    w g (g*q) = (∏ p ∈ (g.gcd q).primeFactors, stepFactor p) / (g.totient:ℝ) := by
  have hd : 0<g.gcd q := Nat.gcd_pos_of_pos_left q hg
  have ht : (0:ℝ)<g.totient := by exact_mod_cast Nat.totient_pos.mpr hg
  have he : ((g.gcd q).totient:ℝ) = (g.gcd q:ℝ) *
      ∏ p ∈ (g.gcd q).primeFactors, stepFactor p := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors (g.gcd q))
    simpa [stepFactor] using h
  rw [w_mul hg,he]
  field_simp
  ring

/-- The weight of a product of coprime indices factors pointwise. -/
theorem w_coprime_mul {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hc : g.Coprime h)
    (n : ℕ) : w (g*h) n = w g n * w h n := by
  by_cases hd : g*h ∣ n
  · obtain ⟨q,rfl⟩ := hd
    have h₁ : w g (g*h*q) = w g (g*(q*h)) := by congr 1; ring
    have h₂ : w h (g*h*q) = w h (h*(q*g)) := by congr 1; ring
    have hf : (g*h).gcd q = (g.gcd q)*(h.gcd q) := by
      rw [Nat.gcd_comm, hc.gcd_mul, Nat.gcd_comm q g, Nat.gcd_comm q h]
    have hcop := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left g q)
      (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left h q) hc)
    rw [h₁,h₂,w_mul (Nat.mul_pos hg hh),w_mul hg,w_mul hh,
      hc.symm.gcd_mul_right_cancel_right, hc.gcd_mul_right_cancel_right,
      hf, Nat.totient_mul hcop, Nat.totient_mul hc]
    push_cast
    rw [div_mul_div_comm]
    congr 1
    ring
  · rw [w_of_not_dvd hd]
    by_cases h₁ : g ∣ n
    · rw [w_of_not_dvd (show ¬h ∣ n from fun h₂ => hd (hc.mul_dvd_of_dvd_of_dvd h₁ h₂)), mul_zero]
    · rw [w_of_not_dvd h₁,zero_mul]

theorem w_ne_zero_iff_dvd {g : ℕ} (hg : 0<g) (n : ℕ) :
    w g n ≠ 0 ↔ g∣n := by
  constructor
  · exact fun h => by_contra (fun hh => h (w_of_not_dvd hh))
  · rintro ⟨q,rfl⟩
    have h₀ := Nat.gcd_pos_of_pos_left q hg
    have h₁ := Nat.totient_pos.mpr h₀
    have h₂ := Nat.totient_pos.mpr hg
    rw [w_mul hg]; positivity

end
end Minimax.Arithmetic
