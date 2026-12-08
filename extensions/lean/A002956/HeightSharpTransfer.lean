import A002956.CoefficientHeight
import Mathlib.Data.Complex.ExponentialBounds

/-! # Retaining the factorial and the individual caps in the transfer -/

namespace A002956.Deep
open Finset Transfer DeepProfile ProfileRow Real
noncomputable section

private theorem moment_factorial {s : ℤ} {j L : ℕ} (hj : 2*j ≤ L)
    (hs : |(s:ℝ)| ≤ (L:ℝ)^2) :
    |(newtonCoeff s j:ℝ)| ≤ ((2*(L:ℝ)+1)*(L/2))^j / j.factorial := by
  induction j with
  | zero => simp [newtonCoeff]
  | succ j ih =>
    rw [DeepNewton.next_binom]
    push_cast
    rw [abs_div,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ j+1 by positivity)]
    have hh : |(s:ℝ)-j| ≤ (2*(L:ℝ)+1)*(L/2) := by
      have hj' : 2*((j:ℝ)+1) ≤ L := by exact_mod_cast hj
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
      nlinarith [Nat.cast_nonneg (α:=ℝ) L]
    apply (div_le_div_of_nonneg_right
      (mul_le_mul (ih (by omega)) hh (abs_nonneg _) (by positivity)) (by positivity)).trans_eq
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem height_moment {s : ℤ} {j L : ℕ} (hj : 2*j ≤ L)
    (hs : |(s:ℝ)| ≤ (L:ℝ)^2) :
    |(newtonCoeff s j:ℝ)| ≤ (2*(L:ℝ)+1)^j * 2^L := by
  apply (moment_factorial hj hs).trans
  rw [mul_pow,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (pow_div_factorial_le_exp _ (by positivity) _).trans
  have h : exp (1/2) ≤ 2 := by
    have e : exp (1/2) * exp (1/2) = exp 1 := by rw [←exp_add]; norm_num
    nlinarith [exp_one_lt_d9]
  rw [show (L:ℝ)/2 = L * (1/2:ℝ) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) h _

theorem height_eval (z : ℤ) (j m : ℕ) (p : List ℤ) (hp : p.length ≤ m) :
    evalPoly (fun n => (newtonCoeff ((n:ℤ)+z) j:ℝ)) m p =
      (DeepNewton.coeff (descending ((m:ℤ)+z) p) j : ℝ) := by
  induction p generalizing m with
  | nil => simp [evalPoly, descending, DeepNewton.coeff]
  | cons a p ih =>
    cases m with
    | zero => simp at hp
    | succ m =>
      rw [evalPoly, descending, DeepNewton.coeff_cons, ih m (by simpa using hp),
        show (↑(m+1):ℤ)+z-1=(m:ℤ)+z by omega]
      push_cast
      rfl

theorem height_transfer {α σ : Type} (w cap : α → ℕ) (step : α → σ → σ)
    (score : σ → ℝ) {L j : ℕ} {D : ℝ} (hj : 2*j ≤ L)
    (hw : ∀ i, cap i * w i ≤ L) (P : σ → Prop)
    (hstep : ∀ i s, P s → P (step i s)) (hh : ∀ s, P s → |score s| ≤ D)
    (z : ℤ) (xs : List α) (s : σ) (m : ℕ) (hs : P s)
    (hx : ((m:ℤ)+z:ℤ) + (0:ℝ) ≤ (L:ℝ)^2 ∧
      (xs.length:ℝ)*L - (↑((m:ℤ)+z):ℝ) ≤ (L:ℝ)^2) :
    |evaluate w cap step score (fun n => (newtonCoeff ((n:ℤ)+z) j:ℝ)) xs s m| ≤
       (2*(L:ℝ)+1)^j * 2^L * D * (xs.map (fun i => (1:ℝ)+2*(cap i:ℝ))).prod := by
  induction xs generalizing s m with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, zero_mul, zero_sub, add_zero] at hx
    have ha : |(↑((m:ℤ)+z):ℝ)| ≤ (L:ℝ)^2 := abs_le.mpr ⟨by linarith [hx.2],hx.1⟩
    rw [evaluate, abs_mul, List.map_nil, List.prod_nil,mul_one]
    exact mul_le_mul (height_moment hj ha) (hh s hs) (abs_nonneg _) (by positivity)
  | cons i xs ih =>
    let R := (2*(L:ℝ)+1)^j * 2^L * D * (xs.map (fun i => (1:ℝ)+2*(cap i:ℝ))).prod
    simp only [add_zero, List.length_cons, Nat.cast_add, Nat.cast_one] at hx
    have h1 : ((m:ℤ)+z:ℤ) + (0:ℝ) ≤ (L:ℝ)^2 ∧
        (xs.length:ℝ)*L - (↑((m:ℤ)+z):ℝ) ≤ (L:ℝ)^2 := by
      rw [add_zero]; exact ⟨hx.1,by linarith [hx.2,Nat.cast_nonneg (α:=ℝ) L]⟩
    have hr : 0 ≤ R := (abs_nonneg _).trans (ih s m hs h1)
    have he (a : ℕ) (ha : a ≤ m) (ha' : a ≤ L) (s' : σ) (hs' : P s') :
        |evaluate w cap step score (fun n => (newtonCoeff ((n:ℤ)+z) j:ℝ)) xs s' (m-a)| ≤ R := by
      apply ih _ _ hs'
      have e : ((↑(m-a):ℤ)+z:ℤ) + (0:ℝ) = (↑((m:ℤ)+z):ℝ) - a := by
        rw [Int.natCast_sub ha]
        push_cast
        ring
      rw [add_zero] at e
      rw [add_zero,e]
      have hal : (a:ℝ) ≤ L := by exact_mod_cast ha'
      exact ⟨by linarith [hx.1,Nat.cast_nonneg (α:=ℝ) a],by linarith [hx.2]⟩
    have hf (k : ℕ) : P ((step i)^[k] s) := by
      induction k with
      | zero => exact hs
      | succ k ihk => rw [Function.iterate_succ_apply']; exact hstep i _ ihk
    rw [evaluate]
    refine (abs_add_le _ _).trans ((add_le_add (ih s m hs h1)
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (g:=fun _ => 2*R) ?_))).trans_eq ?_)
    · intro k hk
      split
      · next h =>
        have hk' : (k+1)*w i ≤ L :=
          (Nat.mul_le_mul_right _ (mem_range.mp hk)).trans (hw i)
        exact (abs_sub _ _).trans ((add_le_add (he _ h hk' _ (hf (k+1))) (he _ h hk' _ (hf k))).trans_eq
          (two_mul R).symm)
      · rw [abs_zero]; positivity
    · rw [sum_const,card_range,nsmul_eq_mul,List.map_cons,List.prod_cons]
      unfold R
      ring

end
end A002956.Deep
