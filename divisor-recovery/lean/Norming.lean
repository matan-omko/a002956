import LinearDual
import ArithmeticInfo
import Mathlib.NumberTheory.Divisors

/-!
# Divisor boxes suffice for the uniform norm

Each input is represented, simultaneously for every dictionary row dividing m,
by a contractive linear functional supported on the divisors of m. In one prime
direction the only extra level is the tail, represented by the convex average
of the preceding levels. Coprime products tensor these representations.
-/

namespace Minimax.Dictionary
open Finset
noncomputable section

variable (D : Dictionary)

def boxBound (m : ℕ) (A : Form) : Prop :=
  ∀ (f : ℕ → ℝ) (C : ℝ), (∀ d, d ∣ m → |f d| ≤ C) → |A f| ≤ C

theorem box_congr {m : ℕ} {A : Form} (h : boxBound m A)
    {f g : ℕ → ℝ} (he : ∀ d, d ∣ m → f d = g d) : A f = A g := by
  have hz := h (f-g) 0 fun d hd => by simp [he d hd]
  rw [map_sub, abs_nonpos_iff, sub_eq_zero] at hz
  exact hz

/-- Each one-dimensional evaluation either lies in the box or agrees with
the convex average over the preceding levels. -/
private theorem prime_form {p e : ℕ} (hp : p.Prime) (_he : 0 < e) (n : ℕ) :
    ∃ L : ℕ → Form, (∀ x f C, (∀ i, i ∣ p^e → |f (i*x)| ≤ C) → |L x f| ≤ C) ∧
      ∀ x, ¬p ∣ x → ∀ b, 0 < b → ¬p ∣ b → ∀ j ≤ e,
        L x (D.w (p^j*b)) = D.w (p^j) n * D.w b x := by
  by_cases h : p^(e+1) ∣ n
  · refine ⟨fun x => D.below p x e, fun x f C hf =>
      (D.below_tight hp x e f C (fun i hi => hf _ (pow_dvd_pow p hi))).1,
      fun x hx b hb hpb j hj => ?_⟩
    rw [D.below_lower hp hx hb hpb e j hj, D.shift_weight hp hx hb hpb]
    by_cases hj0 : j = 0
    · simp [hj0,D.one]
    have hd := pow_dvd_pow p (Nat.succ_le_succ hj)
    rw [D.tail hp (by omega : 0 < j) hd,D.tail hp (by omega : 0 < j) (hd.trans h)]
  · refine ⟨fun x => LinearMap.proj (n.gcd (p^e) * x),
      fun x f C hf => hf _ (Nat.gcd_dvd_right _ _),fun x hx b hb hpb j hj => ?_⟩
    change D.w _ (n.gcd (p^e) * x) = _
    obtain ⟨k,hk,hg⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right n (p^e))
    rw [hg,D.shift_weight hp hx hb hpb,← hg]
    by_cases hj0 : j = 0
    · simp [hj0,D.one]
    congr 1
    rw [D.prime_eq_iff hp (by omega : 0 < j), Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
    exact ⟨and_iff_left (pow_dvd_pow _ hj),and_iff_left_of_imp fun hd =>
      pow_dvd_pow _ (by by_contra! h'; exact h ((pow_dvd_pow p (by omega)).trans hd))⟩

/-- Every evaluation has a simultaneous norm-one representation on a divisor box. -/
theorem divisor_form {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∃ L : Form, boxBound m L ∧ ∀ d, d ∣ m → L (D.w d) = D.w d n := by
  induction m using Nat.recOnPrimePow with
  | h0 => omega
  | h1 =>
    refine ⟨LinearMap.proj 1,fun f C h => h 1 dvd_rfl,fun d hd => ?_⟩
    change D.w d 1 = D.w d n
    simp [Nat.dvd_one.mp hd,D.one]
  | h a p e hp hpa he ih =>
    have ha := Nat.pos_of_ne_zero (show a ≠ 0 from fun h => hpa (h ▸ dvd_zero p))
    obtain ⟨B,sb,eb⟩ := ih ha
    obtain ⟨A,sa,ea⟩ := D.prime_form hp he n
    refine ⟨B.comp (LinearMap.pi A),fun f C h =>
      sb _ C (fun x hx => sa x f C (fun i hi => h _ (mul_dvd_mul hi hx))),fun d hd => ?_⟩
    obtain ⟨q,b,hq,hb,rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hq
    have bp := Nat.pos_of_dvd_of_pos hb ha
    have hpb : ¬p ∣ b := fun h => hpa (h.trans hb)
    change B (fun x => A x (D.w (p^j*b))) = _
    rw [box_congr sb (g := D.w (p^j) n • D.w b)
      (fun x hx => ea x (fun h => hpa (h.trans hx)) b bp hpb j hj),
      map_smul,eb _ hb,smul_eq_mul,D.mul (pow_pos hp.pos _) bp
        ((hp.coprime_iff_not_dvd.mpr hpb).pow_left _)]

end
end Minimax.Dictionary
