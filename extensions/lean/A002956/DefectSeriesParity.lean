import A002956.DeepFirst
import A002956.Collisions
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace A002956.Deep
open Records Finset
noncomputable section

/-- Negation pairs all nonempty zero-sum-free multisets for odd modulus.
A fixed multiset has total weight equal to its own negative. -/
theorem kernel_odd {g : ℕ} (hg : 0<g) (ho : Odd g) :
    Odd (Nat.card {v : Counts g // ZeroFree v}) := by
  classical
  letI : NeZero g := ⟨hg.ne'⟩
  letI := ProfileRow.kernel_finite hg
  letI := Fintype.ofFinite {v : Counts g // ZeroFree v}
  let e : Equiv.Perm (Fin g) := eunit (-1)
  have he (i : Fin g) : e (e i) = i := by simp [e,emul,eone]
  have hw (v : Counts g) :
      (A002956.weight (v ∘ e) : ZMod g) = -(A002956.weight v : ZMod g) := by
    unfold A002956.weight
    push_cast
    rw [← Equiv.sum_comp e (fun i : Fin g => (i.val : ZMod g) * ((v ∘ e) i : ZMod g)),
      ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Function.comp_apply,he]
    simp [e,eunit_apply]
  let f : Function.End {v : Counts g // ZeroFree v} :=
    fun v => ⟨v.val ∘ e, by
      intro w hle hd
      have heq : w ∘ e = 0 := v.property _ (fun i => by simpa [he] using hle (e i)) (by
        rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,hw,
          (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hd,neg_zero])
      exact funext fun i => by simpa [he] using congrFun heq (e i)⟩
  have hf : f ^ (2 ^ 1 : ℕ) = 1 := by
    funext v
    apply Subtype.ext
    funext i
    change v.val (e (e i)) = v.val i
    rw [he]
  let z : {v : Counts g // ZeroFree v} := ⟨0,fun w h _ => le_antisymm h (bot_le)⟩
  have hfix (v : Function.fixedPoints f) : v.val = z := by
    have hinv : v.val.val ∘ e = v.val.val := congrArg Subtype.val v.property
    have hs := hw v.val.val
    rw [hinv] at hs
    apply Subtype.ext
    apply v.val.property _ le_rfl
    apply ho.coprime_two_right.dvd_of_dvd_mul_left
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,Nat.cast_mul,Nat.cast_ofNat,two_mul]
    exact (eq_neg_iff_add_eq_zero.mp hs)
  letI : Unique (Function.fixedPoints f) :=
    { default := ⟨z, by apply Subtype.ext; rfl⟩
      uniq := fun v => Subtype.ext (hfix v) }
  have h := Equiv.Perm.card_fixedPoints_modEq (p:=2) (n:=1) hf
  rw [Fintype.card_unique (α:=↥(Function.fixedPoints f)),← Nat.card_eq_fintype_card] at h
  exact Nat.odd_iff.mpr h

private def shifted (g d : ℕ) : ℕ → ℕ → ℤ
  | 0, s => (24*(s:ℤ)-g)^d
  | i+1, s => shifted g d i (s+1) - shifted g d i s

private theorem shifted_scale (g d i s : ℕ) :
    (shifted g d i s : ℝ) =
      48^d * delta (fun t : ℕ => ((24*(t:ℝ)-g)/48)^d) i s := by
  induction i generalizing s with
  | zero =>
    simp only [shifted,delta,Int.cast_pow,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      Int.cast_natCast,div_pow]
    field_simp
  | succ i ih => rw [shifted,delta,Int.cast_sub,ih,ih,mul_sub]

private theorem shifted_mod {g : ℕ} (ho : Odd g) (d i s : ℕ) :
    (shifted g d i s : ZMod 2) = if i = 0 then 1 else 0 := by
  induction i generalizing s with
  | zero =>
    have hg : (g : ZMod 2) = 1 := natCast_eq_one_of_odd_of_two_eq_zero ho (by decide)
    simp only [shifted,Int.cast_pow,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      Int.cast_natCast,hg,if_true,show (24:ZMod 2)=0 by decide,zero_mul,
      show (0:ZMod 2)-1=1 by decide,one_pow]
  | succ i ih => rw [shifted,Int.cast_sub,ih,ih,sub_self,if_neg (Nat.succ_ne_zero i)]

/-- After clearing g·48^d the top moment is an odd integer.
Modulo two only the constant Newton coefficient survives. -/
theorem top_nonzero {g : ℕ} (hg : 0<g) (ho : Odd g) (d : ℕ) :
    (∑ i ∈ Finset.range (d+1), (Deep.coeff g i:ℝ) *
      delta (fun s : ℕ => ((24*(s:ℝ)-g)/48)^d) i 0) ≠ 0 := by
  choose z hz using fun i => denominator g i
  have hz0 : z 0 = (Nat.card {v : Counts g // ZeroFree v} : ℤ) := by
    have he := (div_left_inj' (by positivity : (g:ℚ) ≠ 0)).mp
      ((hz 0).symm.trans (constant_coeff hg))
    exact_mod_cast he
  let S := ∑ i ∈ range (d+1), z i * shifted g d i 0
  have hmod : (S : ZMod 2) = 1 := by
    simp only [S, Int.cast_sum, Int.cast_mul, shifted_mod ho, mul_ite, mul_one,
      mul_zero, sum_ite_eq',mem_range,Nat.succ_pos,if_true,hz0,Int.cast_natCast]
    exact natCast_eq_one_of_odd_of_two_eq_zero (kernel_odd hg ho) (by decide)
  have he : (S : ℝ) = (g:ℝ) * 48^d *
      ∑ i ∈ range (d+1), (Deep.coeff g i:ℝ) *
        delta (fun s : ℕ => ((24*(s:ℝ)-g)/48)^d) i 0 := by
    rw [mul_sum]
    unfold S
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [Int.cast_mul,shifted_scale,hz,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
    field_simp
    ring
  intro h
  rw [h,mul_zero] at he
  rw [show S = 0 by exact_mod_cast he, Int.cast_zero] at hmod
  exact zero_ne_one hmod

end
end A002956.Deep
