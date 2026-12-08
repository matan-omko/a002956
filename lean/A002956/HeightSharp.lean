import A002956.HeightSharpTransfer
import A002956.HeightSharpKernel

/-! # A factorial-scale height estimate for every Newton row -/
namespace A002956.Deep
open Finset Transfer DeepProfile ProfileRow
noncomputable section

private theorem sharp_stencil {g b j L : ℕ} (hg : 0<g) (hL : g+2*j ≤ L)
    (hb : b ≤ L) (hbg : b*g ≤ L) :
    |(DeepNewton.coeff (stencil g b) j:ℝ)| ≤ 4^g * (2*(L:ℝ)+1)^j * 27^L := by
  letI : NeZero g := ⟨hg.ne'⟩
  let m := (rowPoly g b).length
  let z := (b:ℤ) - m
  have he : (m:ℤ)+z=b := by dsimp [z]; omega
  have hmain := height_transfer (fun i : Fin b × Fin g => i.1.val+1)
    (fun i => b/(i.1.val+1)) (fun i => addPair b (i.1.val+1) (i.2.val : ZMod g))
    (ledgerScore g b) (L:=L) (j:=j) (D:=4^g*2^L) (by omega)
    (fun i => (Nat.div_mul_le_self _ _).trans hb)
    (fun s => s 0 0) (fun _ _ h => Or.inl h)
    (height_ledger_zero hg hbg) z
    ((List.finRange b).product (List.finRange g)) (fun n r => n=0 ∧ r=0) m ⟨rfl,rfl⟩
  have hlen : ((List.finRange b).product (List.finRange g)).length = b*g := by
    exact (List.length_product _ _).trans (by simp)
  simp only [hlen, he, Int.cast_natCast, add_zero] at hmain
  rw [rowPoly_correct, height_eval _ _ _ _ le_rfl, he] at hmain
  apply (hmain ?_).trans
  · apply (mul_le_mul_of_nonneg_left (height_caps hbg) (by positivity)).trans_eq
    rw [show (27:ℝ)=2*2*(27/4) by norm_num,mul_pow,mul_pow]
    ring
  · have hb' : (b:ℝ) ≤ L := by exact_mod_cast hb
    have hbg' : ((b*g:ℕ):ℝ) ≤ L := by exact_mod_cast hbg
    have h1 : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) b]

/-- For fixed g the coefficient grows at most exponentially times j!. -/
theorem sharp_height {g j L : ℕ} (hg : 0<g) (hL : g+2*j ≤ L) :
    |(g:ℝ) * (coeff g j : ℝ)| ≤ 4^g * (2*(L:ℝ)+1)^(j+1) * 27^L := by
  let R := 2*(L:ℝ)+1
  have hr : 1 ≤ R := by unfold R; simp
  have h0 : 0 ≤ R := zero_le_one.trans hr
  have hb (b : ℕ) (h : b ∈ kept (g+2*j) g) :
      |(DeepNewton.coeff (stencil g b) j:ℝ)| ≤ 4^g * R^j * 27^L := by
    have hb := mem_range.mp (mem_filter.mp h).1
    by_cases he : b*g ≤ L
    · exact sharp_stencil hg hL (by omega) he
    have hb' : 0 < b := by by_contra! hz; simp [show b=0 by omega] at he
    have hm : g*(b-1)+g = b*g := by
      rw [← Nat.mul_succ, show (b-1).succ=b by omega, Nat.mul_comm]
    have hv : j < LiftedParts.colourDepth g b := by
      unfold LiftedParts.colourDepth
      omega
    rw [colour_vanish hg hb' hv,Rat.cast_zero,abs_zero]
    positivity
  have hcard : ((kept (g+2*j) g).card:ℝ) ≤ R := by
    have h1 : (kept (g+2*j) g).card ≤ L :=
      (card_le_card (filter_subset _ _)).trans ((card_range _).le.trans hL)
    unfold R
    exact_mod_cast (show (kept (g+2*j) g).card ≤ 2*L+1 by omega)
  rw [coeff,Rat.cast_div,Rat.cast_natCast,Rat.cast_sum,mul_div_cancel₀ _ (by positivity : (g:ℝ) ≠ 0)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ _ hb).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
  rw [pow_succ]
  unfold R
  ring

open Real

/-- Uniform Gevrey-one growth in the order, with only exponential cost in g. -/
theorem factorial_height {g j L : ℕ} (hg : 0<g) (hL : g+2*j ≤ L) :
    |(g:ℝ) * (coeff g j : ℝ)| ≤ 4^g * 243^L * j.factorial := by
  have hp : 2*(L:ℝ)+1 ≤ 3*L := by
    have : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    linarith
  have he : (L:ℝ)^(j+1) ≤ 3^L * ↑(j+1).factorial := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)< ↑(j+1).factorial)).mp
    apply (pow_div_factorial_le_exp _ (by positivity) _).trans
    rw [←mul_one (L:ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [exp_one_lt_d9]) _
  have hj : (j:ℝ)+1 ≤ 3^j := by
    exact_mod_cast (show j+1 ≤ 3^j from
      (Nat.lt_two_pow_self (n:=j)).trans_le (Nat.pow_le_pow_left (by decide : 2≤3) j))
  have hc : (2*(L:ℝ)+1)^(j+1) ≤ 9^L * j.factorial := by
    apply (pow_le_pow_left₀ (by positivity) hp _).trans
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ 3^(j+1) * (3^L * (3^j * (j.factorial:ℝ))) := by gcongr
      _ = 3^(j+1+j) * 3^L * (j.factorial:ℝ) := by rw [pow_add _ (j+1)]; ring
      _ ≤ (3:ℝ)^L * 3^L * j.factorial := by gcongr <;> norm_num; omega
      _ = _ := by rw [←mul_pow]; norm_num
  apply (sharp_height hg hL).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)).trans_eq
  rw [show (243:ℝ)=9*27 by norm_num,mul_pow]
  ring

end
end A002956.Deep
