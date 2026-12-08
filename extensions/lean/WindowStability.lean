import WindowDefs

/-! A uniform error on the input partition coefficients is amplified by
at most the total absolute mass of the actual signed choices. -/
namespace A002956.Correction
noncomputable section
open Finset Shear Real
open scoped Classical
variable {m n g b : ℕ}

theorem signed_count (hg : 0 < g) (hb : b ∈ defects m g) :
    (Fintype.card (Choice g b):ℝ) ≤ 64^m := by
  have hp := (mem_Icc.mp (mem_filter.mp hb).1).1
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm b g]
  apply (mul_le_mul_of_nonneg_right (ticket_count hg hp) (by positivity : (0:ℝ) ≤ 2^(g*b))).trans
  rw [← mul_pow,show (32:ℝ)*2 = 64 by norm_num]
  exact pow_le_pow_right₀ (by norm_num) (defect_le hb)

theorem kernel_count (hg : 0 < g) (hl : g ≤ m) :
    (Nat.card {v : Counts g // ZeroFree v} : ℝ) ≤ 64^m := by
  let f : {v : Counts g // ZeroFree v} → LiftedParts.KernelCode g :=
    fun v => ⟨v.val,DeepPointed.length_lt hg v.property⟩
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun v : LiftedParts.KernelCode g => v.val) he)
  have h := (Nat.card_le_card_of_injective f hi).trans (LiftedParts.kernel_card g)
  exact_mod_cast h.trans ((Nat.pow_le_pow_left (by decide : 4 ≤ 64) _).trans
    (Nat.pow_le_pow_right (by decide) hl))

theorem rowWeight_main (hn : 0 < n) (hg : g ∈ rows m n) :
    rowWeight n g * Leading.main n ≤ n := by
  have hp := (row_mem hg).1
  have ht : 0 < n.totient := Nat.totient_pos.mpr hn
  have hM : 0 < Leading.main n := by unfold Leading.main; positivity
  rw [rowWeight,←div_div,div_mul_cancel₀ _ hM.ne']
  have ht' : ((n/g).totient:ℝ) ≤ n := by
    exact_mod_cast (Nat.totient_le _).trans (Nat.div_le_self n g)
  exact (div_le_self (by positivity) (by exact_mod_cast hp : (1:ℝ) ≤ g)).trans ht'

theorem window_stability {P Q : ℕ → ℕ → ℝ} {E : ℝ} (hn : 0 < n) (hm : m^2 ≤ n)
    (he : 0 ≤ E) (h : ∀ g ∈ rows m n, ∀ k : ℕ, |(g:ℝ)*k-n| ≤ (m:ℝ)^2 →
      |P g k - Q g k| ≤ Leading.main n * E) :
    |window P m n - window Q m n| ≤ ((m:ℝ)+1)^2 * n * 64^m * E := by
  let U := Leading.main n * E
  have ht : 0 < n.totient := Nat.totient_pos.mpr hn
  have hM : 0 < Leading.main n := by unfold Leading.main; positivity
  have hu : 0 ≤ U := mul_nonneg hM.le he
  have hr : ((rows m n).card:ℝ) ≤ (m:ℝ)+1 := by
    have hh : rows m n ⊆ range (m+1) := fun g hg => mem_range.mpr (Nat.lt_succ_of_le (row_mem hg).2.2)
    exact_mod_cast (card_le_card hh).trans_eq (card_range _)
  rw [window,window,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _g ∈ rows m n, ((m:ℝ)+1) * n * 64^m * E)
  · apply sum_le_sum
    intro g hg
    obtain ⟨hp,hd,hl⟩ := row_mem hg
    have hw := rowWeight_pos hn hp hd
    have h0 : |P g (n/g)-Q g (n/g)| ≤ U := by
      apply h g hg
      rw [show (g:ℝ)*((n/g:ℕ):ℝ)=n by exact_mod_cast Nat.mul_div_cancel' hd,sub_self,abs_zero]
      positivity
    have hb (b : ℕ) (hb : b ∈ defects m g) :
        |signedDefect P n g b - signedDefect Q n g b| ≤ 64^m * U := by
      rw [signedDefect,signedDefect,←sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans (b:=∑ _w : Choice g b, U)
      · apply sum_le_sum
        intro w _
        by_cases hz : sign w = 0
        · simpa [hz] using hu
        rw [←mul_sub,abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (sign_bound w)).trans
          (h g hg _ (shifted_close hm hg hb w hz))
      · rw [sum_const,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (signed_count hp hb) hu
    have hD : |(∑ b ∈ defects m g, signedDefect P n g b) -
        ∑ b ∈ defects m g, signedDefect Q n g b| ≤ m * (64^m * U) := by
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply (sum_le_sum hb).trans
      rw [sum_const,nsmul_eq_mul]
      have hc : (defects m g).card ≤ m := (card_filter_le _ _).trans (by simp)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    rw [←mul_sub,abs_mul,abs_of_pos hw,add_sub_add_comm,←mul_sub]
    have hk : |(Nat.card {v : Counts g // ZeroFree v}:ℝ) * (P g (n/g)-Q g (n/g))| ≤ 64^m * U := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (kernel_count hp hl) h0 (abs_nonneg _) (by positivity)
    apply (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hk hD)) hw.le).trans
    calc
      _ = ((m:ℝ)+1) * (rowWeight n g * Leading.main n) * 64^m * E := by unfold U; ring
      _ ≤ _ := by gcongr; exact rowWeight_main hn hg
  · rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ ((m:ℝ)+1)*n*64^m*E)).trans
    exact le_of_eq (by ring)

end
end A002956.Correction
