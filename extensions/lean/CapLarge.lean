import CapPairs

namespace A002956.Correction
noncomputable section
open Finset PositiveStencil Shear ProfileRow
open scoped Classical
variable {g b m n j : ℕ}

theorem ticket_count (hg : 0 < g) (hb : 1 ≤ b) :
    (Fintype.card (Ticket g b):ℝ) ≤ 32^(g*b) := by
  have hp : Fintype.card (Pos g b) ≤ 4^(g*b) := by
    unfold Pos Idx
    rw [Fintype.card_pi,Fintype.prod_prod_type]
    simp only [Fintype.card_fin, prod_const, card_univ, prod_pow]
    simpa [Nat.add_comm, Nat.mul_comm] using
      (Deep.cap_product (g:=g) (b:=b) (L:=g*b) (Nat.mul_comm b g).le 1)
  rw [Fintype.card_sigma,Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Pos g b, (4:ℝ)^(g*b) * 2^(g*b) := by
      apply sum_le_sum
      intro x _
      have hz : reach x 0 0 := ⟨Nat.zero_le _,0,by simp,by simp,by simp⟩
      have hi := Deep.height_ledger_zero hg (Nat.mul_comm b g).le _ hz
      rw [ledgerScore, Nat.card_eq_fintype_card,abs_of_nonneg (Nat.cast_nonneg _)] at hi
      apply hi.trans
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right g hb)) (by positivity)
    _ = (Fintype.card (Pos g b):ℝ) * (4^(g*b) * 2^(g*b)) := by simp
    _ ≤ (4:ℝ)^(g*b) * (4^(g*b) * 2^(g*b)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
    _ = _ := by rw [←mul_pow,←mul_pow]; norm_num

def capThreshold : ℕ := 48*(2*32^4)^2

theorem threshold_small (hn : capThreshold * m^2 ≤ n) : 2*m^2 ≤ n :=
  (Nat.mul_le_mul_right _ (show 2 ≤ capThreshold by unfold capThreshold; norm_num)).trans hn

theorem big_defect (hn : capThreshold * m^2 ≤ n) (hg : g ∈ rows m n)
    (hb : b ∈ defects m g) (hj : 24*j < g) (hl : 2 ≤ b) :
    defectTerm n g b j ≤ zeroTerm n g j := by
  let H := bessel g j (partitions g j) (center n g 0 0)
  obtain ⟨hp,hd,hgm⟩ := row_mem hg
  have hx : 0 ≤ center n g 0 0 :=
    le_trans (by positivity) (room (threshold_small hn) hp hd hgm (by simp : g*0 ≤ m) (by simp : 0 ≤ g*0^2))
  have hH : 0 ≤ H := bessel_positive hj _ [] _ hx
  have hr : 48*(g*b*(2*32^4))^2 ≤ n := by
    rw [mul_comm (g*b),mul_pow,←mul_assoc]
    exact (Nat.mul_le_mul_left capThreshold (Nat.pow_le_pow_left (defect_le hb) 2)).trans hn
  have h (t : Ticket g b) : (32:ℝ)^(g*b) * cap n j t.1 ≤ H := by
    obtain ⟨h0,h1⟩ := cap_endpoint (r:=2*32^4) (threshold_small hn) hg hb hj t.1 hr
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat] at h1
    rw [mul_pow, mul_assoc, ←pow_mul] at h1
    apply le_trans _ (le_of_mul_le_mul_left h1 (by positivity))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (ticket_steps hp hl t)) h0
  haveI : Finite {v : Counts g // ZeroFree v} := ProfileRow.kernel_finite hp
  haveI : Nonempty {v : Counts g // ZeroFree v} :=
    ⟨⟨0,fun w hw _ => le_antisymm hw (fun _ => Nat.zero_le _)⟩⟩
  have hk : 1 ≤ (Nat.card {v : Counts g // ZeroFree v} : ℝ) := by exact_mod_cast Nat.card_pos
  apply le_trans _ (le_mul_of_one_le_left hH hk)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 32^(g*b) by positivity)
  rw [defectTerm,mul_sum]
  apply (sum_le_sum (fun t _ => h t)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ticket_count hp (by omega)) hH

end
end A002956.Correction
