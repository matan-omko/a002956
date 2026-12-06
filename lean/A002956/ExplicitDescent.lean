import A002956.ExplicitReady

namespace A002956.Explicit
open Finset Real Elementary Descent SieveRates
noncomputable section
variable {n : ℕ}

theorem sieve (h : Large n) : LargeReady n := by
  have hr := (Deep.Saving.prepared_explicit (n:=n) (by unfold Large at h; linarith)).1
  have hn := hr.pos
  have he := gap h (a:=(1/2-1/400000)+1/800000) (b:=1/2) (C:=18*c)
    (by norm_num) (by linarith [constants.2])
  rw [rpow_add (by positivity),← sqrt_eq_rpow,← mul_assoc] at he
  refine ⟨hr,he,?_⟩
  unfold Large at h
  linarith [constants.2,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem failed (h : Large n) :
    (Near.failCount n (scrap n) (heights n):ℝ) ≤ 4*(Z n / (n:ℝ)^10) := by
  apply (Deep.Saving.failed_explicit (by unfold Large at h; linarith)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hh := (log_bound h).trans (rpow_le_rpow_of_exponent_le h.one
    (by norm_num : (1:ℝ)/1000000 ≤ 1/2-1/200000))
  rw [Z,show (n:ℝ)^10 = exp (↑(10:ℕ)*log n) by rw [exp_nat_mul,exp_log h.pos],
    ← exp_sub,exp_le_exp]
  push_cast
  linarith [log_nonneg h.one]

theorem far (h : Large n) : DeepTail.Far 9 (3200000*13) n := by
  intro g hg b hb big
  have gp := Nat.pos_of_mem_divisors hg
  obtain ⟨q,rfl⟩ := Nat.dvd_of_mem_divisors hg
  rw [Nat.mul_div_cancel_left _ gp]
  exact DeepTail.large_pair_bound gp (Nat.pos_of_mul_pos_left (sieve h).base.pos) (sieve h) hb big

theorem tail (h : Large n) :
    Deep.omitted 9 (Deep.choiceM 9) n ≤ DeepTail.finiteCost 9 41600000 n + Z n/(n:ℝ)^10 :=
  DeepTail.omitted_pointwise (sieve h).base (far h)

/-- At depth zero the same large-pair bound, with no power demanded,
bounds every admissible pair. This bypasses all fixed-colour estimates. -/
theorem rough (h : Large n) :
    (Deep.omittedBound 0 n (Near.K (heights n)) (fun _ _ => marksFor n):ℝ)
      ≤ (n:ℝ)^3 * Z n := by
  have hr := sieve h
  have hz := zpos n
  unfold Deep.omittedBound
  push_cast
  have row (g : ℕ) (hg : g ∈ n.divisors) :
      ((n/g).totient:ℝ) * ∑ b ∈ Deep.dropped 0 (Near.K (heights n)) g,
      (Majorant.partBound g (n/g) b (marksFor n):ℝ) ≤ (n:ℝ)*(n*Z n) := by
    have gp := Nat.pos_of_mem_divisors hg
    have ht : ((n/g).totient:ℝ) ≤ n := by
      exact_mod_cast (Nat.totient_le _).trans (Nat.div_le_self n g)
    apply mul_le_mul ht _ (by positivity) (by positivity)
    let D := Deep.dropped 0 (Near.K (heights n)) g
    have hd : D.card ≤ n := by
      apply le_trans _ (card_range n).le
      apply card_le_card
      intro b hb
      have hh := mem_range.mp (mem_filter.mp hb).1
      unfold Near.K at hh
      obtain ⟨q,rfl⟩ := Nat.dvd_of_mem_divisors hg
      have hq := height_room gp hr.base
      exact mem_range.mpr (by have := Nat.le_mul_of_pos_left q gp; omega)
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hz.le)
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro b hb
    have hh := mem_range.mp (mem_filter.mp hb).1
    obtain ⟨q,rfl⟩ := Nat.dvd_of_mem_divisors hg
    rw [Nat.mul_div_cancel_left _ gp]
    simpa only [pow_zero,div_one] using DeepTail.large_pair_bound (k:=0) gp
      (Nat.pos_of_mul_pos_left hr.base.pos) hr hh (by omega)
  apply (sum_le_sum row).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.card_divisors_le_self n))
    (by positivity)).trans_eq (by ring)

theorem step (h : Large n) :
    actual n ≤ (4+(n:ℝ)^3)*Z n + (n:ℝ)^Deep.exponent n*previous n := by
  have hn := h.two
  letI : NeZero n := ⟨by omega⟩
  have hr := ready (L:=0) h (by decide)
  obtain ⟨t,ht⟩ := hr.numeric
  have hs : StructureAt n (scrap n) (cutoff n) (rounds n) :=
    fun _ a _ _ _ _ _ => Shape.dichotomy hr.shape (Shape.geometry_of_numerics ht) a
  have rare : Records.missing (@Deep.read 0 n _) ≤ Majorant.noCore n (Near.K (heights n)) +
      Deep.omittedBound 0 n (Near.K (heights n)) (fun _ _ => marksFor n) := by
    simp only [Majorant.noCore, dif_neg (NeZero.ne n)]
    exact (Deep.missing_bound _).trans (Nat.add_le_add_left
      (Deep.omitted_le 0 n _ _ hr.fits) _)
  have split := split_count hn (scrap n) (cutoff n) (rounds n) (heights n)
  rw [no_residual (m:=cutoff n) hn hr.positive (rounds_ok n) hs,zero_add] at split
  have rare' := Nat.cast_le (α:=ℝ) |>.mpr (rare.trans (Nat.add_le_add_right split _))
  have h0 : actual n + Records.excess (@Deep.read 0 n _) =
      (Nat.card (Deep.Packet 0 n):ℝ) + Records.missing (@Deep.read 0 n _) := by
    change (↑(Nat.card (Records.Atom n)):ℝ) + _ = _
    exact_mod_cast Records.incidence_balance (@Deep.read 0 n _)
  rw [Deep.count,show Deep.localSum 0 n = 0 by simp [Deep.localSum]] at h0
  push_cast at rare'
  have hf := (failed h).trans (mul_le_mul_of_nonneg_left
    (div_le_self (zpos _).le (one_le_pow₀ h.one)) (by norm_num))
  unfold Deep.exponent
  linarith only [rare',h0,hf,rough h,Nat.cast_nonneg (α:=ℝ) (Records.excess (@Deep.read 0 n _))]

end
end A002956.Explicit
