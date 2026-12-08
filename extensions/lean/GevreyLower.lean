import Closed

/-!
# Extraction lower bounds in every degree of the periodic expansion

No nonvanishing hypothesis is used on off-diagonal entries. The same
argument applies to a residual after subtracting any array whose top
entry is absent. The coefficient obstruction does not assert a matching
bound for the remainder when the degree varies with the input.
-/
open Minimax Minimax.A002956Result A002956 A002956.Power Filter Finset
open scoped Topology
noncomputable section
namespace A002956.GevreyLower

private theorem extract {k : ℕ} (E : Arithmetic.dict.Extractor (k+1)) (a : ℕ → ℕ → ℝ) :
    E.L (C a k) = Power.weight a k (k+1) * Arithmetic.dict.radius (k+1) := by
  exact E.sum (Icc 1 (k+1)) (Power.weight a k) (by simp)

private theorem witness (k : ℕ) (f : ℕ → ℝ)
    (hf : ∀ E : Arithmetic.dict.Extractor (k+1), E.L f = 0) :
    ∃ d : ℕ, d ∣ k+1 ∧
      diag k * ((1/((k+1).totient:ℝ)) / 2^(k+1).primeFactors.card) ≤
        |C A002956Result.rows k d - f d| := by
  obtain ⟨E⟩ := Arithmetic.dict.extractor_exists (Nat.succ_pos k)
  obtain ⟨d,hd,hm⟩ := Finset.exists_max_image (k+1).divisors
    (fun d => |C A002956Result.rows k d - f d|) ⟨k+1,Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩⟩
  refine ⟨d,(Nat.mem_divisors.mp hd).1,?_⟩
  have h := (E.tight (C A002956Result.rows k - f) _ (fun d hd =>
    hm d (Nat.mem_divisors.mpr ⟨hd,by omega⟩))).1
  rw [map_sub, extract, hf E, sub_zero,
    abs_of_pos (mul_pos (show 0 < Power.weight A002956Result.rows k (k+1) from diag_pos k)
      (Arithmetic.dict.radius_pos (Nat.succ_pos k))), Dictionary.radius] at h
  have he : Arithmetic.dict.w (k+1) (k+1) = 1 / ((k+1).totient:ℝ) :=
    Arithmetic.w_diag (Nat.succ_pos k)
  rwa [he] at h

/-- Any finite combination of other rows, even above the cutoff, is allowed. -/
theorem linear_witness (k : ℕ) {S : Set ℕ} (hS : k+1 ∉ S) {f : ℕ → ℝ}
    (hf : Arithmetic.dict.Linear S f) :
    ∃ d : ℕ, d ∣ k+1 ∧
      diag k * ((1/((k+1).totient:ℝ)) / 2^(k+1).primeFactors.card) ≤
        |C A002956Result.rows k d - f d| :=
  witness k f (hf.killed hS)

/-- The lower bound also applies after arbitrary changes of the lower rows. -/
theorem diagonal_witness (k : ℕ) (a : ℕ → ℕ → ℝ) (ha : a (k+1) 0 = 0) :
    ∃ d : ℕ, d ∣ k+1 ∧
      diag k * ((1/((k+1).totient:ℝ)) / 2^(k+1).primeFactors.card) ≤
        |C A002956Result.rows k d - C a k d| := by
  apply witness
  intro E
  rw [extract]
  simp [Power.weight,amplitude,ha]

/-- The explicit bound at every index including zero. -/
theorem coefficient_witness (k : ℕ) :
    ∃ d : ℕ, d ∣ k+1 ∧
      ((k+1:ℕ):ℝ)^(((k+1:ℕ):ℝ)/2) * (24:ℝ)^(-colorOrder (k+1)) *
       (Nat.card {v : Counts (k+1) // ZeroFree v} : ℝ) *
       ((1/((k+1).totient:ℝ)) / 2^(k+1).primeFactors.card) ≤ |C A002956Result.rows k d| := by
  obtain ⟨d,hd,h⟩ := diagonal_witness k 0 rfl
  refine ⟨d,hd,?_⟩
  rw [← diagonal_closed]
  simpa [C,Power.weight,amplitude] using h

private theorem card_bound (k : ℕ) : (k+1).primeFactors.card ≤ k := by
  have hs : (k+1).primeFactors ⊆ Icc 2 (k+1) := by
    intro p hp
    have h := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨h.1.two_le,Nat.le_of_dvd (by omega) h.2.1⟩
  exact (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)

theorem coarse (k : ℕ) :
    (((k+1:ℕ):ℝ)^(1/2:ℝ))^k ≤ (12:ℝ)^k *
      (diag k * ((1/((k+1).totient:ℝ)) / 2^(k+1).primeFactors.card)) := by
  have ht : 0 < ((k+1).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.succ_pos k)
  have ht' : ((k+1).totient:ℝ) ≤ (2:ℝ)^k := by
    exact_mod_cast ((Nat.totient_le (k+1)).trans (Nat.lt_two_pow_self (n:=k)))
  have ho : (2:ℝ)^(k+1).primeFactors.card ≤ 2^k :=
    pow_le_pow_right₀ (by norm_num) (card_bound k)
  have hg : (1:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos k
  have hbase : (24:ℝ)^(1/4:ℝ) ≤ 3 := by
    have h1 : (24:ℝ)^(1/4:ℝ) ≤ ((3:ℝ)^4)^(1/4:ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    rwa [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3),show (↑(4:ℕ):ℝ)*(1/4)=1 by norm_num,
      Real.rpow_one] at h1
  have hpow : (24:ℝ)^(colorOrder (k+1)) ≤ 3^k := by
    rw [show colorOrder (k+1) = (1/4:ℝ) * k by unfold colorOrder; push_cast; ring,
      Real.rpow_mul_natCast (by norm_num)]
    exact pow_le_pow_left₀ (by positivity) hbase k
  have hnk : (((k+1:ℕ):ℝ)^(1/2:ℝ))^k ≤ ((k+1:ℕ):ℝ)^(((k+1:ℕ):ℝ)/2) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hg
    push_cast
    linarith
  have hN : (1:ℝ) ≤ (Nat.card {v : Counts (k+1) // ZeroFree v} : ℝ) := by
    have hv : ZeroFree (0 : Counts (k+1)) := fun w hw _ => le_antisymm hw (fun _ => Nat.zero_le _)
    haveI : Nonempty {v : Counts (k+1) // ZeroFree v} := ⟨⟨0,hv⟩⟩
    haveI : Finite {v : Counts (k+1) // ZeroFree v} := ProfileRow.kernel_finite (Nat.succ_pos k)
    exact_mod_cast (show 1 ≤ Nat.card {v : Counts (k+1) // ZeroFree v} from Nat.card_pos)
  rw [diagonal_closed,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 24)]
  have hp : (24:ℝ)^(colorOrder (k+1)) * ((k+1).totient:ℝ) * 2^(k+1).primeFactors.card ≤
      12^k := by
    apply (mul_le_mul (mul_le_mul hpow ht' ht.le (by positivity)) ho
      (by positivity) (by positivity)).trans
    rw [← mul_pow,← mul_pow]
    norm_num
  apply hnk.trans
  field_simp
  apply (le_div_iff₀ (by positivity)).mpr
  push_cast at *
  nlinarith only [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ ((k:ℝ)+1)^(((k:ℝ)+1)/2)),
    mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ (12:ℝ)^k * ((k:ℝ)+1)^(((k:ℝ)+1)/2))]

private theorem growth {σ A B : ℝ} (hs : 0 ≤ σ) (hs' : σ < 1/2)
    (ha : 0 < A) (hb : 0 < B) :
    ∀ᶠ k : ℕ in atTop, (12:ℝ)^k * (A * B^k * (k.factorial:ℝ)^σ) <
      (((k+1:ℕ):ℝ)^(1/2:ℝ))^k := by
  have hlim : Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)^(1/2-σ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hs')).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (eventually_gt_atTop (12*((A+1)*B)))]
    with k hk h
  have hx : (k.factorial:ℝ)^σ ≤ (((k+1:ℕ):ℝ)^σ)^k := by
    rw [← Real.rpow_mul_natCast (by positivity),mul_comm σ,Real.rpow_natCast_mul (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hs
    exact_mod_cast ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left (Nat.le_succ _) k))
  have hay : A ≤ (A+1)^k := by
    apply (show A ≤ A+1 by linarith).trans
    simpa using (pow_le_pow_right₀ (by linarith : 1 ≤ A+1) (show 1 ≤ k from hk))
  have hx' : 12*((A+1)*B) * ((k+1:ℕ):ℝ)^σ < ((k+1:ℕ):ℝ)^(1/2:ℝ) := by
    apply (mul_lt_mul_of_pos_right h (by positivity : 0 < ((k+1:ℕ):ℝ)^σ)).trans_eq
    rw [← Real.rpow_add (by positivity),sub_add_cancel]
  have hz := pow_lt_pow_left₀ hx' (by positivity) hk.ne'
  rw [mul_pow,mul_pow,mul_pow, mul_assoc ((12:ℝ)^k)] at hz
  exact lt_of_le_of_lt (by gcongr) hz

/-- Even after subtracting any lower-row contributions, every proposed
Gevrey exponent below 1/2 fails in all sufficiently high degrees. -/
theorem faster_than {σ A B : ℝ} (hs : 0 ≤ σ) (hs' : σ < 1/2)
    (ha : 0 < A) (hb : 0 < B) :
    ∀ᶠ k : ℕ in atTop, ∀ a : ℕ → ℕ → ℝ, a (k+1) 0 = 0 →
      ∃ d : ℕ, d ∣ k+1 ∧ A * B^k * (k.factorial:ℝ)^σ <
        |C A002956Result.rows k d - C a k d| := by
  filter_upwards [growth hs hs' ha hb] with k hk
  intro a h
  obtain ⟨d,hd,hu⟩ := diagonal_witness k a h
  refine ⟨d,hd,?_⟩
  by_contra! H
  exact not_le.mpr (hk.trans_le (coarse k)) (mul_le_mul_of_nonneg_left (hu.trans H) (by positivity))

theorem coefficient_obstruction {σ A B : ℝ} (hs : 0 ≤ σ) (hs' : σ < 1/2)
    (ha : 0 < A) (hb : 0 < B) :
    ∀ᶠ k : ℕ in atTop, ∃ d : ℕ, d ∣ k+1 ∧ A * B^k * (k.factorial:ℝ)^σ <
      |C A002956Result.rows k d| := by
  filter_upwards [faster_than hs hs' ha hb] with k hk
  obtain ⟨d,hd,h⟩ := hk 0 rfl
  exact ⟨d,hd,by simpa [C,Power.weight,amplitude] using h⟩

private theorem recurrent {k : ℕ} {a : ℕ → ℕ → ℝ} {F : ℕ → ℝ} {r : ℝ}
    (h : Tendsto (fun n => (normalized n - F n) / x n^k -
        (C A002956Result.rows k n - C a k n)) atTop (𝓝 0))
    (w : ∃ d : ℕ, d ∣ k+1 ∧ r < |C A002956Result.rows k d - C a k d|) :
    ∃ᶠ n : ℕ in atTop, r < |((normalized n - F n) / x n^k) / normalized n| := by
  obtain ⟨d,_,hd⟩ := w
  let f : ℕ → ℕ := fun j => d + j * period k
  have hf : Tendsto f atTop atTop := tendsto_atTop_mono
    (fun j => (Nat.le_mul_of_pos_right j (period_pos k)).trans (Nat.le_add_left _ d)) tendsto_id
  have hh : Tendsto (fun j => (normalized (f j) - F (f j)) / x (f j)^k)
      atTop (𝓝 (C A002956Result.rows k d - C a k d)) := by
    have ht := (h.comp hf).add_const (C A002956Result.rows k d - C a k d)
    rw [zero_add] at ht
    refine ht.congr' (Eventually.of_forall fun j => ?_)
    dsimp only [Function.comp_apply,f]
    have e (b : ℕ → ℕ → ℝ) : C b k (d+j*period k) = C b k d :=
      (C_periodic b k).nat_mul j d
    rw [e,e,sub_add_cancel]
  have hq := (hh.div (A002956Result.limit.comp hf) (by norm_num)).abs
  rw [div_one] at hq
  intro hn
  exact ((hq.eventually (lt_mem_nhds hd)).and (hf.eventually hn)).exists.elim
    (fun _ h' => h'.2 h'.1)

/-- A degree-variable counterexample in a form stable under every upper
cutoff tending to infinity. For all sufficiently large fixed degrees, the
claimed error bound fails at unbounded input sizes. -/
theorem polynomial_obstruction {σ A B : ℝ} (hs : 0 ≤ σ) (hs' : σ < 1/2)
    (ha : 0 < A) (hb : 0 < B) :
    ∀ᶠ K : ℕ in atTop, ∃ᶠ n : ℕ in atTop,
      A * B^(K+1) * ((K+1).factorial:ℝ)^σ <
        |((normalized n - Power.trunc (C A002956Result.rows) K n) / x n^(K+1)) /
          normalized n| := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (faster_than hs hs' ha hb)] with K hK
  refine recurrent ?_ (hK 0 rfl)
  refine (local_rows.good.little (K+1)).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hx : 0 < x n := by unfold x; positivity
  have he : C (0 : ℕ → ℕ → ℝ) (K+1) n = 0 := by simp [C,Power.weight,amplitude]
  rw [he,sub_zero,Power.trunc,Finset.sum_range_succ,← sub_sub,sub_div,
    mul_div_cancel_right₀ _ (pow_pos hx _).ne']
  rfl

/-- The partition and elementary truncations obey the same necessary
lower bound. -/
theorem sums_obstruction {σ A B : ℝ} (hs : 0 ≤ σ) (hs' : σ < 1/2)
    (ha : 0 < A) (hb : 0 < B) :
    ∀ᶠ K : ℕ in atTop, ∀ P : ℕ → ℕ → ℝ, P = partitionPart ∨ P = Deep.elementary (K+1) →
      ∃ᶠ n : ℕ in atTop, A * B^(K+1) * ((K+1).factorial:ℝ)^σ <
        |((normalized n - Deep.series (K+1) P n / Leading.main n) / x n^(K+1)) /
          normalized n| := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (faster_than hs hs' ha hb)] with K hK
  intro P hP
  obtain ⟨a,ha,ht⟩ := local_rows.residual K P hP
  exact recurrent ht (hK a ha)

end A002956.GevreyLower
