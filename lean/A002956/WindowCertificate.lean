import A002956.Certificate

namespace A002956.Certificate
open Filter Asymptotics Finset Descent Real
noncomputable section

/-- Keep part of the exponential saving for the unknown initial interval. -/
def Strong (n : ℕ) : Prop :=
  ∀ j ≤ n/2, exp (√n/50) * ((n:ℝ)^Deep.exponent n * Z j) < Z n / (n:ℝ)^4

theorem strong : ∀ᶠ n in atTop, Strong n := by
  filter_upwards [Deep.budget,eventually_ge_atTop (2:ℕ)] with n hb hn
  intro j hj
  have hc : 1 ≤ Elementary.c := by
    have hl : 4 ≤ √(24:ℝ) := by
      nlinarith [sq_sqrt (show (0:ℝ) ≤ 24 by norm_num), sqrt_nonneg (24:ℝ)]
    unfold Elementary.c
    nlinarith [one_le_pi_div_two]
  have np : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have jt : 2*(j:ℝ)≤n := by exact_mod_cast (show 2*j≤n by omega)
  have hsq : √(j:ℝ) < 29/40 * √(n:ℝ) := by
    nlinarith [sq_sqrt np.le,sq_sqrt (Nat.cast_nonneg j),sqrt_nonneg (n:ℝ),sqrt_nonneg (j:ℝ)]
  rw [lt_div_iff₀ (by positivity),mul_assoc,mul_right_comm ((n:ℝ)^Deep.exponent n),← pow_add,Z,Z]
  have he : (n:ℝ)^(Deep.exponent n+4) = exp (((Deep.exponent n:ℝ)+4)*log n) := by
    rw [show (Deep.exponent n:ℝ)+4=((Deep.exponent n+4:ℕ):ℝ) by push_cast; rfl,
      exp_nat_mul,exp_log np]
  rw [he,← exp_add,← exp_add,exp_lt_exp]
  unfold Budget at hb
  linarith [sqrt_nonneg (n:ℝ),mul_lt_mul_of_pos_left hsq c_pos,mul_le_mul_of_nonneg_right hc (sqrt_nonneg (n:ℝ))]

theorem absorption {N n : ℕ} (hb : 10000 ≤ N) (hn : N^4 ≤ n) :
    (↑((N+1)^N:ℕ):ℝ) ≤ exp (√n/50) := by
  have hp : (10000:ℝ) ≤ N := by exact_mod_cast hb
  have hlo := log_le_sub_one_of_pos (show (0:ℝ) < ((N:ℝ)+1)/100 by positivity)
  rw [log_div (by positivity) (by norm_num)] at hlo
  have hl : log ((N:ℝ)+1) ≤ N/50 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]
  have hs : (N:ℝ)^2 ≤ √(n:ℝ) := by
    rw [le_sqrt (by positivity) (by positivity),←pow_mul]
    exact_mod_cast hn
  push_cast
  rw [← log_le_iff_le_exp (by positivity),log_pow]
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N)]

/-- The only tests away from n are at depth one, between N and n/2. -/
def Coarse (N m : ℕ) : Prop :=
  Ready 1 m ∧ 2 * (Deep.localSum 1 m + Deep.remainder 1 m) < (N:ℝ)*Z m

structure Window (N n : ℕ) : Prop where
  base : 10000 ≤ N
  size : N^4 ≤ n
  earlier : ∀ m, N ≤ m → m ≤ n/2 → Coarse N m
  here : Ready 9 n
  strong : Strong n

theorem window_bound {N n : ℕ} (w : Window N n) :
    |actual n - Deep.localSum 9 n| ≤ radiusAt 1 9 n := by
  let C := (N+1)^N
  have hC : N ≤ C := by
    have := w.base
    exact (Nat.le_succ N).trans (Nat.le_self_pow (by omega : N≠0) _)
  have prior : Prior C n := by
    intro m hm
    by_cases h : m < N
    · exact Or.inl ((Nat.pow_le_pow_left (by omega : m+1 ≤ N+1) _).trans
        (Nat.pow_le_pow_right (by omega) h.le))
    obtain ⟨h1,h2⟩ := w.earlier m (by omega) hm
    exact Or.inr ⟨h1,h2.trans_le (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hC) (zpos m).le)⟩
  obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup (range (n/2+1)) (by simp) a
  have hj' : j ≤ n/2 := Nat.le_of_lt_succ (mem_range.mp hj)
  apply (finite_step w.here).trans
  rw [radiusAt,Nat.cast_one,one_mul,previous,eq]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left (envelope prior j hj')
    (by positivity : 0≤(n:ℝ)^Deep.exponent n)).trans
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_right (absorption w.base w.size)
    (mul_nonneg (by positivity) (zpos j).le)).trans (w.strong j hj').le

def Margin (U : ℕ → ℝ) (n : ℕ) : Prop :=
  (n:ℝ)^2 * (radiusAt 1 9 n + |Deep.localSum 9 n - U n|) <
    Deep.localSum 9 n - radiusAt 1 9 n

theorem sound {N n : ℕ} {U : ℕ → ℝ} (w : Window N n) (h : Margin U n) :
    relError U n < 1 / (n:ℝ)^2 := by
  have hn := w.here.shape.large
  have hp : 0 < actual n := Nat.cast_pos.mpr (a_pos (by omega))
  have hb := window_bound w
  have ht := (abs_sub_le (actual n) (Deep.localSum 9 n) (U n)).trans (add_le_add hb le_rfl)
  rw [relError,div_lt_div_iff₀ hp (by positivity),one_mul,mul_comm]
  exact ((mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_lt h).trans_le
    (by linarith [(abs_le.mp hb).1])

def Test (N n : ℕ) : Prop := Window N n ∧ Margin E n ∧ Margin F n

theorem certified {N n : ℕ} (h : Test N n) :
    relError E n < 1 / (n:ℝ)^2 ∧ relError F n < 1 / (n:ℝ)^2 :=
  ⟨sound h.1 h.2.1,sound h.1 h.2.2⟩

theorem eventual_margin {U : ℕ → ℝ}
    (hu : (fun n => actual n - U n) =O[atTop] remainderScale) :
    ∀ᶠ n in atTop, Margin U n := by
  have hd : radiusAt 1 9 =O[atTop] remainderScale := by
    have hr := Deep.remainder_rate 9
    rw [Deep.recover_scale] at hr
    unfold radiusAt
    simpa only [Nat.cast_one,one_mul] using hr.add (z_rate Circle.truncation)
  have hl : (fun n => actual n - Deep.localSum 9 n) =O[atTop] remainderScale := by
    simpa only [Deep.recover_scale] using Deep.localization 9 (by decide)
  have diff : (fun n => Deep.localSum 9 n - U n) =O[atTop] remainderScale := by
    simpa only [sub_sub_sub_cancel_left] using hu.sub hl
  let f (n : ℕ) := actual n - (2*radiusAt 1 9 n + |Deep.localSum 9 n - U n| +
    |actual n - Deep.localSum 9 n|)
  have hf : (fun n => actual n - f n) =O[atTop] remainderScale := by
    simpa only [f,sub_sub_cancel] using
      (((hd.const_mul_left 2).add (isBigO_abs_left.mpr diff)).add (isBigO_abs_left.mpr hl))
  have he := strict_target (relative_rate hf (leadingLower_of_localization estimates.localization))
  filter_upwards [he,eventually_ge_atTop (1:ℕ),ready 9] with n h hn hr
  have ha : 0 < actual n := Nat.cast_pos.mpr (a_pos hn)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 ≤ radiusAt 1 9 n := by
    rw [radiusAt,Nat.cast_one,one_mul]
    have h0 : 0 ≤ Deep.remainder 9 n := by
      have hw := Deep.window_all hr.large hr.size hr.depth
      letI : NeZero n := ⟨by omega⟩
      have hm := Deep.duplicate_bound (Euler.radius n) (fun d => (hw d).1) (fun d => (hw d).2)
        (fun d => Euler.radius_mem (NeZero.pos n) (mem_Icc.mp (mem_filter.mp d.property).1).1)
      unfold Deep.remainder
      exact add_nonneg (by unfold Deep.omitted; positivity) ((Nat.cast_nonneg _).trans hm)
    exact add_nonneg h0 (div_nonneg (zpos _).le (by positivity))
  have h' := (le_abs_self _).trans_lt h
  rw [relError,div_lt_div_iff₀ ha (by positivity),one_mul] at h'
  simp only [f,sub_sub_cancel] at h'
  have hs : 1 ≤ (n:ℝ)^2 := one_le_pow₀ h1
  unfold Margin
  linarith [le_abs_self (actual n - Deep.localSum 9 n),
    mul_le_mul_of_nonneg_right hs hp,
    mul_le_mul_of_nonneg_right hs (abs_nonneg (actual n - Deep.localSum 9 n)),
    mul_le_mul_of_nonneg_right (le_abs_self (2*radiusAt 1 9 n + |Deep.localSum 9 n - U n| +
      |actual n - Deep.localSum 9 n|)) (sq_nonneg (n:ℝ))]

/-- A numerical onset hypothesis. Its tests contain no values of a. -/
def Onset (N : ℕ) : Prop :=
  10000 ≤ N ∧ ∀ m ≥ N, Coarse N m ∧ Ready 9 m ∧ Strong m ∧ Margin E m ∧ Margin F m

theorem onset : ∀ᶠ N in atTop, Onset N := by
  have hF := Deep.coarse.add ((Deep.remainder_rate 1).trans Deep.coarse_err)
  obtain ⟨B,_,hb⟩ := isBigO_iff'.mp hF
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((ready 1).and
    (hb.and ((ready 9).and (strong.and ((eventual_margin absolute_bounds.1).and
      (eventual_margin absolute_bounds.2))))))
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (10000:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (2*B))]
    with N hN hbase hB
  refine ⟨hbase,fun m hm => ?_⟩
  obtain ⟨ha,hh,rest⟩ := hM m (hN.trans hm)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (zpos m)] at hh
  change 2*B < (N:ℝ) at hB
  refine ⟨⟨ha,?_⟩,rest⟩
  linarith [mul_lt_mul_of_pos_right hB (zpos m),le_abs_self (Deep.localSum 1 m + Deep.remainder 1 m)]

theorem test_of_onset {N n : ℕ} (h : Onset N) (hn : N^4 ≤ n) : Test N n := by
  have hN : N ≤ n := (Nat.le_self_pow (by decide : 4≠0) N).trans hn
  obtain ⟨_,hr,hs,he,hf⟩ := h.2 n hN
  exact ⟨⟨h.1,hn,fun m hm _ => (h.2 m hm).1,hr,hs⟩,he,hf⟩

theorem transfer {N : ℕ} (h : Onset N) :
    ∀ n ≥ N^4, relError E n < 1 / (n:ℝ)^2 ∧ relError F n < 1 / (n:ℝ)^2 :=
  fun _ hn => certified (test_of_onset h hn)

/-- The same base works for every sufficiently large input. -/
theorem complete : ∃ N : ℕ, ∀ᶠ n in atTop, Test N n := by
  obtain ⟨N,hN⟩ := onset.exists
  exact ⟨N,(eventually_ge_atTop (N^4)).mono fun _ hn => test_of_onset hN hn⟩

def start (n : ℕ) := Nat.sqrt (Nat.sqrt n)

theorem automatic : ∀ᶠ n in atTop, Test (start n) n := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp onset
  filter_upwards [eventually_ge_atTop ((M*M)*(M*M))] with n hn
  have h : M ≤ start n := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hn)
  apply test_of_onset (hM _ h)
  rw [show 4=2*2 from rfl,pow_mul,sq,sq]
  exact Nat.le_sqrt.mp (Nat.le_sqrt.mp (le_refl (start n)))

end
end A002956.Certificate
