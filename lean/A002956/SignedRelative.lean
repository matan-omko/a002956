import A002956.SignedMain
import A002956.SignedCancel
import A002956.Minimax

namespace A002956.Power
open Filter Topology Asymptotics Finset
noncomputable section

/-- Signed error as a proportion of the true count. -/
def signedRelative (b : Bool) (K n : ℕ) :=
  (actual n - signedApprox b K n) / actual n

/-- Dividing by the true count preserves the first omitted term and its remainder order. -/
theorem relative_term {U A : ℕ → ℝ} {d : ℕ → ℕ} {p : ℕ}
    (hp : 0<p) (hA : Function.Periodic A p)
    (h : (fun n => normalized n - U n / Leading.main n - A n * x n^(d n))
      =O[atTop] (fun n => x n^(d n+1))) :
    (fun n => (actual n - U n) / actual n - A n * x n^(d n))
      =O[atTop] (fun n => x n^(d n+1)) := by
  obtain ⟨a,ha⟩ := exists_local
  have hx : (fun n => normalized n - 1) =O[atTop] x := by
    simpa only [trunc,Nat.zero_add,sum_range_one,ha.C_zero,pow_zero,mul_one,pow_one] using ha.good 0
  have ht := ((periodic_mul hp hA (fun n => x n^(d n))).mul hx).congr_right
    (fun n => (pow_succ (x n) (d n)).symm)
  have hi := (normalized_limit.inv₀ one_ne_zero).isBigO_one ℝ
  apply ((h.sub ht).mul hi).congr' _ (Eventually.of_forall fun _ => mul_one _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hm := positive_main hn
  have hp : 0 < actual n := Nat.cast_pos.mpr (a_pos hn)
  simp only [normalized]
  field_simp
  ring

theorem signed_relative (b : Bool) (K : ℕ) :
    (fun n => signedRelative b K n - signedProfile b K n * x n^(K+1))
      =O[atTop] (fun n => x n^(K+2)) := by
  obtain ⟨q,hq,hper⟩ := row_periodic (K+2) (signedCoeff b K)
  exact relative_term (U:=signedApprox b K) (d:=fun _ => K+1)
    hq hper (signed_main b K)

/-- The data needed to locate the first surviving term. The two equivalences
encode separation of the active divisor weights. Recurrence is needed only at
one, since nonvanishing persists under taking multiples. -/
structure DivisorProfile where
  U : ℕ → ℕ → ℝ
  D : ℕ → ℕ → ℝ
  active : ℕ → ℕ → Prop
  zero_iff : ∀ K n, D K n = 0 ↔ ∀ g ∈ Icc 1 (K+2), active K g → ¬g ∣ n
  eq_iff : ∀ K n m, D K n = D K m ↔ ∀ g ∈ Icc 1 (K+2), active K g → w g n = w g m
  diagonal : ∀ K, active K (K+2)
  recurring : ∀ K, ∃ j ≥ K, D j 1 ≠ 0
  skip : ∀ {K n}, D K n = 0 → U K n = U (K+1) n
  leading : ∀ K, (fun n => (actual n - U K n) / actual n - D K n * x n^(K+1))
      =O[atTop] (fun n => x n^(K+2))

def DivisorProfile.relative (b : DivisorProfile) (K n : ℕ) := (actual n - b.U K n) / actual n

theorem DivisorProfile.periodic (b : DivisorProfile) (K : ℕ) :
    ∃ p : ℕ, 0 < p ∧ Function.Periodic (b.D K) p := by
  refine ⟨∏ g ∈ Icc 1 (K+2), g * rad g, Finset.prod_pos ?_, ?_⟩
  · exact fun g hg => Nat.mul_pos (mem_Icc.mp hg).1 (rad_pos g)
  · intro n
    exact (b.eq_iff K _ _).mpr fun g hg _ =>
      (w_periodic_iff (mem_Icc.mp hg).1).mpr (dvd_prod_of_mem (fun g => g * rad g) hg) n

private theorem prog_top (r : ℕ) {p : ℕ} (hp : 0<p) :
    Tendsto (fun i : ℕ => p*i+r) atTop atTop :=
  tendsto_atTop_mono (fun i => (Nat.le_mul_of_pos_left i hp).trans
    (Nat.le_add_right _ _)) tendsto_id

/-- On any arithmetic progression the scaled error converges precisely when
the periodic coefficient is constant there, and then to that constant. -/
theorem signed_relative_limit_profile_iff (b : DivisorProfile) (K r : ℕ) {p : ℕ} (hp : 0<p) (c : ℝ) :
    Tendsto (fun i : ℕ => b.relative K (p*i+r) / x (p*i+r)^(K+1)) atTop (𝓝 c) ↔
      ∀ i : ℕ, b.D K (p*i+r) = c := by
  have he : Tendsto (fun i : ℕ => b.relative K (p*i+r) / x (p*i+r)^(K+1) -
      b.D K (p*i+r)) atTop (𝓝 0) := by
    have ht := ((b.leading K).trans_isLittleO
      (next_power_small (K+1))).tendsto_div_nhds_zero
    apply (ht.comp (prog_top r hp)).congr'
    filter_upwards [(prog_top r hp).eventually (eventually_gt_atTop (0:ℕ))] with i hi
    have hx : 0 < x (p*i+r) := by unfold x; positivity
    rw [DivisorProfile.relative,Function.comp_apply,sub_div,mul_div_cancel_right₀ _ (pow_pos hx _).ne']
  constructor
  · intro h i
    obtain ⟨q,hq,hper⟩ := b.periodic K
    have hs := (h.sub he).comp (prog_top i hq)
    rw [sub_zero] at hs
    have hh : Tendsto (fun _ : ℕ => b.D K (p*i+r)) atTop (𝓝 c) := by
      apply hs.congr
      intro j
      simp only [Function.comp_apply,sub_sub_cancel]
      rw [show p*(q*j+i)+r = p*i+r+(j*p)*q by ring]
      exact hper.nat_mul (j*p) (p*i+r)
    exact tendsto_nhds_unique tendsto_const_nhds hh
  · intro hc
    have ht := he.add_const c
    rw [zero_add] at ht
    exact ht.congr fun i => by rw [hc,sub_add_cancel]

/-- All periods of the signed profile along an arbitrary progression. -/
theorem signedProfile_affine_periodic_iff (b : DivisorProfile) (K d r p : ℕ) :
    Function.Periodic (fun i => b.D K (d*i+r)) p ↔
      ∀ g ∈ Icc 1 (K+2), b.active K g → g.gcd d ∣ r → g*rad g ∣ d*p := by
  constructor
  · intro h g hg ha
    exact (w_affine_periodic_iff (mem_Icc.mp hg).1 d r p).mp fun n =>
      (b.eq_iff K _ _).mp (h n) g hg ha
  · intro h n
    exact (b.eq_iff K _ _).mpr fun g hg ha =>
      (w_affine_periodic_iff (mem_Icc.mp hg).1 d r p).mpr (h g hg ha) n

/-- The scaled error converges exactly when each active, visible weight
has period dividing the stride. Its limit is then the value at the offset. -/
theorem signed_relative_limit_iff (b : DivisorProfile) (K r : ℕ) {p : ℕ} (hp : 0<p) (c : ℝ) :
    Tendsto (fun i : ℕ => b.relative K (p*i+r) / x (p*i+r)^(K+1)) atTop (𝓝 c) ↔
      b.D K r = c ∧
      ∀ g ∈ Icc 1 (K+2), b.active K g → g.gcd p ∣ r → g*rad g ∣ p := by
  rw [signed_relative_limit_profile_iff b K r hp]
  have he := signedProfile_affine_periodic_iff b K p r 1
  rw [mul_one] at he
  rw [←he]
  constructor
  · intro h
    exact ⟨by simpa using h 0,fun i => (h (i+1)).trans (h i).symm⟩
  · rintro ⟨hr,h⟩ i
    simpa using (h.nat_mul i 0).trans (by simpa using hr)

/-- A progression gains an order exactly when it avoids every active divisor. -/
theorem signed_relative_little_iff (b : DivisorProfile) (K r : ℕ) {p : ℕ} (hp : 0<p) :
    (fun i : ℕ => b.relative K (p*i+r)) =o[atTop] (fun i => x (p*i+r)^(K+1)) ↔
      ∀ g ∈ Icc 1 (K+2), b.active K g → ¬g.gcd p ∣ r := by
  have hz : ∀ᶠ i : ℕ in atTop, x (p*i+r)^(K+1) = 0 → b.relative K (p*i+r) = 0 := by
    filter_upwards [(prog_top r hp).eventually (eventually_gt_atTop (0:ℕ))] with i hi
    have hx : 0 < x (p*i+r) := by unfold x; positivity
    exact fun h => ((pow_pos hx _).ne' h).elim
  rw [isLittleO_iff_tendsto' hz,signed_relative_limit_profile_iff b K r hp]
  simp only [b.zero_iff]
  constructor
  · intro h g hg ha hd
    obtain ⟨i,hi⟩ := (visible_iff (mem_Icc.mp hg).1 p r).mpr hd
    exact h i g hg ha hi
  · intro h i g hg ha hd
    exact h g hg ha ((Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right g p) i)).mp
      ((Nat.gcd_dvd_left g p).trans hd))

/-- Whenever the leading term vanishes on a progression the whole next
quarter-power is gained, with no intermediate rates of decay. -/
theorem signed_relative_order_iff (b : DivisorProfile) (K r : ℕ) {p : ℕ} (hp : 0<p) :
    (fun i : ℕ => b.relative K (p*i+r)) =O[atTop] (fun i => x (p*i+r)^(K+2)) ↔
      ∀ g ∈ Icc 1 (K+2), b.active K g → ¬g.gcd p ∣ r := by
  rw [←signed_relative_little_iff b K r hp]
  constructor
  · exact fun h => h.trans_isLittleO ((next_power_small (K+1)).comp_tendsto (prog_top r hp))
  · intro h
    have hz := (signed_relative_limit_profile_iff b K r hp 0).mp h.tendsto_div_nhds_zero
    refine ((b.leading K).comp_tendsto (prog_top r hp)).congr_left ?_
    intro i
    simp only [DivisorProfile.relative,Function.comp_apply,hz,zero_mul,sub_zero]

end
end A002956.Power
