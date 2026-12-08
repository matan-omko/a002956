import A002956.PowerLift
import A002956.PowerCoefficients
import A002956.PowerLocal
import A002956.PowerSharp
import A002956.PowerArithmetic

namespace A002956.Power
open Finset Filter Asymptotics Topology
noncomputable section

variable {a : ℕ → ℕ → ℝ}

theorem Local.good (ha : Local a) : Good normalized (C a) := by
  intro K
  have he := transfer (P:=partitionPart) (a:=a) (K:=K) (L:=K+1) le_rfl
    (fun g hg => ha g (mem_Icc.mp hg).1 _) (fun g hg hu => (not_le.mpr hg hu).elim)
  exact ((normalized_series K).add he).congr_left fun n => sub_add_sub_cancel _ _ _

theorem periodic_family (b : ℕ → ℕ → ℝ) (k : ℕ) :
    ∃ p : ℕ, 0<p ∧ Function.Periodic (C b k) p :=
  ⟨_,period_pos k,C_periodic b k⟩

theorem canonical : ∃! c : ℕ → ℕ → ℝ,
    Good normalized c ∧ ∀ k, ∃ p : ℕ, 0<p ∧ Function.Periodic (c k) p := by
  obtain ⟨a,ha⟩ := exists_local
  exact ⟨C a,⟨ha.good,periodic_family a⟩,fun b hb =>
    hb.1.unique ha.good hb.2 (periodic_family a)⟩

theorem Local.sharp (ha : Local a) (K : ℕ) (r : ℝ) :
    ¬ (fun n => normalized n - trunc (C a) K n - r*x n^(K+1))
      =o[atTop] (fun n => x n^(K+1)) :=
  ha.good.sharp K r (period_pos _) (C_periodic _ _) (ha.nonconstant (Nat.succ_pos _) r)

/-- Expand an approximation one order beyond its designed precision.
Its new diagonal entry is zero because the (K+2)nd row is absent. -/
theorem probe_fit (K : ℕ) (P : ℕ → ℕ → ℝ) (hp : P=partitionPart ∨ P=Deep.elementary (K+1)) :
    ∃ b : ℕ → ℕ → ℝ, (∀ g, (K+1 < g → b g = 0) ∧
      (g ∈ Icc 1 (K+1) → Fit (frozen P (K+1) g) (b g) ((K+2-g)/2))) ∧
      (fun n => Deep.series (K+1) P n / Leading.main n - trunc (C b) (K+1) n)
        =O[atTop] (fun n => x n ^ (K+2)) := by
  have hf (g : ℕ) : ∃ v : ℕ → ℝ, (K+1 < g → v = 0) ∧
      (g ∈ Icc 1 (K+1) → Fit (frozen P (K+1) g) v ((K+2-g)/2)) := by
    by_cases hg : g ∈ Icc 1 (K+1)
    · have he : ∃ v, Fit (frozen P (K+1) g) v ((K+2-g)/2) := by
        rcases hp with rfl|rfl
        · exact frozen_partition (mem_Icc.mp hg).1 _ _
        · exact frozen_elementary (mem_Icc.mp hg).1 _ _
      obtain ⟨v,hv⟩ := he
      exact ⟨v,fun h => (not_le.mpr h (mem_Icc.mp hg).2).elim,fun _ => hv⟩
    · exact ⟨0,fun _ => rfl,fun h => (hg h).elim⟩
  choose b hb using hf
  exact ⟨b,hb,
    transfer (Nat.le_succ _) (fun g => (hb g).2) (fun g hg _ => (hb g).1 hg)⟩

theorem probe (K : ℕ) (P : ℕ → ℕ → ℝ) (hp : P=partitionPart ∨ P=Deep.elementary (K+1)) :
    ∃ b : ℕ → ℕ → ℝ, b (K+2) 0 = 0 ∧
      (fun n => Deep.series (K+1) P n / Leading.main n - trunc (C b) (K+1) n)
        =O[atTop] (fun n => x n ^ (K+2)) := by
  obtain ⟨b,hb,he⟩ := probe_fit K P hp
  exact ⟨b,by rw [(hb (K+2)).1 (by omega)]; rfl,he⟩

/-- Two approximations agreeing through degree K differ at the next degree
by the difference of their next coefficients. -/
theorem Local.probe_term (ha : Local a) (K : ℕ) (P : ℕ → ℕ → ℝ)
    (hp : P=partitionPart ∨ P=Deep.elementary (K+1)) {b : ℕ → ℕ → ℝ}
    (he : (fun n => Deep.series (K+1) P n / Leading.main n - trunc (C b) (K+1) n)
      =O[atTop] (fun n => x n ^ (K+2))) :
    (fun n => normalized n - Deep.series (K+1) P n / Leading.main n -
      (C a (K+1) n - C b (K+1) n) * x n^(K+1)) =O[atTop] (fun n => x n^(K+2)) := by
  have h₀ : (fun n => normalized n - Deep.series (K+1) P n / Leading.main n)
      =O[atTop] (fun n => x n ^ (K+1)) := by
    rcases hp with rfl|rfl
    · exact normalized_series K
    · exact normalized_elementary K
  have h₁ := lower_little (Nat.le_succ K) (periodic_family b)
    (he.trans_isLittleO (next_power_small (K+1)))
  have ht := ((h₀.trans_isLittleO (next_power_small K)).add h₁).congr
    (fun n => sub_add_sub_cancel _ _ _) (fun _ => rfl)
  have hlow {k : ℕ} (hk : k≤K) := ha.good.unique_le K ht (periodic_family a) (periodic_family b) hk
  apply ((ha.good (K+1)).sub he).congr_left
  intro n
  have hs : trunc (C a) K n = trunc (C b) K n := by
    exact sum_congr rfl fun k hk => by rw [hlow (Nat.le_of_lt_succ (mem_range.mp hk))]
  have add (c : ℕ → ℕ → ℝ) : trunc c (K+1) n = trunc c K n + c (K+1) n * x n^(K+1) :=
    sum_range_succ _ _
  rw [add,add,hs]
  ring

theorem Local.residual (ha : Local a) (K : ℕ) (P : ℕ → ℕ → ℝ)
    (hp : P=partitionPart ∨ P=Deep.elementary (K+1)) :
    ∃ b : ℕ → ℕ → ℝ, b (K+2) 0 = 0 ∧
      Tendsto (fun n => (normalized n - Deep.series (K+1) P n / Leading.main n) /
        x n^(K+1) - (C a (K+1) n - C b (K+1) n)) atTop (𝓝 0) := by
  obtain ⟨b,hb,he⟩ := probe K P hp
  have hr := (ha.probe_term K P hp he).trans_isLittleO (next_power_small (K+1))
  refine ⟨b,hb,hr.tendsto_div_nhds_zero.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hx : 0 < x n := by unfold x; positivity
  rw [sub_div,mul_div_cancel_right₀ _ (pow_pos hx _).ne']

variable {b : ℕ → ℕ → ℝ}

/-- The top divisor remains visible in every period of the difference
whenever the second array has no contribution from that divisor. -/
theorem Local.residual_dvd (ha : Local a) (k : ℕ) (hb : b (k+1) 0 = 0) {p : ℕ}
    (h : Function.Periodic (fun n => C a k n - C b k n) p) :
    (k+1)*rad (k+1) ∣ p := by
  let u := fun g => weight a k g - weight b k g
  have htop : weight b k (k+1) = 0 := by simp [weight,amplitude,hb]
  have hu : u (k+1) ≠ 0 := by
    rw [show u (k+1) = weight a k (k+1) by simp [u,htop]]
    exact (ha.diagonal_pos k).ne'
  apply top_period (Nat.succ_pos k) u hu
  simpa only [u,sub_mul,sum_sub_distrib,C] using h

/-- The normalized first omitted term has a periodic limit profile.
Every period contains the full prime support of the newly appearing row. -/
theorem Local.residual_period (ha : Local a) (K : ℕ) (P : ℕ → ℕ → ℝ)
    (hp : P=partitionPart ∨ P=Deep.elementary (K+1)) :
    ∃ R : ℕ → ℝ, Function.Periodic R (period (K+1)) ∧
      (∀ p : ℕ, Function.Periodic R p → (K+2)*rad (K+2) ∣ p) ∧
      Tendsto (fun n => (normalized n - Deep.series (K+1) P n / Leading.main n) /
        x n^(K+1) - R n) atTop (𝓝 0) := by
  obtain ⟨b,hb,he⟩ := ha.residual K P hp
  refine ⟨fun n => C a (K+1) n - C b (K+1) n,?_,
    fun _ h => ha.residual_dvd (K+1) hb h,he⟩
  exact (C_periodic a (K+1)).sub (C_periodic b (K+1))

end
end A002956.Power
