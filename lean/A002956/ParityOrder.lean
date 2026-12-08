import A002956.FirstActiveOrder

namespace A002956.Power
open Filter Asymptotics Finset
noncomputable section

/-- Quarter-power exponent of the predicted error. -/
def parityOrder (K n : ℕ) := if Even K ∧ Odd n then K+2 else K+1

/-- The parity prediction is a two-sided estimate relative to the true count,
simultaneously for the partition formula and the elementary formula. -/
def ExactParity (K : ℕ) : Prop :=
  ∀ b : Bool, relError (signedApprox b K) =Θ[atTop] (fun n => x n ^ parityOrder K n)

/-- A periodic exponent of a power of x is determined by its asymptotic order. -/
theorem periodic_power_le {f g : ℕ → ℕ} {p : ℕ} (hp : 0<p)
    (hf : Function.Periodic f p) (hg : Function.Periodic g p)
    (h : (fun n => x n ^ f n) =O[atTop] (fun n => x n ^ g n)) (n : ℕ) :
    g n ≤ f n := by
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  have hx : Tendsto x atTop (nhds 0) := by simpa using (next_power_small 0).tendsto_div_nhds_zero
  have ht : Tendsto (fun i : ℕ => n+i*p) atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_mul_of_pos_right i hp).trans (Nat.le_add_left _ _)) tendsto_id
  obtain ⟨i,hi,h₁,h₂,h₃⟩ := (ht.eventually (hb.bound.and ((eventually_gt_atTop (0:ℕ)).and
    ((hx.eventually (gt_mem_nhds zero_lt_one)).and
      ((hx.const_mul C).eventually (gt_mem_nhds (by simp : C*(0:ℝ)<1))))))).exists
  have h₀ : 0<x (n+i*p) := by unfold x; positivity
  rw [show f (n+i*p) = f n from hf.nat_mul i n, show g (n+i*p) = g n from hg.nat_mul i n,
    Real.norm_of_nonneg (pow_pos h₀ _).le,
    Real.norm_of_nonneg (pow_pos h₀ _).le] at hi
  by_contra! hlt
  have hu := hi.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one h₀.le h₂.le (Nat.succ_le_of_lt hlt)) hC.le)
  rw [pow_succ',←mul_assoc] at hu
  exact (not_lt_of_ge hu) (mul_lt_of_lt_one_left (pow_pos h₀ _) h₃)

theorem formulaParity_iff_firstActive (b : DivisorProfile) (K : ℕ) :
    (relError (b.U K) =Θ[atTop] (fun n => x n ^ parityOrder K n)) ↔
      ∀ n, firstActive b K n + 1 = parityOrder K n := by
  constructor
  · intro h n
    obtain ⟨p,hp,ha,_⟩ := firstActive_periodic b K
    have hJ : Function.Periodic (fun n => firstActive b K n + 1) (2*p) := by
      intro i; exact congrArg Nat.succ (ha.nat_mul 2 i)
    have hP : Function.Periodic (parityOrder K) (2*p) := by
      intro i; simp only [parityOrder,Nat.odd_iff,show (i+2*p)%2=i%2 by omega]
    have ht := (firstActive_theta b K).symm.trans h
    exact le_antisymm (periodic_power_le (by omega) hP hJ ht.2 n)
      (periodic_power_le (by omega) hJ hP ht.1 n)
  · intro h
    simpa only [h] using firstActive_theta b K

theorem exactParity_iff_firstActive (K : ℕ) :
    ExactParity K ↔ ∀ (b : Bool) n, firstActive b K n + 1 = parityOrder K n :=
  forall_congr' fun b => formulaParity_iff_firstActive b K

theorem parityOrder_le (b : Bool) (K n : ℕ) : parityOrder K n ≤ firstActive b K n + 1 := by
  have hk := (firstActive_spec b K n).1
  unfold parityOrder
  split
  · next h =>
    have hs : signedProfile b K n = 0 := by
      rw [signedProfile_zero_iff]
      intro g hg ha hd
      obtain ⟨_,hu⟩ := mem_Icc.mp hg
      have hp := ha.1
      simp only [Nat.even_iff,Nat.odd_iff] at h
      have : 2 ∣ n := dvd_trans (show 2 ∣ g by omega) hd
      omega
    have hne := mt (firstActive_eq_self_iff b K n).mp (not_not.mpr hs)
    omega
  · omega

/-- The elementary truncation needs only row one. The partition
truncation at even orders additionally tests row two. -/
theorem firstActive_parity_iff (b : Bool) (K : ℕ) :
    (∀ n, firstActive b K n + 1 = parityOrder K n) ↔ Deep.coeff 1 ((K+2)/2) ≠ 0 ∧
      (b = false → Even K → Deep.coeff 2 (K/2) ≠ 0) := by
  constructor
  · intro h
    constructor
    · have hc := (firstActive_one b K).1.2.2
      have he := h 1
      simp only [parityOrder,show Odd 1 by decide,and_true,Nat.even_iff] at he
      rw [show (K+2)/2=(firstActive b K 1+1)/2 by split at he <;> omega]
      exact hc
    · rintro rfl he
      apply (signedProfile_partition_even_iff he).mp
      intro n
      have h0 : signedProfile false K n ≠ 0 ↔ firstActive false K n = K :=
        (firstActive_eq_self_iff false K n).symm
      have hh := h n
      simp only [parityOrder,he,true_and,Nat.odd_iff] at hh
      rw [←not_iff_not,←ne_eq,h0,Nat.odd_iff]
      split at hh <;> omega
  · rintro ⟨hc,hd⟩ n
    apply le_antisymm _ (parityOrder_le b K n)
    unfold parityOrder
    by_cases he : Even K
    · by_cases hn : Odd n
      · rw [if_pos ⟨he,hn⟩]
        exact Nat.succ_le_succ (firstActive_le b K n (by omega)
          (signedProfile_ne_of_odd (Nat.odd_iff.mpr (by rw [Nat.even_iff] at he; omega)) hc b n))
      rw [if_neg (by simp [hn]),Nat.succ_le_succ_iff]
      apply firstActive_le b K n le_rfl
      cases b
      · exact mt (((signedProfile_partition_even_iff he).mpr (hd rfl he)) n).mp hn
      · exact mt (signedProfile_elementary_even he n).mp hn
    · rw [if_neg (by simp [he]),Nat.succ_le_succ_iff]
      rw [show (K+2)/2=(K+1)/2 by rw [Nat.even_iff] at he; omega] at hc
      exact firstActive_le b K n le_rfl (signedProfile_ne_of_odd (Nat.not_even_iff_odd.mp he) hc b n)

theorem formulaParity_iff (b : Bool) (K : ℕ) :
    (relError (signedApprox b K) =Θ[atTop] (fun n => x n ^ parityOrder K n)) ↔
      Deep.coeff 1 ((K+2)/2) ≠ 0 ∧ (b = false → Even K → Deep.coeff 2 (K/2) ≠ 0) :=
  (formulaParity_iff_firstActive b K).trans (firstActive_parity_iff b K)

theorem exactParity_iff (K : ℕ) :
    ExactParity K ↔ Deep.coeff 1 ((K+2)/2) ≠ 0 ∧
      (Even K → Deep.coeff 2 (K/2) ≠ 0) := by
  simp only [ExactParity,formulaParity_iff]
  exact ⟨fun h => ⟨(h false).1,(h false).2 rfl⟩,fun h _ => ⟨h.1,fun _ => h.2⟩⟩

/-- The all-orders analytic assertion reduces exactly to nonvanishing
of two rational coefficient sequences. -/
theorem all_exactParity_iff :
    (∀ K, ExactParity K) ↔ ∀ j, Deep.coeff 1 j ≠ 0 ∧ Deep.coeff 2 j ≠ 0 := by
  simp only [exactParity_iff]
  constructor
  · intro h j
    constructor
    · by_cases hj : j=0
      · exact hj.symm ▸ signed_const_ne (by decide)
      simpa only [show (2*j-1+2)/2 = j by omega] using (h (2*j-1)).1
    · simpa using (h (2*j)).2 (even_two_mul _)
  · exact fun h K => ⟨(h _).1,fun _ => (h _).2⟩

end
end A002956.Power
