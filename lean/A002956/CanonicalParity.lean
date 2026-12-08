import A002956.ParityOrder
import A002956.IndividualSeparation

/-! # Exact parity at every order of the canonical power expansion -/
namespace A002956.Power
open Filter Finset Asymptotics Specialize
noncomputable section
variable {a : ℕ → ℕ → ℝ}

/-- The canonical expansion has no missing degrees beyond the parity obstruction. -/
theorem Local.omitted_C_zero_iff (ha : Local a) (K n : ℕ) :
    C a (K+1) n = 0 ↔ Even K ∧ Odd n := by
  rw [C,ha.individual_independent _ (fun g => w g n) (fun g => w_alg g n),
    Nat.even_iff,Nat.odd_iff]
  constructor
  · intro h
    have h₁ := mt (h 1 (mem_Icc.mpr (by omega)))
      ((w_ne_zero_iff_dvd (by decide : 0<1) n).mpr (one_dvd n))
    have hk : K%2=0 := by omega
    have h₂ : ¬2 ∣ n := fun hd => (w_ne_zero_iff_dvd (by decide : 0<2) n).mpr hd
      (h 2 (mem_Icc.mpr (by omega)) (by omega))
    omega
  · rintro ⟨hk,hn⟩ g hg hp
    have := mem_Icc.mp hg
    apply w_of_not_dvd
    intro hd
    have : 2 ∣ n := dvd_trans (show 2 ∣ g by omega) hd
    omega

/-- The periodic polynomial is the same divisor construction with every
parity-eligible row active. -/
def Local.powerProfile (ha : Local a) : DivisorProfile where
  U := Diagonal.periodic (C a)
  D K := C a (K+1)
  active K g := (K+2-g)%2=0
  zero_iff K n := by
    rw [C,ha.individual_independent _ (fun g => w g n) (fun g => w_alg g n)]
    exact ⟨fun h g hg he hd => (w_ne_zero_iff_dvd (mem_Icc.mp hg).1 n).mpr hd (h g hg he),
      fun h g hg he => w_of_not_dvd (h g hg he)⟩
  eq_iff K := ha.individual_eq_iff (K+1)
  diagonal K := by omega
  recurring K := by
    refine ⟨2*K+1,by omega,?_⟩
    rw [ne_eq,ha.omitted_C_zero_iff,Nat.even_iff]
    omega
  skip := by
    intro K n h
    simp only [Diagonal.periodic,trunc,sum_range_succ _ (K+1),h,zero_mul,add_zero]
  leading K := by
    obtain ⟨p,hp,h⟩ := periodic_family a (K+1)
    apply relative_term (U:=Diagonal.periodic (C a) K) (d:=fun _ => K+1) hp h
    apply (ha.good (K+1)).congr' _ (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Diagonal.periodic,mul_div_cancel_left₀ _ (positive_main hn).ne',
      trunc,sum_range_succ,←sub_sub]
    rfl

theorem Local.canonical_first (ha : Local a) (K n : ℕ) :
    firstActive ha.powerProfile K n + 1 = parityOrder K n := by
  have hs : firstActive ha.powerProfile K n = K ↔ ¬(Even K ∧ Odd n) :=
    (firstActive_eq_self_iff _ _ _).trans (not_congr (ha.omitted_C_zero_iff K n))
  unfold parityOrder
  split
  · next h =>
    have hi := (firstActive_spec ha.powerProfile K n).1
    have hu : firstActive ha.powerProfile K n ≤ K+1 :=
      firstActive_le _ _ _ (by omega) (show C a (K+1+1) n ≠ 0 by
        rw [ne_eq,ha.omitted_C_zero_iff]
        simp only [Nat.even_iff] at h ⊢
        omega)
    have hne : firstActive ha.powerProfile K n ≠ K := fun hh => hs.mp hh h
    omega
  · next h => rw [hs.mpr h]

theorem Local.canonical_signed (ha : Local a) (K : ℕ) :
    (fun n => (actual n - Leading.main n * trunc (C a) K n) / actual n -
      C a (parityOrder K n) n * x n ^ parityOrder K n)
      =O[atTop] (fun n => x n ^ (parityOrder K n + 1)) := by
  simp only [← ha.canonical_first]
  exact firstActive_expansion ha.powerProfile K

theorem Local.canonical_parity (ha : Local a) (K : ℕ) :
    relError (fun n => Leading.main n * trunc (C a) K n)
      =Θ[atTop] (fun n => x n ^ parityOrder K n) := by
  simp only [← ha.canonical_first]
  exact firstActive_theta ha.powerProfile K

/-- The joint period in the polynomial case uses every row through K+3
when K is even, and only odd rows through K+2 otherwise. -/
theorem Local.canonical_jointRows (ha : Local a) (K : ℕ) :
    jointRows ha.powerProfile K =
      if Even K then Icc 1 (K+3) else (Icc 1 (K+2)).filter Odd := by
  classical
  ext g
  rw [mem_jointRows]
  have hf := ha.canonical_first K g
  change g ∈ Icc 1 (firstActive ha.powerProfile K g + 2) ∧
    (firstActive ha.powerProfile K g+2-g)%2=0 ↔ _
  simp only [parityOrder,Nat.even_iff,Nat.odd_iff] at hf
  split <;> simp only [mem_filter,mem_Icc,Nat.odd_iff] <;>
    simp only [Nat.even_iff] at * <;> split at hf <;> omega

end
end A002956.Power
