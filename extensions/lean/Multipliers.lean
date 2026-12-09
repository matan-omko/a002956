import Projection

/-! # Unital multipliers are mixtures of divisor projections

Every symbol has a signed representation on each finite divisor set. A single
positive test at d times the radical of the box detects the sign of the mass
at d. Thus contractivity is independent of the peak and tail parameters.
-/
namespace Minimax.Dictionary
open Finset
noncomputable section
variable (D : Dictionary) {u r : ℕ → ℝ} {m d j : ℕ}

/-- A coordinate multiplier is tested on every finite row polynomial. -/
def ContractiveMultiplier (u : ℕ → ℝ) : Prop :=
  ∀ (t : Finset ℕ), 0 ∉ t → ∀ (v : ℕ → ℝ) (C : ℝ),
    (∀ n, |∑ d ∈ t, v d * D.w d n| ≤ C) →
    ∀ n, |∑ d ∈ t, u d * (v d * D.w d n)| ≤ C

/-- On each finite divisor set the symbol is the divisibility survival
function of a nonnegative measure. For unital symbols its mass is one. -/
def Mixture (u : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ r : ℕ → ℝ, (∀ d, d ∣ m → 0 ≤ r d) ∧
    ∀ d, d ∣ m → (∑ j ∈ m.divisors, if d ∣ j then r j else 0) = u d

def Survival (m : ℕ) (r : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ m.divisors, if d ∣ j then r j else 0

/-- Upper triangular substitution on the divisors of m. -/
theorem signed_mixture (hm : 0 < m) (u : ℕ → ℝ) :
    ∃ r : ℕ → ℝ, ∀ d, d ∣ m → Survival m r d = u d := by
  have aux (k : ℕ) : ∃ r : ℕ → ℝ, ∀ d, d ∣ m → m < d+k → Survival m r d = u d := by
    induction k with
    | zero =>
      exact ⟨0,fun d hd h => False.elim (not_lt.mpr (Nat.le_of_dvd hm hd) h)⟩
    | succ k ih =>
      obtain ⟨r,hr⟩ := ih
      let j := m-k
      by_cases hj : j ∣ m
      · let c := u j - Survival m r j
        let s := fun i => r i + if i = j then c else 0
        refine ⟨s,fun d hd h => ?_⟩
        have hi : j ∈ m.divisors := Nat.mem_divisors.mpr ⟨hj,hm.ne'⟩
        have upd : Survival m s d = Survival m r d + if d ∣ j then c else 0 := by
          unfold Survival s
          simp only [ite_add_zero, ← Finset.sum_add_distrib]
          rw [← Finset.sum_ite_eq' m.divisors j (fun i => if d ∣ i then c else 0) |>.trans
            (if_pos hi), ← Finset.sum_add_distrib]
          apply sum_congr rfl
          intro i _
          split_ifs <;> simp
        rw [upd]
        split
        · next hdiv =>
          have he : d = j := by
            have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hj hm) hdiv
            unfold j at *
            omega
          rw [he]
          exact add_sub_cancel _ _
        · next hdiv =>
          have hn : d ≠ m-k := fun he => hdiv (he ▸ dvd_refl _)
          rw [add_zero,hr d hd (by omega)]
      · exact ⟨r,fun d hd h => hr d hd (by
          have hn : d ≠ m-k := fun he => hj (by change m-k ∣ m; rwa [← he])
          omega)⟩
  obtain ⟨r,hr⟩ := aux (m+1)
  exact ⟨r,fun d hd => hr d hd (by omega)⟩

/-- The signed law on a divisor set is unique. -/
theorem survival_unique {s : ℕ → ℝ} (hm : 0 < m)
    (h : ∀ d, d ∣ m → Survival m r d = Survival m s d)
    (hd : d ∣ m) : r d = s d := by
  suffices aux : ∀ k a, a ∣ m → m-a = k → r a = s a from aux _ d hd rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a ha he
    have ha' := Nat.mem_divisors.mpr ⟨ha,hm.ne'⟩
    have heq := h a ha
    unfold Survival at heq
    rw [← add_sum_erase _ _ ha', ← add_sum_erase _ (fun j => if a ∣ j then s j else 0) ha',
      if_pos (dvd_refl a), if_pos (dvd_refl a)] at heq
    apply add_right_cancel (heq.trans _)
    congr 1
    apply sum_congr rfl
    intro i hi
    split
    · next hai =>
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      have him := (Nat.mem_divisors.mp hi).1
      have hi' := Nat.le_of_dvd hm him
      have ha'' := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos him hm) hai
      rw [ih (m-i) (by omega) i him rfl]
    · rfl

private def blend (m : ℕ) (r : ℕ → ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  ∑ j ∈ m.divisors, r j • D.project j

private theorem blend_apply (f : ℕ → ℝ) (n : ℕ) :
    D.blend m r f n = ∑ j ∈ m.divisors, r j * D.project j f n := by
  simp [blend,LinearMap.sum_apply,Finset.sum_apply]

private theorem blend_row (d : ℕ) :
    D.blend m r (D.w d) = Survival m r d • D.w d := by
  ext n
  rw [D.blend_apply,Survival, Pi.smul_apply,smul_eq_mul,sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [D.project_row (Nat.pos_of_mem_divisors hj)]
  split <;> simp

private theorem blend_sum {t : Finset ℕ} (ht : ∀ d ∈ t, d ∣ m)
    (hr : ∀ d, d ∣ m → Survival m r d = u d) (v : ℕ → ℝ) (n : ℕ) :
    D.blend m r (fun x => ∑ d ∈ t, v d * D.w d x) n =
      ∑ d ∈ t, u d * (v d * D.w d n) := by
  have h : (fun x => ∑ d ∈ t, v d * D.w d x) = ∑ d ∈ t, v d • D.w d := by
    ext
    simp [Finset.sum_apply]
  rw [h,map_sum,Finset.sum_apply]
  apply sum_congr rfl
  intro d hd
  rw [map_smul,D.blend_row,hr d (ht d hd),Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul,mul_left_comm]

private def spike (d x : ℕ) : ℝ := if x = d then 1 else 0
private def probe (m d : ℕ) := d * ∏ p ∈ m.primeFactors, p

/-- A proper multiple selects a prime row vanishing at d and peaking at the probe. -/
private theorem separating_row (hm : 0 < m) (hj : j ∣ m) (hd : d ∣ j) (hne : j ≠ d) :
    ∃ q, 0 < q ∧ q ∣ j ∧ ¬q ∣ d ∧ D.w q (probe m d) = D.w q q := by
  have dp := Nat.pos_of_dvd_of_pos (hd.trans hj) hm
  obtain ⟨b,rfl⟩ := hd
  obtain ⟨p,hp,hpb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 from fun he => hne (by rw [he,mul_one]))
  have hpm := Nat.mem_primeFactors.mpr ⟨hp,(dvd_mul_of_dvd_right hpb d).trans hj,hm.ne'⟩
  obtain ⟨e,a,ha,hda⟩ := Nat.exists_eq_pow_mul_and_not_dvd dp.ne' p hp.ne_one
  let t := ∏ q ∈ m.primeFactors.erase p, q
  have hpt : ¬p ∣ t := hp.coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mpr fun q hq =>
    hp.coprime_iff_not_dvd.mpr fun h =>
      (mem_erase.mp hq).1 ((Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.mp
        (mem_erase.mp hq).2).1).mp h).symm)
  have eq : probe m d = p^(e+1)*(a*t) := by
    rw [probe,hda,← mul_prod_erase m.primeFactors _ hpm,pow_succ]
    dsimp [t]
    ring
  refine ⟨p^(e+1),pow_pos hp.pos _,?_,?_,?_⟩
  · rw [pow_succ,hda]
    exact Nat.mul_dvd_mul (dvd_mul_right _ _) hpb
  · rw [pow_succ,hda,Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)]
    exact ha
  · rw [eq]
    apply D.peak hp (Nat.succ_pos e) (dvd_mul_right _ _)
    rw [pow_succ _ (e+1), Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _),hp.dvd_mul]
    exact not_or.mpr ⟨ha,hpt⟩

private theorem outside_spike (hm : 0 < m) (hj : j ∣ m) (hne : j ≠ d) :
    D.project j (spike d) (probe m d) = 0 := by
  have jp := Nat.pos_of_dvd_of_pos hj hm
  let n := probe m d
  by_cases hd : d ∣ j
  · obtain ⟨q,hq,hqj,hqd,he⟩ := D.separating_row hm hj hd hne
    have hb := D.project_bound jp n (D.w q + D.w q q • spike d) (D.w q q) (by
      intro i _
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,spike]
      split
      · next h => rw [h,D.zero hqd,mul_one,zero_add,abs_of_pos (D.diag hq)]
      · rw [mul_zero,add_zero]
        have ht := D.project_bound hq i (D.w q) (D.w q q) (fun k hk => by
          by_cases h : q ∣ k
          · rw [Nat.dvd_antisymm hk h,abs_of_pos (D.diag hq)]
          · rw [D.zero h,abs_zero]; exact (D.diag hq).le)
        rwa [D.project_row hq,if_pos dvd_rfl] at ht)
    simp only [map_add,map_smul,D.project_row jp,if_pos hqj,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,n,he] at hb
    have ht := (add_le_iff_nonpos_right _).mp (abs_le.mp hb).2
    exact le_antisymm (nonpos_of_mul_nonpos_right ht (D.diag hq))
      (D.project_nonneg jp _ (fun i _ => by simp [spike]; split <;> norm_num) _)
  · exact abs_nonpos_iff.mp (D.project_bound jp n (spike d) 0 fun i hi => by
      simp [spike,show i ≠ d from fun h => hd (h ▸ hi)])

private theorem at_spike (hd : 0 < d) (m : ℕ) :
    0 < D.project d (spike d) (probe m d) := by
  let n := probe m d
  have h := D.project_bound hd n (D.w d - D.w d d • spike d) 0 (fun i hi => by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,spike]
    split
    · next he => rw [he,mul_one,sub_self,abs_zero]
    · next he => rw [D.zero (fun h => he (Nat.dvd_antisymm hi h)),mul_zero,sub_zero,abs_zero])
  simp only [map_sub,map_smul,D.project_row hd,if_pos dvd_rfl,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,abs_nonpos_iff,sub_eq_zero] at h
  have hpos : 0 < D.w d n :=
    lt_of_le_of_ne (by
      have h' := D.project_nonneg hd (D.w d) (fun i hi => by
        by_cases he : d ∣ i
        · rw [Nat.dvd_antisymm hi he]; exact (D.diag hd).le
        · rw [D.zero he]) n
      rwa [D.project_row hd,if_pos dvd_rfl] at h')
      ((D.ne_zero_iff_dvd hd n).mpr (dvd_mul_right _ _)).symm
  rw [h] at hpos
  exact pos_of_mul_pos_right hpos (D.diag hd).le

private theorem masses_nonneg (hu : u 1 = 1) (h : D.ContractiveMultiplier u) (hm : 0 < m)
    (hr : ∀ d, d ∣ m → Survival m r d = u d) {d : ℕ} (hd : d ∣ m) : 0 ≤ r d := by
  let f := D.w 1 - spike d
  let n := probe m d
  have bound : |D.blend m r (D.project m f) n| ≤ 1 := by
    obtain ⟨t,v,ht,he⟩ := D.project_linear hm f
    have ht' : ∀ d ∈ t, d ∣ m := fun _ ha => ht ha
    rw [he,D.blend_sum ht' hr]
    apply h t (fun h0 => hm.ne' (zero_dvd_iff.mp (ht' 0 h0))) v 1
    intro x
    have hb := D.project_bound hm x f 1 (fun i _ => by simp [f,D.one,spike]; split <;> norm_num)
    rwa [he] at hb
  have ha : D.blend m r (D.project m f) n = D.blend m r f n := by
    rw [D.blend_apply,D.blend_apply]
    apply sum_congr rfl
    intro j hj
    have hh := D.project_gcd (Nat.pos_of_mem_divisors hj) hm
    rw [Nat.gcd_eq_left (Nat.mem_divisors.mp hj).1] at hh
    rw [← LinearMap.comp_apply,hh]
  have he : D.blend m r (spike d) n = r d * D.project d (spike d) n := by
    rw [D.blend_apply,sum_eq_single_of_mem d (Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩)]
    intro j hj hne
    rw [show n = probe m d from rfl,D.outside_spike hm (Nat.mem_divisors.mp hj).1 hne,mul_zero]
  rw [ha,show f = _ from rfl,map_sub,D.blend_row,hr 1 (one_dvd _),hu,one_smul,
    Pi.sub_apply,D.one,he] at bound
  exact nonneg_of_mul_nonneg_left ((sub_le_self_iff _).mp (abs_le.mp bound).2)
    (D.at_spike (Nat.pos_of_dvd_of_pos hd hm) _)

/-- A unital symbol is contractive exactly when all its finite divisor
restrictions are probability mixtures of principal masks. -/
theorem contractive_multiplier_iff (hu : u 1 = 1) :
    D.ContractiveMultiplier u ↔ Mixture u := by
  constructor
  · intro h m hm
    obtain ⟨r,hr⟩ := signed_mixture hm u
    exact ⟨r,fun _ hd => D.masses_nonneg hu h hm hr hd,hr⟩
  · intro h t ht v C hv n
    let m := ∏ i ∈ t, i
    have hm : 0 < m := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun i hi h => ht (h ▸ hi))
    obtain ⟨r,hr,hs⟩ := h m hm
    have mass : ∑ i ∈ m.divisors, r i = 1 := by simpa [hu] using hs 1 (one_dvd m)
    have ht' : ∀ d ∈ t, d ∣ m := fun d hd => dvd_prod_of_mem id hd
    rw [← D.blend_sum ht' hs,D.blend_apply]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i ∈ m.divisors, r i * C := by
        apply sum_le_sum
        intro i hi
        have hp := hr i (Nat.mem_divisors.mp hi).1
        rw [abs_mul,abs_of_nonneg hp]
        exact mul_le_mul_of_nonneg_left
          (D.project_bound (Nat.pos_of_mem_divisors hi) n _ C (fun x _ => hv x)) hp
      _ = C := by rw [← sum_mul,mass,one_mul]

end
end Minimax.Dictionary
