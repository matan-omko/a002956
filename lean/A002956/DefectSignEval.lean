import A002956.DefectSignCore

/-! Specializing the defect expansion at a nilpotent difference. -/
namespace A002956.Cubic
open Finset Deep DeepProfile Transfer
noncomputable section

variable {R : Type*} [CommRing R]

def atU (u : R) (k : ℕ) (f : PowerSeries ℤ) :=
  ∑ i ∈ range k, (PowerSeries.coeff ℤ i f : R)*u^i

theorem atU_add (u : R) (k : ℕ) (f g : PowerSeries ℤ) :
    atU u k (f+g) = atU u k f + atU u k g := by
  simp [atU, add_mul,sum_add_distrib]

theorem atU_scale (u : R) (k : ℕ) (a : ℤ) (f : PowerSeries ℤ) :
    atU u k (PowerSeries.C ℤ a*f) = a*atU u k f := by
  simp only [atU, PowerSeries.coeff_C_mul,Int.cast_mul,mul_sum,mul_assoc]

theorem atU_X {u : R} {k : ℕ} (hu : u^k=0) (f : PowerSeries ℤ) :
    atU u k (PowerSeries.X*f) = u * atU u k f := by
  cases k with
  | zero => simp [atU]
  | succ k =>
    simp only [atU]
    have ht (a : R) : u * (a*u^k) = 0 := by rw [mul_left_comm,←pow_succ',hu,mul_zero]
    rw [sum_range_succ' _ k,sum_range_succ (fun i => (PowerSeries.coeff ℤ i f : R)*u^i) k,
      mul_add,ht,add_zero]
    simp only [PowerSeries.coeff_zero_X_mul,Int.cast_zero,zero_mul,add_zero,
      PowerSeries.coeff_succ_X_mul,mul_sum,pow_succ']
    exact sum_congr rfl fun i _ => by ring

theorem binom_up {u : R} {k : ℕ} (hu : u^k=0) (s : ℤ) :
    atU u k (PowerSeries.binomialSeries ℤ (s+1)) =
    (1+u) * atU u k (PowerSeries.binomialSeries ℤ s) := by
  rw [add_comm s,PowerSeries.binomialSeries_add,
    show PowerSeries.binomialSeries ℤ (1:ℤ) = 1+PowerSeries.X by
      simpa using (PowerSeries.binomialSeries_nat (A:=ℤ) 1),
    add_mul,one_mul,atU_add,atU_X hu,add_mul,one_mul]

theorem binom_nat {u : R} {k : ℕ} (hu : u^k=0) (hk : 0<k) (s : ℕ) :
    atU u k (PowerSeries.binomialSeries ℤ (s:ℤ)) = (1+u)^s := by
  induction s with
  | zero =>
    rw [PowerSeries.binomialSeries_nat,pow_zero,pow_zero,atU,
      sum_eq_single_of_mem 0 (mem_range.mpr hk)]
    · simp
    intro b _ hb
    simp [PowerSeries.coeff_one,hb,Ne.symm hb]
  | succ s ih => rw [Nat.cast_succ, binom_up hu, ih,pow_succ']

theorem desc {u z : R} {k : ℕ} (hu : u^k=0) (hz : (1+u)*z=1) (p : List ℤ) (s : ℤ) :
    atU u k (atShift (descending s p)) =
      atU u k (PowerSeries.binomialSeries ℤ s) * horner z p := by
  induction p generalizing s with
  | nil => simp [atShift,descending,atU,horner]
  | cons a p ih =>
    change atU u k (PowerSeries.C ℤ a * PowerSeries.binomialSeries ℤ s + atShift (descending (s-1) p)) = _
    have he : atU u k (PowerSeries.binomialSeries ℤ (s-1)) =
        atU u k (PowerSeries.binomialSeries ℤ s) * z := by
      have h := binom_up hu (s-1)
      rw [sub_add_cancel] at h
      rw [h,mul_right_comm,hz,one_mul]
    rw [atU_add,atU_scale,ih,he,horner]
    ring

theorem specialize {u z : R} {k : ℕ} {g : ℕ} (hg : 0<g) (hu : u^k=0) (hz : (1+u)*z=1) (hk : 0<k)
    {s : Finset ℕ} (hs : range (2*(k-1)+2) ⊆ s) :
    atU u k (defectSeries g) = ∑ b ∈ s, (1+u)^b * horner z (rowPoly g b) := by
  have hh := defect_congr (d:=k) hg (s:=s)
    ((range_mono (Nat.add_le_add_right (Nat.div_le_self _ g) 2)).trans hs)
  have he : atU u k (defectSeries g) = atU u k (∑ b ∈ s, defectTerm g b) := by
    apply sum_congr rfl
    intro i hi
    have hx := PowerSeries.X_pow_dvd_iff.mp hh i (by have := mem_range.mp hi;omega)
    rw [map_sub,sub_eq_zero] at hx
    rw [hx]
  rw [he]
  simp only [atU,map_sum,Int.cast_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ =>
    (desc hu hz (rowPoly g b) b).trans (by rw [binom_nat hu hk])
end
end A002956.Cubic
