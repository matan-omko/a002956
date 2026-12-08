import A002956.DefectSignEval
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic

/-! A finite Newton expansion cannot have the specified value at the
ramified cubic root modulo arbitrarily high powers of three. -/
namespace A002956.Cubic
open Finset Polynomial
noncomputable section

/-- Reduction modulo the monic quadratic is independent of the coefficient ring. -/
private theorem reduce_pow (k : ℕ) :
    ∃ a b : ℤ, a.natAbs + b.natAbs ≤ 3^k ∧ ∀ (R : Type) [CommRing R] (z : R), z^2+z+1=0 →
      (z^2-1)^k = (a:R)+(b:R)*z := by
  induction k with
  | zero => exact ⟨1,0,by decide,by intros; simp⟩
  | succ k ih =>
    obtain ⟨a,b,hab,h⟩ := ih
    refine ⟨b-2*a,-a-b,?_,?_⟩
    · have h1 := Int.natAbs_sub_le b (2*a)
      have h2 := Int.natAbs_sub_le (-a) b
      rw [Int.natAbs_mul,show (2:ℤ).natAbs=2 by decide] at h1
      rw [Int.natAbs_neg] at h2
      rw [pow_succ]
      omega
    intro R _ z hz
    rw [pow_succ,h R z hz]
    push_cast
    linear_combination ((b:R)*z+a-b)*hz

theorem reduce_sum_both (f : PowerSeries ℤ) (k : ℕ) :
    ∃ a b : ℤ, a.natAbs + b.natAbs ≤ ∑ i ∈ range k, (PowerSeries.coeff ℤ i f).natAbs * 3^i ∧
      ∀ (R : Type) [CommRing R] (z : R), z^2+z+1=0 →
      atU (z^2-1) k f = (a:R)+(b:R)*z := by
  induction k with
  | zero => exact ⟨0,0,by simp,by intros; simp [atU]⟩
  | succ k ih =>
    obtain ⟨a,b,hab,h⟩ := ih
    obtain ⟨u,v,huv,hv⟩ := reduce_pow k
    let c := PowerSeries.coeff ℤ k f
    refine ⟨a+c*u,b+c*v,?_,?_⟩
    · rw [sum_range_succ]
      have hu := Int.natAbs_add_le a (c*u)
      have hv := Int.natAbs_add_le b (c*v)
      rw [Int.natAbs_mul] at hu hv
      have hb := Nat.mul_le_mul_left c.natAbs huv
      rw [Nat.mul_add] at hb
      change _ ≤ _ + c.natAbs*3^k
      omega
    intro R _ z hz
    rw [atU,sum_range_succ,←atU,h R z hz,hv R z hz]
    unfold c
    push_cast
    ring

theorem reduce_sum (f : PowerSeries ℤ) (k : ℕ) :
    ∃ a b : ℤ, b.natAbs ≤ ∑ i ∈ range k, (PowerSeries.coeff ℤ i f).natAbs * 3^i ∧
      ∀ (R : Type) [CommRing R] (z : R), z^2+z+1=0 →
      atU (z^2-1) k f = (a:R)+(b:R)*z := by
  obtain ⟨a,b,hb,h⟩ := reduce_sum_both f k
  exact ⟨a,b,by omega,h⟩

/-- The pair {1,z²−1} is a basis modulo any positive power of three. -/
theorem coords_dvd {a b : ℤ} {m : ℕ} (hm : 0<m)
    (h : ∀ (R : Type) [CommRing R] (z : R), z^2+z+1=0 → (3:R)^m=0 →
      (a:R)+(b:R)*(z^2-1)=0) :
    (3:ℤ)^m ∣ a ∧ (3:ℤ)^m ∣ b := by
  let M := 3^m
  have hM : m < M := Nat.lt_pow_self (by decide : 1<3)
  letI : Nontrivial (ZMod M) := ZMod.nontrivial_iff.mpr (by omega)
  let p : (ZMod M)[X] := X^2+X+1
  let R := AdjoinRoot p
  let z : R := AdjoinRoot.root p
  have hz : z^2+z+1=0 := by
    have hf := AdjoinRoot.mk_self (f:=p)
    change AdjoinRoot.mk p (X^2+X+1) = 0 at hf
    simpa only [map_add,map_pow,map_one,AdjoinRoot.mk_X] using hf
  have h0 : (3:R)^m=0 := by
    have hh := congrArg (AdjoinRoot.of p) (ZMod.natCast_self M)
    rw [map_natCast,map_zero] at hh
    change ((3^m:ℕ) : AdjoinRoot p) = 0 at hh
    rw [Nat.cast_pow,Nat.cast_ofNat] at hh
    exact hh
  have hd : p.natDegree = 2 := by
    unfold p
    rw [add_assoc,natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt (by simp)),natDegree_X_pow]
  have hmon : p.Monic := by
    unfold p
    rw [add_assoc]
    exact monic_X_pow_add ((degree_add_le _ _).trans_lt (by simp))
  let q : (ZMod M)[X] := Polynomial.C ((a:ZMod M)-2*b) + Polynomial.C (-(b:ZMod M)) * X
  have he : q=0 := by
    by_contra hq
    have hlt : q.natDegree < p.natDegree := by
      rw [hd]
      apply lt_of_le_of_lt (natDegree_add_le _ _)
      have hi := natDegree_mul_le (p:=Polynomial.C (-(b:ZMod M))) (q:=X)
      simp only [natDegree_C,natDegree_X] at hi ⊢
      omega
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt hmon hq hlt
    simp only [q,map_add,map_mul,AdjoinRoot.mk_C,AdjoinRoot.mk_X,map_sub,map_ofNat,
      map_neg,map_intCast]
    change (a:R)-2*b + (-b)*z=0
    linear_combination h R z hz h0 - (b:R)*hz
  have hb := congrArg (fun g => Polynomial.coeff g 1) he
  simp only [q,coeff_add,coeff_C,coeff_zero,coeff_mul_X,show (1:ℕ)≠0 by decide,if_false,if_true,zero_add,neg_eq_zero] at hb
  have ha := congrArg (fun g => Polynomial.coeff g 0) he
  simp only [q,coeff_add,coeff_C,coeff_zero,coeff_mul_X_zero,if_true,add_zero,hb,mul_zero,sub_zero] at ha
  have hM' : (3:ℤ)^m = (M:ℤ) := by simp [M]
  rw [hM']
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb⟩

/-- If every possible contribution beyond the prefix gives a real value
after multiplication by (p+q)+pz, the remaining linear coordinate vanishes. -/
theorem projected_dvd {g : ℕ} (hg : 0 < g) {D C B : ℤ} (h : ∀ (R : Type) [CommRing R] (z : R) (k : ℕ),
    z^2+z+1=0 → 0<k → (z^2-1)^k=0 →
      (D:R) * atU (z^2-1) k (Deep.defectSeries g) = (C:R)+(B:R)*(z^2-1))
    {m N : ℕ} (hm : 0<m) (hn : N≤2*m) {p q : ℤ}
    (hN : ∀ i, N ≤ i → i < 2*m → Deep.coeff g i ≠ 0 →
      ∀ (R : Type) [CommRing R] (z : R), z^2+z+1=0 →
        (p+q+(p:R)*z) = (p+q+(p:R)*z^2)*(-z)^i) {a b : ℤ}
    (hred : ∀ (R : Type) [CommRing R] (z : R), z^2+z+1=0 →
      atU (z^2-1) N (Deep.defectSeries g) = (a:R)+(b:R)*z) :
    (3:ℤ)^m ∣ D*(p*a+q*b)+((2*p+q)*B-p*C) := by
  let T := D*(p*a+q*b)+((2*p+q)*B-p*C)
  apply (coords_dvd (a:=3*T) (b:=T) hm ?_).2
  intro R _ z hz h3
  have hz' : (z^2)^2+z^2+1=0 := by linear_combination (z^2-z+1)*hz
  have hu (w : R) (hw : w^2+w+1=0) : (w^2-1)^(2*m)=0 := by
    rw [pow_mul,show (w^2-1)^2=3*(-w^2) by linear_combination (w^2-w+1)*hw,mul_pow,h3,zero_mul]
  let L (w : R) := (p:R)+q+p*w
  let f := Deep.defectSeries g
  have cut : L z*atU (z^2-1) N f - L (z^2)*atU ((z^2)^2-1) N f =
      L z*atU (z^2-1) (2*m) f - L (z^2)*atU ((z^2)^2-1) (2*m) f := by
    simp only [atU,mul_sum,←sum_sub_distrib]
    apply sum_subset (range_mono hn)
    intro i hi2 hi
    by_cases hh : Deep.coeff g i = 0
    · have hc := Deep.defect_coeff hg i
      rw [hh,mul_zero] at hc
      have h0 : PowerSeries.coeff ℤ i f = 0 := by exact_mod_cast hc
      simp [h0]
    have hL : L z = L (z^2)*(-z)^i := hN i (by simpa using hi) (mem_range.mp hi2) hh R z hz
    rw [hL,show (z^2)^2-1=(-z)*(z^2-1) by linear_combination (z^2-1)*hz,mul_pow]
    ring
  have hh := congrArg (fun t : R => (D:R)*t) cut
  simp only [f,hred R z hz,hred R (z^2) hz',mul_sub,mul_left_comm (D:R) (L z),
    mul_left_comm (D:R) (L (z^2)),h R z _ hz (by omega) (hu z hz),
    h R (z^2) _ hz' (by omega) (hu _ hz'),L] at hh
  unfold T
  push_cast
  linear_combination z^2*hh +
    (((D:R)*(p*a+q*b)+((2*p+q)*B-p*C))*(2-2*z+z^2) +
      (B*(p+q)-D*b*p)*(z^3-z^4)+B*p*(z^5-z^6))*hz

/-- Comparing the linear coordinates converts a zero gap into a divisibility
constraint, for any row and any integral cubic specialization. -/
theorem prefix_dvd_general {g : ℕ} (hg : 0 < g) {D C B : ℤ} (h : ∀ (R : Type) [CommRing R] (z : R) (k : ℕ),
    z^2+z+1=0 → 0<k → (z^2-1)^k=0 →
      (D:R) * atU (z^2-1) k (Deep.defectSeries g) = (C:R)+(B:R)*(z^2-1))
    {m N : ℕ} (hm : 0<m) (hn : N≤2*m)
    (hN : ∀ i, N ≤ i → i < 2*m → Deep.coeff g i=0) {a b : ℤ}
    (hred : ∀ (R : Type) [CommRing R] (z : R), z^2+z+1=0 →
      atU (z^2-1) N (Deep.defectSeries g) = (a:R)+(b:R)*z) :
    (↑(3^m:ℕ):ℤ) ∣ D*b+B := by
  simpa using projected_dvd hg h hm hn (p:=0) (q:=1)
    (fun i hi hu hne => (hne (hN i hi hu)).elim) hred

end
end A002956.Cubic
