import A002956.HeightSharp
import A002956.DefectRootInf

/-! # Exact nonvanishing interval from the factorial-scale estimate -/
namespace A002956.Cubic
open Finset
noncomputable section

private theorem height {g N i : ℕ} (hg : 0<g) (hg' : g≤2) (hi : i<N) :
    (PowerSeries.coeff ℤ i (Deep.defectSeries g)).natAbs ≤ (4*N+3)^(N+2) * 27^(2*N) := by
  have hc := congrArg (fun x : ℚ => (x : ℝ)) (Deep.defect_coeff hg i)
  simp only [Rat.cast_intCast,Rat.cast_mul,Rat.cast_natCast] at hc
  have hb := Deep.sharp_height (g:=g) (j:=i) (L:=2*N) hg (by omega)
  rw [←hc,show 2*(((2*N:ℕ):ℝ))+1 = ↑(4*N+1:ℕ) by push_cast;ring] at hb
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Int.cast_natAbs,Int.cast_abs,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h4 : (4:ℝ) ≤ ↑(4*N+3:ℕ) := by exact_mod_cast (show 4 ≤ 4*N+3 by omega)
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) h4 g)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (show 4*N+1≤4*N+3 by omega)) (i+1))
    (by positivity) (by positivity)).trans
  rw [←pow_add]
  exact pow_le_pow_right₀ (by linarith) (by omega)

def precision (N : ℕ) := (N+3)*(Nat.log 3 (4*N+3)+1) + 7*N+8

theorem prefix_bound {g N : ℕ} (hg : 0<g) (hg' : g≤2) {x : ℕ}
    (hb : x ≤ ∑ i ∈ range N, (PowerSeries.coeff ℤ i (Deep.defectSeries g)).natAbs * 3^i) :
    x ≤ (4*N+3)^(N+3) * 3^(7*N) := by
  let B := 4*N+3
  apply hb.trans
  calc
      _ ≤ ∑ _i ∈ range N, B^(N+2)*27^(2*N)*3^N := by
        apply sum_le_sum
        intro i hi
        exact Nat.mul_le_mul (height hg hg' (mem_range.mp hi))
          (Nat.pow_le_pow_right (by decide) (mem_range.mp hi).le)
      _ = N*(B^(N+2)*27^(2*N)*3^N) := by rw [sum_const,card_range,smul_eq_mul]
      _ ≤ B*(B^(N+2)*27^(2*N)*3^N) := Nat.mul_le_mul_right _ (by unfold B; omega)
      _ = B^(N+3) * (27^2*3)^N := by
        rw [pow_succ' B (N+2),mul_pow,←pow_mul]
        ring
      _ ≤ _ := by
        rw [pow_mul 3 7 N]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

theorem precision_bound (N : ℕ) :
    3^8 * ((4*N+3)^(N+3)*3^(7*N)) ≤ 3^(precision N) := by
  let B := 4*N+3
  let l := Nat.log 3 B+1
  have hB : B ≤ 3^l := (Nat.lt_pow_succ_log_self (by decide : 1<3) B).le
  rw [mul_comm]
  apply le_trans (b:=(3^l)^(N+3)*3^(7*N)*3^8) (by gcongr)
  rw [←pow_mul,mul_comm l,←pow_add,←pow_add]
  exact le_rfl

/-- Any integer linear form that annihilates the powers outside a set
of indices certifies a nonzero coefficient in that set. -/
theorem projected_gap {g : ℕ} (hg : 0<g) (hg' : g≤2) {D C B p q : ℤ}
    (hsize : D.natAbs * max p.natAbs q.natAbs + ((2*p+q)*B-p*C).natAbs < 3^8)
    (hnz : ∀ b : ℤ, D*b+((2*p+q)*B-p*C) ≠ 0)
    (h : ∀ (R : Type) [CommRing R] (z : R) (k : ℕ),
      z^2+z+1=0 → 0<k → (z^2-1)^k=0 →
        (D:R) * atU (z^2-1) k (Deep.defectSeries g) = (C:R)+(B:R)*(z^2-1))
    (N : ℕ) (P : ℕ → Prop)
    (hp : ∀ i, ¬P i → ∀ (R : Type) [CommRing R] (z : R), z^2+z+1=0 →
        (p+q+(p:R)*z) = (p+q+(p:R)*z^2)*(-z)^i) :
    ∃ j ∈ Ico N (2*precision N), Deep.coeff g j ≠ 0 ∧ P j := by
  by_contra! hh
  obtain ⟨a,b,hb,hred⟩ := reduce_sum_both (Deep.defectSeries g) N
  have hd := projected_dvd hg h (m:=precision N) (by unfold precision; omega)
    (by unfold precision; omega) (p:=p) (q:=q)
    (fun i hi hu hne => hp i (hh i (mem_Ico.mpr ⟨hi,hu⟩) hne)) hred
  apply hnz (p*a+q*b)
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_pow,show (3:ℤ).natAbs = 3 by decide]
  have hu := prefix_bound hg hg' hb
  let T := (4*N+3)^(N+3)*3^(7*N)
  have ht : 0 < T := by unfold T; positivity
  have hlin : (p*a+q*b).natAbs ≤ max p.natAbs q.natAbs * T := by
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _))
      (Nat.mul_le_mul_right _ (le_max_right _ _))).trans
      (by rw [←Nat.mul_add]; exact Nat.mul_le_mul_left _ hu)
  apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul]
  apply lt_of_le_of_lt _ ((Nat.mul_lt_mul_of_pos_right hsize ht).trans_le (precision_bound N))
  rw [Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hlin) (Nat.le_mul_of_pos_right _ ht)

theorem row_gap {g : ℕ} (hg : 0<g) (hg' : g≤2) {D C B : ℤ}
    (hD : D.natAbs ≤ 3000) (hB : B.natAbs ≤ 3000) (hnz : ∀ b : ℤ, D*b+B ≠ 0)
    (h : ∀ (R : Type) [CommRing R] (z : R) (k : ℕ),
      z^2+z+1=0 → 0<k → (z^2-1)^k=0 →
        (D:R) * atU (z^2-1) k (Deep.defectSeries g) = (C:R)+(B:R)*(z^2-1))
    (N : ℕ) : ∃ j ∈ Ico N (2*precision N), Deep.coeff g j ≠ 0 := by
  obtain ⟨j,hj,hc,_⟩ := projected_gap hg hg' (D:=D) (C:=C) (B:=B) (p:=0) (q:=1)
    (by norm_num; omega) (by simpa using hnz) h N (fun _ => True)
    (fun _ hfalse => (hfalse trivial).elim)
  exact ⟨j,hj,hc⟩

end
end A002956.Cubic
