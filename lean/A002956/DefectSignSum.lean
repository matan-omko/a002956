import A002956.DefectSignCore

namespace A002956.Cubic
open Finset Transfer
noncomputable section

variable {R : Type*} [CommRing R]

private def F (A : R) (m : ℕ) :=
  A^(m/2+1) + (2-A) * ∑ i ∈ range (m/2+1), A^(m+1-i)

private theorem step (A : R) (m : ℕ) :
    F A (m+2) = A * F A m + (2-A)*A^(m+3) := by
  unfold F
  rw [show (m+2)/2=m/2+1 by omega,sum_range_succ' _ (m/2+1), Nat.sub_zero]
  have h : ∑ i ∈ range (m/2+1), A^(m+2+1-(i+1)) =
      A * ∑ i ∈ range (m/2+1), A^(m+1-i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [show m+2+1-(i+1) = m+1-i+1 by have := mem_range.mp hi;omega,pow_succ']
  rw [h,pow_succ' A (m/2+1)]
  ring

private def S (A B : R) (k : ℕ) := ∑ m ∈ range k, B^m * F A m

theorem recurrence_sum (A B T : R) (f : ℕ → R) (k : ℕ) (hb : B^k=0)
    (step : ∀ m, f (m+2) = A*f m+T*A^(m+2)) :
    (1-A*B^2)*(1-A*B)*(∑ m ∈ range k, B^m * f m) =
      (1-A*B)*(f 0+B*f 1) + T*A^2*B^2 := by
  have ht : (∑ m ∈ range (k+2), B^m * f m)=(∑ m ∈ range k, B^m * f m) := by
    simp only [sum_range_succ _ (k+1),sum_range_succ _ k,pow_succ B k,hb,zero_mul,add_zero]
  have h : (∑ m ∈ range k, B^m * f m) = A*B^2*(∑ m ∈ range k, B^m * f m) + T*A^2*B^2*(∑ m ∈ range k,(A*B)^m)
      + B*f 1 + f 0 := by
    calc
      _ = (∑ m ∈ range (k+2), B^m * f m) := ht.symm
      _ = _ := by
        rw [sum_range_succ' _ (k+1),sum_range_succ' _ k,pow_zero,one_mul,pow_one,
          mul_sum (s:=range k),mul_sum (s:=range k),←sum_add_distrib]
        congr 2
        apply sum_congr rfl
        intro m _
        rw [step,mul_pow,pow_add B m 2,pow_add A m 2]
        ring
  have g := geom_sum_mul_neg (A*B) k
  rw [mul_pow,hb,mul_zero,sub_zero] at g
  linear_combination (1-A*B)*h + T*A^2*B^2*g

private theorem geom (A B : R) (k : ℕ) (hb : B^k=0) :
    (1-A*B^2)*(1-A*B)*S A B k = -A^2*B^2-A^2*B-A^2+A*B+3*A := by
  have h0 : F A 0 = A+(2-A)*A := by norm_num [F]
  have h1 : F A 1 = A+(2-A)*A^2 := by norm_num [F]
  rw [S,recurrence_sum A B ((2-A)*A) (F A) k hb (by intro m; rw [step];ring), h0,h1]
  ring

private theorem solved {w : R} (hw : w^2+w+1=0) {k : ℕ}
    (hb : (2+w)^k=0) : 38 * S (1-w) (2+w) k = 33*w-3 := by
  have hd : (1-(1-w)*(2+w)^2)*(1-(1-w)*(2+w)) = 10+6*w := by
    linear_combination (w^3+3*w^2-2*w-7)*hw
  have hn : -(1-w)^2*(2+w)^2-(1-w)^2*(2+w)-(1-w)^2+(1-w)*(2+w)+3*(1-w) = 3*w-6 := by
    linear_combination (-w^2-2*w+4)*hw
  have h := geom (1-w) (2+w) k hb
  rw [hd,hn] at h
  linear_combination (2-3*w)*h + (18*S (1-w) (2+w) k-9)*hw


private theorem sum_one {z : R} (hz : z^2+z+1=0) {k : ℕ} (hu : (z^2-1)^k=0) :
    38 * (∑ m ∈ range k, slice z m 1) = (1-z)^2*(33*z^2-3) := by
  have he : 1-z=2+z^2 := by linear_combination -hz
  have h3 : z^3=1 := by linear_combination (z-1)*hz
  have hh : (2+z^2)^k=0 := by
    rw [←he,show 1-z=z*(z^2-1) by linear_combination -h3,mul_pow,hu,mul_zero]
  have hs : (∑ m ∈ range k, slice z m 1) = (1-z)^2*S (1-z^2) (2+z^2) k := by
    rw [S,← he,mul_sum]
    apply sum_congr rfl
    intro m _
    simp only [slice,F,pow_one,show 3-1=2 by decide,show m+3-1=m+2 by omega,pow_add (1-z) m 2]
    ring
  rw [hs, mul_left_comm,solved (w:=z^2) (by linear_combination (z^2-z+1)*hz) hh]

private theorem sum_two {z : R} (hz : z^2+z+1=0) {k : ℕ} (hu : (z^2-1)^k=0) :
    38 * (∑ m ∈ range k, slice z m 2) = (1-z^2)*(33*z-3) := by
  have he : 1-z^2=2+z := by linear_combination -hz
  have hh : (2+z)^k=0 := by
    rw [←he,show 1-z^2= -1*(z^2-1) by ring,mul_pow,hu,mul_zero]
  have hs : (∑ m ∈ range k, slice z m 2) = (1-z^2)*S (1-z) (2+z) k := by
    rw [S,← he,mul_sum]
    apply sum_congr rfl
    intro m _
    simp only [slice,F,show 3-2=1 by decide,pow_one,show m+3-2=m+1 by omega,pow_succ (1-z^2) m]
    ring
  rw [hs, mul_left_comm,solved hz hh]

theorem group (f : ℕ → R) (k : ℕ) :
    ∑ b ∈ range (3*k+2), f b =
      f 0 + f 1 + ∑ m ∈ range k, (f (3*m+2) + f (3*m+3) + f (3*m+4)) := by
  induction k with
  | zero => simp [sum_range_succ]
  | succ k ih =>
    rw [show 3*(k+1)+2 = (3*k+2)+1+1+1 by omega,
      sum_range_succ,sum_range_succ _ (3*k+2+1),sum_range_succ _ (3*k+2),ih,
      sum_range_succ _ k]
    ring

/-- The finite cyclotomic specialization after sorting the three residue classes. -/
theorem sum_rows {z : R} (hz : z^2+z+1=0) {k : ℕ} (hu : (z^2-1)^k=0)
    (h2 : ∀ m, horner z (rowPoly 1 (3*m+2)) = slice z m 2)
    (h3 : ∀ m, horner z (rowPoly 1 (3*m+3)) = 0)
    (h4 : ∀ m, horner z (rowPoly 1 (3*m+4)) = slice z m 1) :
    38 * (∑ b ∈ range (3*k+2), (z^2)^b * horner z (rowPoly 1 b)) = 56+8*(z^2-1) := by
  have hz3 : z^3=1 := by linear_combination (z-1)*hz
  have hblock (m : ℕ) : (z^2)^(3*m)=1 := by
    rw [pow_mul,←pow_mul z 2 3,show 2*3=3*2 by decide,pow_mul,hz3,one_pow,one_pow]
  have h2' (m : ℕ) : (z^2)^(3*m+2)=z := by
    rw [pow_add,hblock,one_mul,←pow_mul,show 2*2=3+1 by decide,pow_succ,hz3,one_mul]
  have h4' (m : ℕ) : (z^2)^(3*m+4)=z^2 := by
    rw [pow_add,hblock,one_mul,←pow_mul,show 2*4=3*2+2 by decide,pow_add,pow_mul,hz3,one_pow,one_mul]
  rw [group]
  simp only [h2,h3,h4,h2',h4',mul_zero,add_zero,
    show rowPoly 1 0 = [1] by decide +kernel,show rowPoly 1 1 = [1,-1] by decide +kernel,
    horner,pow_zero,pow_one,Int.cast_one,Int.cast_neg,one_mul,mul_neg,mul_one,←sub_eq_add_neg,
    sum_add_distrib,←mul_sum]
  linear_combination z * sum_two hz hu + z^2 * sum_one hz hu +
    (33*z^4 - 99*z^3 + 63*z^2 + 7*z - 10)*hz

end
end A002956.Cubic
