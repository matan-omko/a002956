import A002956.TrimSize
import A002956.TrimGeometry

namespace A002956.Trim
open Finset Real Elementary Descent SieveRates
noncomputable section
variable {n : ℕ}

structure Ready (L n : ℕ) : Prop where
  shape : ShapeReady n
  numeric : ∃ t, Shape.Numerics n t
  positive : 0 < cutoff n
  large : 2 ≤ k n
  size : 100*k n^5 ≤ n
  depth : L ≤ k n
  fits : ∀ g ∈ n.divisors, ∀ b ∈ Deep.dropped L (Near.K (heights n)) g, 2*b < n/g
  shrink : ∀ j ≤ n/2, (n:ℝ)^Deep.exponent n * Z j < Z n / (n:ℝ)^4

theorem strong (h : Large n) : Certificate.Strong n := by
  have hb := budget h
  intro j hj
  have hc := constants.1
  have np := h.pos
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


open Shape in
theorem shape (h : Large n) : ShapeReady n := by
  have hn := Nat.cast_pos.mp h.pos
  refine ⟨h.two,(Nat.one_le_floor_iff _).mpr (one_le_rpow h.one (by norm_num : (0:ℝ)≤3/10)),
    (Nat.one_le_floor_iff _).mpr (one_le_rpow h.one (by norm_num : (0:ℝ)≤1/2-4/100000)),
    floor_cube h (by norm_num) (by decide),floor_gap h (by norm_num) (by decide),
    floor_gap h (by norm_num) (by decide),?_⟩
  have hd : (rounds n:ℝ)≤(n:ℝ)^(1/20:ℝ) := (round_bound h).trans
    ((mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ)≤256) (log_nonneg h.one)).trans
      ((log_bound h).trans (rpow_le_rpow_of_exponent_le h.one (by norm_num))))
  have hm := power h (by norm_num : (1:ℝ)/101000≤1/2-4/100000) (by norm_num : (2:ℝ)≤10^20)
  have hc := power h (by norm_num : (1:ℝ)/101000≤3/10) (by norm_num : (2:ℝ)≤10^20)
  have he := Trim.gap h (a:=1/20+1) (b:=(3/10)*(2:ℕ)+(1/2-4/100000)) (C:=8)
    (by norm_num) (by norm_num)
  intro q g ng hq
  have np : (0:ℝ)<n := by positivity
  have hmn : (n:ℝ)^(1/2-4/100000:ℝ) ≤ 2*narrow n := by
    have h : (n:ℝ)^(1/2-4/100000:ℝ)<(narrow n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hcn : (n:ℝ)^(3/10:ℝ) ≤ 2*cap n := by
    have h : (n:ℝ)^(3/10:ℝ)<(cap n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hm' : 0<narrow n := by
    have : (0:ℝ)<narrow n := by linarith
    exact_mod_cast this
  rw [Real.rpow_add np,Real.rpow_one,Real.rpow_add np,Real.rpow_mul_natCast np.le] at he
  have h : (rounds n:ℝ)*n ≤ (cap n:ℝ)^2*narrow n := by
    have ha : ((n:ℝ)^(3/10:ℝ))^2*((n:ℝ)^(1/2-4/100000:ℝ))
        ≤ (2*(cap n:ℝ))^2*(2*narrow n) := by gcongr
    linarith [mul_le_mul_of_nonneg_right hd np.le]
  apply Nat.le_of_mul_le_mul_right _ hm'
  calc
    _ ≤ g*(rounds n*q) := Nat.mul_le_mul_left _ hq
    _ = rounds n*n := by rw [← mul_assoc,mul_comm g (rounds n),mul_assoc,← ng]
    _ ≤ _ := by exact_mod_cast h


private theorem upper {k : ℕ} (h : Large n) (hk : 0<k) {b : ℝ}
    (hk0 : 1/101000 ≤ 1/(k:ℝ)) (hab : 1/20000000000 ≤ b-1/(k:ℝ)) : n ≤ (Sparse.cutoff b n)^k := by
  have hn := Nat.cast_pos.mp h.pos
  have h2 : 1+1/10000 ≤ (n:ℝ)^(b-1/(k:ℝ)) := by
    rw [rpow_def_of_pos h.pos]
    have hh : 1/10000 ≤ log (n:ℝ)*(b-1/(k:ℝ)) := by
      unfold Large at h
      nlinarith [mul_le_mul h hab (by norm_num) (by linarith)]
    linarith [add_one_le_exp (log (n:ℝ)*(b-1/(k:ℝ)))]
  rw [rpow_sub h.pos] at h2
  have hh0 := h
  have h := (le_div_iff₀ (rpow_pos_of_pos h.pos _)).mp h2
  have hk' : (0:ℝ)<k := by positivity
  have hn' : (0:ℝ)<n := by positivity
  have hx : 10000 ≤ (n:ℝ)^(1/(k:ℝ)) := power hh0 hk0 (by norm_num)
  have hy : (n:ℝ)^b < (Sparse.cutoff b n:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : (n:ℝ)^(1/(k:ℝ)) ≤ Sparse.cutoff b n := by linarith
  have hc := pow_le_pow_left₀ (by positivity) hu k
  rw [← Real.rpow_mul_natCast hn'.le,div_mul_cancel₀ _ hk'.ne',Real.rpow_one] at hc
  exact_mod_cast hc


set_option exponentiation.threshold 100001 in
theorem numeric (h : Large n) : ∃ t : ℕ, Shape.Numerics n t := by
  have hb : 10000 ≤ Sparse.cutoff (1/100000) n :=
    Nat.le_floor (power h (by norm_num) (by norm_num))
  have hg := floor_cube h (a:=0) (b:=1/100000) (k:=1) (by norm_num) (by decide)
  have hu := upper (k:=100001) (b:=1/100000) h (by decide) (by norm_num) (by norm_num)
  let t := Sparse.cutoff (1/100000) n
  refine ⟨t,hb,?_,?_,?_,?_,hu,?_⟩
  · have h0 : Sparse.cutoff 0 n=1 := by simp [Sparse.cutoff]
    rw [h0,one_mul,mul_one] at hg
    exact (Nat.le_self_pow (by decide : 3≠0) _).trans hg
  · exact Shape.floor_power n 49996 (by norm_num : (1/100000:ℝ)*(49996:ℕ)=1/2-4/100000)
  · exact Shape.floor_power n 49997 (by norm_num : (1/100000:ℝ)*(49997:ℕ)=1/2-3/100000)
  · exact Shape.floor_power n 49999 (by norm_num : (1/100000:ℝ)*(49999:ℕ)=1/2-1/100000)
  · have he := Shape.floor_power n 100000 (by norm_num : (1/100000:ℝ)*(100000:ℕ)=1)
    simpa only [Sparse.cutoff,Real.rpow_one,Nat.floor_natCast] using he


theorem ready (h : Large n) {L : ℕ} (hL : L≤9) : Ready L n := by
  have hn := h.pos
  have hk : 9 ≤ k n := Nat.le_floor (power h (by norm_num) (by norm_num))
  refine ⟨shape h,numeric h,(Nat.one_le_floor_iff _).mpr (one_le_rpow h.one
    (by norm_num : (0:ℝ)≤1/2-3/100000)),by omega,?_,hL.trans hk,?_,?_⟩
  · have he := Trim.gap h (a:=(9/50)*(5:ℕ)) (b:=1) (C:=100) (by norm_num) (by norm_num)
    rw [rpow_one,rpow_mul_natCast hn.le] at he
    have hc : 100*(k n:ℝ)^5 ≤ n := by apply le_trans _ he; gcongr; exact k_le _
    exact_mod_cast hc
  · have h := gap h (a:=1/2-1/400000) (b:=1) (C:=12) (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h
    have hr : 12*Sparse.cutoff (1/2-1/400000) n ≤ n := by
      have he : 12*(Sparse.cutoff (1/2-1/400000) n:ℝ) ≤ n :=
        (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0≤(n:ℝ)^(1/2-1/400000:ℝ)))
          (by norm_num : (0:ℝ)≤12)).trans h
      exact_mod_cast he
    intro g _ b hb
    have hh := mem_range.mp (mem_filter.mp hb).1
    have hc : 12*heights n g ≤ n/g := by
      by_cases hg : g=0
      · simp [heights,hg]
      apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hg)).mpr
      rw [mul_assoc,mul_comm (heights n g)]
      exact (Nat.mul_le_mul_left 12 (Nat.mul_div_le _ _)).trans hr
    unfold Near.K at hh
    omega

  · intro j hj
    exact lt_of_le_of_lt (le_mul_of_one_le_left (mul_nonneg (by positivity) (zpos j).le)
      (one_le_exp (by positivity : (0:ℝ)≤√n/50))) (strong h j hj)

end
end A002956.Trim
