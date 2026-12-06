import A002956.ShapeStrip

namespace A002956.Shape
open Records Near Descent Finset Filter Asymptotics
noncomputable section

def narrow := Sparse.cutoff (1/2-4/100000)
def cap := Sparse.cutoff (3/10)

theorem event_floor {a : ℝ} (ha : 0<a) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, c≤Sparse.cutoff a n := by
  filter_upwards [SieveRates.large_power ha c] with n hn
  exact Nat.le_floor hn

theorem logarithm : ∀ᶠ n : ℕ in atTop, (rounds n:ℝ)≤(n:ℝ)^(1/20:ℝ) := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [SieveRates.log_gap (a:=1/20) (by norm_num)
    (show 0<Real.log 2/2 by positivity),eventually_ge_atTop (2:ℕ)] with n h hn
  apply (rounds_le hn).trans
  apply (mul_le_mul_of_nonneg_left h (show 0≤2/Real.log 2 by positivity)).trans_eq
  field_simp; ring

/-- A quotient as large as forced by concentration has a sufficiently
small kernel to throw away all of its occupied labels at the outset. -/
theorem quotient_size :
    ∀ᶠ n : ℕ in atTop, ∀ q g : ℕ, n=g*q → narrow n≤rounds n*q → g≤(cap n)^2 := by
  filter_upwards [eventually_gt_atTop (0:ℕ),logarithm,
    SieveRates.large_power (by norm_num : (0:ℝ)<1/2-4/100000) 2,
    SieveRates.large_power (by norm_num : (0:ℝ)<3/10) 2,
    SieveRates.power_gap (by norm_num :
      (1/20:ℝ)+1 < (3/10)*(2:ℕ)+(1/2-4/100000)) 8] with n hn hd hm hc he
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

structure Ready (n : ℕ) : Prop where
  large : 1<n
  kpos : 1≤cap n
  mpos : 1≤narrow n
  room : 100*(rounds n)^4*narrow n ≤ SieveRates.cutoff n
  room' : 100*(rounds n)^4*cap n ≤ SieveRates.cutoff n
  budget : 17*(rounds n)^4*SieveRates.cutoff n ≤ SieveRates.scrap n
  small : ∀ q g : ℕ, n=g*q → narrow n≤rounds n*q → g≤(cap n)^2

theorem ready : ∀ᶠ n : ℕ in atTop, Ready n := by
  filter_upwards [eventually_gt_atTop (1:ℕ),
    event_floor (by norm_num : (0:ℝ)<3/10) 1,
    event_floor (by norm_num : (0:ℝ)<1/2-4/100000) 1,
    gap (by norm_num : (1/2-4/100000:ℝ)<1/2-3/100000) 100 (by decide),
    gap (by norm_num : (3/10:ℝ)<1/2-3/100000) 100 (by decide),
    budget,quotient_size] with n a b c d e f g
  exact ⟨a,b,c,d,e,f,g⟩

theorem bounds {n : ℕ} (h : Ready n) :
    4*budgetLabels (narrow n) (rounds n)+4 ≤ SieveRates.cutoff n ∧
    4*supportLimit (rounds n) (cap n+1) ≤ SieveRates.cutoff n ∧
    2*SieveRates.cutoff n ≤ SieveRates.scrap n ∧
    2*SieveRates.cutoff n ≤ budgetLabels (SieveRates.cutoff n) (rounds n) := by
  have hd1 : 1≤rounds n := Nat.succ_pos _
  have hd4 : 1≤rounds n^4 := Nat.pow_pos hd1
  have h4 : 1≤rounds n^4*narrow n := Nat.mul_pos hd4 h.mpos
  have hcap := h.kpos
  have hm := h.mpos
  have hb : budgetLabels (narrow n) (rounds n) ≤ 3*(rounds n)^4*narrow n := by
    have hu := Nat.mul_le_mul_right (narrow n) (Nat.pow_le_pow_right hd1 (show 3≤4 by decide))
    unfold budgetLabels
    linarith
  have hl := limit_le hd1 (Nat.succ_pos (cap n))
  refine ⟨by linarith [h.room],?_,?_,?_⟩
  · linarith [h.room',Nat.le_mul_of_pos_right (rounds n ^ 4) hcap]
  · linarith [h.budget,Nat.le_mul_of_pos_left (SieveRates.cutoff n) hd4]
  · have h3 : 1≤rounds n^3 := Nat.pow_pos hd1
    unfold budgetLabels
    linarith [Nat.le_mul_of_pos_left (SieveRates.cutoff n) h3]

end
end A002956.Shape
