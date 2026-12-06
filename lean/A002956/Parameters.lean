import A002956.Euler
import A002956.Average

namespace A002956.SieveRates
open Filter Asymptotics Finset Elementary Descent Euler LiftedParts
noncomputable section

def k (n : ℕ) := Sparse.cutoff (9/50) n
def heights (n g : ℕ) := Sparse.cutoff (1/2-1/400000) n / g

theorem large_power {a : ℝ} (ha : 0<a) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n:ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop C)

theorem power_gap {a b : ℝ} (hab : a<b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^a ≤ (n:ℝ)^b := by
  filter_upwards [large_power (sub_pos.mpr hab) C,eventually_gt_atTop (0:ℕ)] with n h hn
  rw [Real.rpow_sub (by positivity)] at h
  exact (le_div_iff₀ (by positivity)).mp h

theorem log_gap {a : ℝ} (ha : 0<a) {C : ℝ} (hc : 0<C) :
    ∀ᶠ n : ℕ in atTop, Real.log n ≤ C*(n:ℝ)^a := by
  have small := (isLittleO_log_rpow_atTop ha).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [small.bound hc] with n h
  change ‖Real.log n‖ ≤ C*‖(n:ℝ)^a‖ at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(n:ℝ)^a)] at h
  exact (le_abs_self _).trans h

theorem k_le (n : ℕ) : (k n:ℝ)≤(n:ℝ)^(9/50:ℝ) := Nat.floor_le (by positivity)

theorem k_lower : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(9/50:ℝ)/2 ≤ k n ∧ 2≤k n := by
  filter_upwards [large_power (by norm_num : (0:ℝ)<9/50) 4] with n h
  have he : (n:ℝ)^(9/50:ℝ) < k n + (1:ℝ) := Nat.lt_floor_add_one _
  exact ⟨by linarith,by exact_mod_cast (show (2:ℝ)≤k n by linarith)⟩

theorem k_size : ∀ᶠ n : ℕ in atTop, 100*k n^5 ≤ n := by
  filter_upwards [power_gap (by norm_num : (9/50:ℝ)*(5:ℕ)<1) 100] with n he
  rw [Real.rpow_one,Real.rpow_mul_natCast (by positivity)] at he
  have hc : 100*(k n:ℝ)^5 ≤ (n:ℝ) := by apply le_trans _ he; gcongr; exact k_le _
  exact_mod_cast hc

theorem room : ∀ᶠ n : ℕ in atTop, ∀ g ∈ n.divisors, ∀ b ∈ Records.dropped (Near.K (heights n)) g,
    2*b<n/g := by
  filter_upwards [power_gap (by norm_num : (1/2-1/400000:ℝ)<1) 12] with n h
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

theorem admissible :
    ∀ᶠ n : ℕ in atTop, Majorant.Admissible n (k n) (Near.K (heights n)) (radius n) := by
  filter_upwards [k_lower,k_size,room,eventually_gt_atTop (0:ℕ)] with n hk hs hr hn
  refine ⟨hk.2,hs,hr,?_⟩
  intro g
  exact radius_mem hn (mem_Icc.mp (mem_filter.mp g.property).1).1

end
end A002956.SieveRates
