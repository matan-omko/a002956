import A002956.Duplicate
namespace A002956.SieveRates
open Filter Asymptotics Finset Elementary Descent Euler LiftedParts Real
noncomputable section

def scrap (n : ℕ) := Sparse.cutoff (1/2-1/100000) n
def R (n : ℕ) := (n:ℝ)^(1/2-1/400000:ℝ)
def charge (n : ℕ) := ((3*scrap n+8 : ℕ):ℝ)*log n

theorem charge_le {a C : ℝ} (ha : 1/2-1/100000<a) (hc : 0<C) :
    ∀ᶠ n : ℕ in atTop, charge n ≤ C*(n:ℝ)^a := by
  filter_upwards [log_gap (sub_pos.mpr ha) (show 0<C/11 by positivity),
    eventually_gt_atTop (0:ℕ)] with n hl hn
  have h1 : (1:ℝ)≤n := by exact_mod_cast hn
  have h2 : (scrap n:ℝ) ≤ (n:ℝ)^(1/2-1/100000:ℝ) := Nat.floor_le (by positivity)
  have hb := Real.one_le_rpow h1 (by norm_num : (0:ℝ)≤1/2-1/100000)
  unfold charge
  push_cast
  calc
    _ ≤ (11*(n:ℝ)^(1/2-1/100000:ℝ)) * (C/11*(n:ℝ)^(a-(1/2-1/100000))) :=
      mul_le_mul (by linarith) hl (log_nonneg h1) (by positivity)
    _ = _ := by rw [rpow_sub (by positivity : (0:ℝ)<n) a (1/2-1/100000)]; field_simp

structure Ready (n : ℕ) : Prop where
  pos : 0<n
  room : 36*R n ≤ n
  small : (2:ℝ)^12*(c/2*12)*R n ≤ exp (-1)*√n
  direct : charge n ≤ (1/8)*R n
  gap : charge n ≤ c/8*√n
  large : charge n ≤ 1/c*√n
  deep : charge n ≤ c/8*((R n)^2/√n)

theorem ready : ∀ᶠ n : ℕ in atTop, Ready n := by
  have hc := c_pos
  filter_upwards [eventually_gt_atTop (0:ℕ),
    power_gap (by norm_num : (1/2-1/400000:ℝ)<1) 36,
    power_gap (by norm_num : (1/2-1/400000:ℝ)<1/2) ((2:ℝ)^12*(c/2*12)/exp (-1)),
    charge_le (by norm_num : (1/2-1/100000:ℝ)<1/2-1/400000) (by norm_num : (0:ℝ)<1/8),
    charge_le (by norm_num : (1/2-1/100000:ℝ)<1/2) (show 0<c/8 by positivity),
    charge_le (by norm_num : (1/2-1/100000:ℝ)<1/2) (show 0<1/c by positivity),
    charge_le (by norm_num : (1/2-1/100000:ℝ)<(1/2-1/400000)*(2:ℕ)-1/2)
      (show 0<c/8 by positivity)] with n hn hr hs hd hg hl he
  rw [rpow_one] at hr
  rw [div_mul_eq_mul_div,div_le_iff₀ (exp_pos _),mul_comm _ (exp _)] at hs
  rw [rpow_sub (by positivity),rpow_mul_natCast (by positivity)] at he
  simp only [← sqrt_eq_rpow] at hs hg hl he
  exact ⟨hn,hr,hs,hd,hg,hl,he⟩

theorem height_range {g : ℕ} (hg : 0<g) (n : ℕ) :
    (g:ℝ)*heights n g ≤ R n ∧ R n < (g:ℝ)*(heights n g+1) := by
  let v := Sparse.cutoff (1/2-1/400000) n
  have hv : (v:ℝ)≤R n := Nat.floor_le (by positivity)
  have hv' : R n < (v:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨le_trans ?_ hv,hv'.trans_le ?_⟩
  · exact_mod_cast Nat.mul_div_le v g
  · exact_mod_cast Nat.lt_mul_div_succ v hg

theorem saving_log {u : ℝ} (hu : 0<u) :
    1/(2+u) ≤ 1/2 * log (1+2/u) := by
  have h := log_le_sub_one_of_pos (show 0<(1+2/u)⁻¹ by positivity)
  rw [log_inv,show (1+2/u)⁻¹ = 1-2*(1/(2+u)) by field_simp; ring_nf; simp] at h
  linarith

theorem height_room {g q : ℕ} (hg : 0<g) (h : Ready (g*q)) :
    36*heights (g*q) g ≤ q := by
  apply Nat.le_of_mul_le_mul_left _ hg
  have he := (mul_le_mul_of_nonneg_left (height_range hg (g*q)).1
    (by norm_num : (0:ℝ)≤36)).trans h.room
  rw [← mul_assoc,mul_comm (36:ℝ),mul_assoc] at he
  exact_mod_cast he

end
end A002956.SieveRates
