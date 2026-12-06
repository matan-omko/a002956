import A002956.DeepScale
import A002956.DeepDifference

namespace A002956.Deep.Unsum
open Filter Topology Real Descent Elementary
noncomputable section

/-- A one-step lower bound for the logarithm of the comparison sequence. -/
theorem log_gain {x a b : ℝ} (hx : 1≤x) (ha : 0<a) (hb : 0≤b) (hx' : 6*b/a≤√x) :
    a/(6*√x) ≤ (a*√(x+1)-b*log (x+1)) - (a*√x-b*log x) := by
  have xp : 0<x := by linarith
  have hs : √(x+1) ≤ 2*√x := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt xp.le]
    linarith
  have hd : 1/(3*√x) ≤ √(x+1)-√x := by
    rw [div_le_iff₀ (by positivity)]
    have h := sub_nonneg.mpr (Real.sqrt_le_sqrt (show x ≤ x+1 by linarith))
    nlinarith [mul_nonneg h (sub_nonneg.mpr hs),Real.sq_sqrt xp.le,Real.sq_sqrt
      (show 0≤x+1 by positivity)]
  have hl : log (x+1)-log x ≤ 1/x := by
    rw [← Real.log_div (by positivity) xp.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity : 0<(x+1)/x)).trans_eq
    field_simp
  have he : b*(1/x) ≤ a/(6*√x) := by
    rw [mul_one_div,div_le_div_iff₀ xp (by positivity)]
    have hs := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hx') (sqrt_nonneg x)
    rw [mul_right_comm (√x),← sq,Real.sq_sqrt xp.le] at hs
    linarith
  have ht : a*(1/(3*√x)) = 2*(a/(6*√x)) := by ring
  linarith [mul_le_mul_of_nonneg_left hd ha.le,mul_le_mul_of_nonneg_left hl hb]

def order (g j : ℕ) := colorOrder g + (j:ℝ)/2
def speed (g : ℕ) := c * √(g:ℝ)
def W (g j q : ℕ) := Z (g*q) / ((q:ℝ)^order g j * q)

theorem speed_pos {g : ℕ} (hg : 0<g) : 0<speed g := mul_pos c_pos (by positivity)

theorem W_pos (g j : ℕ) {q : ℕ} (hq : 0<q) : 0<W g j q :=
  div_pos (zpos _) (by positivity)

theorem W_exp (g j : ℕ) {q : ℕ} (hq : 0<q) :
    W g j q = Real.exp (speed g * √q - (order g j+1)*log q) := by
  have hp : (0:ℝ)<q := by exact_mod_cast hq
  rw [W,Z,speed,Nat.cast_mul,Real.sqrt_mul (by positivity),← mul_assoc,Real.exp_sub,
    add_mul,one_mul,Real.exp_add,Real.exp_log hp,Real.rpow_def_of_pos hp,mul_comm (log _)]

theorem W_succ (g j : ℕ) {q : ℕ} (hq : 0<q) : W g (j+1) q = W g j q / √q := by
  have hp : (0:ℝ)<q := by exact_mod_cast hq
  rw [W,W,show order g (j+1) = order g j + 1/2 by unfold order; push_cast; ring,
    Real.rpow_add hp,← Real.sqrt_eq_rpow]
  ring

theorem W_gain {g : ℕ} (hg : 0<g) (j : ℕ) :
    ∀ᶠ q : ℕ in atTop, (speed g/6) * W g (j+1) q ≤ W g j (q+1) - W g j q := by
  have ha := speed_pos hg
  have hb : 0≤order g j+1 := by
    unfold order colorOrder
    linarith [Nat.cast_nonneg (α:=ℝ) g,Nat.cast_nonneg (α:=ℝ) j]
  have ht : Tendsto (fun q : ℕ => √(q:ℝ)) atTop atTop := by
    simp only [sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),
    ht.eventually (eventually_ge_atTop (6*(order g j+1)/speed g))] with q hq hm
  have h := (Real.add_one_le_exp _).trans
    (Real.exp_monotone (log_gain (show (1:ℝ)≤q by exact_mod_cast hq) ha hb hm))
  rw [Real.exp_sub,← W_exp g j hq] at h
  have he := (le_div_iff₀ (W_pos g j hq)).mp h
  rw [W_succ g j hq,W_exp g j (Nat.succ_pos q)]
  push_cast
  apply le_sub_iff_add_le.mpr
  exact le_trans (by apply le_of_eq; ring) he

end
end A002956.Deep.Unsum

namespace A002956.Deep
open Filter Topology Asymptotics Descent Unsum
noncomputable section

/-- The comparison constants do not depend on the order of the difference. -/
theorem Unsum.compare {g : ℕ} (hg : 0<g) :
    ∃ l u : ℝ, 0<l ∧ 0<u ∧ ∀ᶠ q : ℕ in atTop, ∀ j : ℕ,
      l*W g j q ≤ unitRate g j q ∧ unitRate g j q ≤ u*W g j q := by
  obtain ⟨l,u,hl,hu,h⟩ := ordinary Circle.truncation
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  refine ⟨l/g,u/g,by positivity,by positivity,?_⟩
  have ht : Tendsto (fun q : ℕ => g*q) atTop atTop :=
    tendsto_atTop_mono (fun q => Nat.le_mul_of_pos_left q hg) tendsto_id
  filter_upwards [ht.eventually h,eventually_gt_atTop (0:ℕ)] with q he hq
  intro j
  have eq : unitRate g j q =
      partitionPart 1 (g*q)*↑(g*q:ℕ) / ((g:ℝ)*((q:ℝ)^order g j * q)) := by
    rw [unitRate,Nat.cast_mul,order]
    field_simp
    ring
  have ew (v : ℝ) : v/g * W g j q = v*Z (g*q) / ((g:ℝ)*((q:ℝ)^order g j*q)) := by
    unfold W; ring
  rw [eq,ew,ew]
  exact ⟨div_le_div_of_nonneg_right he.1 (by positivity),
    div_le_div_of_nonneg_right he.2 (by positivity)⟩

/-- A discrete antiderivative costs at most a square root in the partition
scale. The arbitrary integration constant is included in the induction base. -/
theorem unsum {g j : ℕ} (hg : 0<g) {f : ℕ → ℝ}
    (hf : (fun q => f (q+1)-f q) =O[atTop] unitRate g (j+1)) :
    f =O[atTop] unitRate g j := by
  obtain ⟨l,u,hl,hu,hcomp⟩ := Unsum.compare hg
  obtain ⟨C,hC,hf'⟩ := isBigO_iff'.mp hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (0:ℕ)).and (hcomp.and (hf'.and (W_gain hg j))))
  have hv := speed_pos hg
  have hp : 0<W g j N := W_pos g j (hN N le_rfl).1
  let D := max (C*u/(speed g/6)) (‖f N‖ / W g j N)
  have hD : C*u/(speed g/6) ≤ D := le_max_left _ _
  have hDp : 0<D := lt_of_lt_of_le (by positivity) hD
  have bound (q : ℕ) (hq : N≤q) : ‖f q‖ ≤ D * W g j q := by
    induction q,hq using Nat.le_induction with
    | base => exact (div_le_iff₀ hp).mp (le_max_right _ _)
    | succ q hq ih =>
      obtain ⟨qp,hco,hd,hw⟩ := hN q hq
      rw [Real.norm_of_nonneg (show 0≤unitRate g (j+1) q by
        unfold unitRate partitionPart; positivity)] at hd
      have hs : ‖f (q+1) - f q‖ ≤ D*(W g j (q+1)-W g j q) := by
        calc
          _ ≤ C*(u*W g (j+1) q) := hd.trans (mul_le_mul_of_nonneg_left (hco _).2 hC.le)
          _ = C*u*W g (j+1) q := by ring
          _ ≤ D*(speed g/6)*W g (j+1) q := mul_le_mul_of_nonneg_right
            ((div_le_iff₀ (by positivity : 0<speed g/6)).mp hD) (W_pos _ _ qp).le
          _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw hDp.le
      rw [mul_sub] at hs
      linarith only [norm_sub_norm_le (f (q+1)) (f q),hs,ih]
  apply isBigO_iff.mpr
  refine ⟨D/l,eventually_atTop.mpr ⟨N,?_⟩⟩
  intro q hq
  have he := (hN q hq).2.1 j
  apply (bound q hq).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  apply le_trans _ (mul_le_mul_of_nonneg_left (he.1.trans (le_abs_self _)) hDp.le)
  ring_nf
  exact le_rfl

end
end A002956.Deep
