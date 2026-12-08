import A002956.Growth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace A002956.Elementary
open Filter Topology LiftedParts
noncomputable section

def c : ℝ := Real.pi * Real.sqrt 24 / 6
def T (g m : ℕ) := 24*(m:ℝ)-g
def X (g m : ℕ) := Real.pi * Real.sqrt ((g:ℝ)*T g m) / 6
def H (g : ℕ) := Real.pi * Real.sqrt g / 6
def A (g : ℕ) := ((g:ℝ)+2)/4
def B (g : ℕ) := colorOrder g+1
def lead (g : ℕ) := 2*Real.pi*(g:ℝ)^A g / Real.sqrt (2*Real.pi*H g)

def term (g h : ℕ) (x : ℝ) :=
  (-1:ℝ)^h / (Nat.factorial h * (8*x)^h) *
    ∏ i ∈ Finset.range h, (((g:ℝ)+2)^2 - (2*((i:ℝ)+1)-1)^2)

def series (g : ℕ) (x : ℝ) := ∑ h ∈ Finset.range (degree g+1), term g h x

theorem series_limit (g : ℕ) : Tendsto (series g) atTop (𝓝 1) := by
  have part (h : ℕ) (_ : h ∈ Finset.range (degree g+1)) :
      Tendsto (term g h) atTop (𝓝 (if h=0 then 1 else 0)) := by
    by_cases hz : h=0
    · subst h
      rw [show term g 0 = fun _ => (1:ℝ) by funext x; simp [term]]
      simp only [if_pos rfl]; exact tendsto_const_nhds
    have he : Tendsto (fun x : ℝ => (h.factorial:ℝ)*(8*x)^h) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) ((tendsto_pow_atTop hz).comp
        (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<8)))
    simp only [if_neg hz]
    unfold term
    simpa only [zero_mul] using (he.const_div_atTop ((-1:ℝ)^h)).mul_const
      (∏ i ∈ Finset.range h, (((g:ℝ)+2)^2 - (2*((i:ℝ)+1)-1)^2))
  simpa [series] using tendsto_finset_sum _ part

theorem X_limit {g : ℕ} (hg : 0<g) : Tendsto (X g) atTop atTop := by
  have hp : (0:ℝ)<g := by exact_mod_cast hg
  have ht : Tendsto (T g) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [eventually_ge_atTop g] with n hn
    unfold T
    linarith [show (g:ℝ)≤n by exact_mod_cast hn]
  have hsq : Tendsto Real.sqrt atTop atTop := by
    simpa only [funext Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2))
  exact ((hsq.comp (ht.const_mul_atTop hp)).const_mul_atTop Real.pi_pos).atTop_div_const
    (by norm_num : (0:ℝ)<6)

theorem exp_window {g m : ℕ} (hg : 0<g) (hm : g≤m) :
    X g m ≤ c*Real.sqrt ((g:ℝ)*m) ∧
    c*Real.sqrt ((g:ℝ)*m) ≤ X g m + Real.pi*g/6 := by
  have hp : (0:ℝ)<g := by exact_mod_cast hg
  have mg : (g:ℝ)≤m := by exact_mod_cast hm
  have ht : 0<T g m := by unfold T; linarith
  have eq : c*Real.sqrt ((g:ℝ)*m) =
      Real.pi * Real.sqrt ((g:ℝ)*T g m+(g:ℝ)^2)/6 := by
    rw [show (g:ℝ)*T g m+(g:ℝ)^2 = 24*((g:ℝ)*m) by unfold T; ring,
       Real.sqrt_mul (by norm_num : (0:ℝ)≤24)]
    unfold c
    ring
  have he : Real.sqrt ((g:ℝ)*T g m+(g:ℝ)^2) ≤ Real.sqrt ((g:ℝ)*T g m)+g := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt (show 0≤(g:ℝ)*T g m by positivity),
      mul_nonneg (Real.sqrt_nonneg ((g:ℝ)*T g m)) hp.le]
  rw [eq]
  unfold X
  constructor
  · gcongr; exact le_add_of_nonneg_right (by positivity)
  · linarith [mul_le_mul_of_nonneg_left he Real.pi_pos.le]

theorem normal {g m : ℕ} (hg : 0<g) (hm : g≤m) :
    elementaryPart g m * (m:ℝ)^colorOrder g * m =
      lead g * ((m:ℝ)/T g m)^B g * series g (X g m) * Real.exp (X g m) := by
  have hp : (0:ℝ)<g := by exact_mod_cast hg
  have mg : (g:ℝ)≤m := by exact_mod_cast hm
  have mp := hp.trans_le mg
  have ht : 0<T g m := by unfold T; linarith
  have hpow : Real.sqrt (2*Real.pi*X g m) =
      Real.sqrt (2*Real.pi*H g) * T g m ^ (1/4:ℝ) := by
    rw [show X g m = H g * Real.sqrt (T g m) by
          unfold X H; rw [Real.sqrt_mul hp.le]; ring,← mul_assoc,
          Real.sqrt_mul (show 0≤2*Real.pi*H g by unfold H; positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul ht.le]
    norm_num
  have ha : B g = A g+1/4 := by unfold B A colorOrder; ring
  have h1 : (m:ℝ)^B g = (m:ℝ)^colorOrder g*m := by
    rw [B,Real.rpow_add mp,Real.rpow_one]
  have h2 : T g m^B g = T g m^A g*T g m^(1/4:ℝ) := by
    rw [ha,Real.rpow_add ht]
  change 2 * Real.pi * ((g:ℝ)/T g m)^A g * Real.exp (X g m) /
    Real.sqrt (2*Real.pi*X g m) * series g (X g m) * (m:ℝ)^colorOrder g*m = _
  rw [hpow,Real.div_rpow hp.le ht.le,Real.div_rpow mp.le ht.le,h1,h2,lead]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end A002956.Elementary
