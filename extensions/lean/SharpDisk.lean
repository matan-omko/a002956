import A002956.PowerLocal
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Real.Pi.Bounds

namespace A002956.Power.Gevrey
open Elementary Real
noncomputable section
variable {g d L : ℕ} {s : ℂ} {z : ℂ}

def shift (g : ℕ) (s : ℂ) := 24*s-g
def radicand (g : ℕ) (s : ℂ) (z : ℂ) : ℂ := 24+(shift g s : ℂ)*z^2
def root (g : ℕ) (s : ℂ) (z : ℂ) : ℂ := radicand g s z ^ ((1/2:ℝ):ℂ)
def jump (g : ℕ) (s : ℂ) (z : ℂ) : ℂ :=
  (H g:ℂ)*(shift g s:ℂ)*z / (root g s z + (Real.sqrt 24 : ℂ))
def arg (g : ℕ) (s : ℂ) (z : ℂ) : ℂ := z / ((H g:ℂ) * root g s z)
def germ (g d : ℕ) (s : ℂ) (z : ℂ) : ℂ :=
  (lead g:ℂ) * (radicand g s z)^((-(B g):ℝ):ℂ) * Complex.exp (jump g s z) *
    ∑ h ∈ Finset.range (d+1), (Watson.coefficient g h : ℂ) * arg g s z ^ h

theorem root_re {w : ℂ} (hw : w ≠ 0) : 0 ≤ (w ^ ((1/2:ℝ):ℂ)).re := by
  rw [Complex.cpow_def_of_ne_zero hw,Complex.exp_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.log_im,mul_zero,zero_add]
  apply mul_nonneg (exp_pos _).le
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Complex.neg_pi_lt_arg w]) (by linarith [Complex.arg_le_pi w])

theorem H_range (hg : 0<g) : 1/2 ≤ H g ∧ H g ≤ √g := by
  have h1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have h2 : 1 ≤ √g := Real.one_le_sqrt.mpr h1
  unfold H
  constructor
  · nlinarith [Real.pi_gt_three]
  · nlinarith [Real.pi_le_four]

theorem root_norm (hr : 23 ≤ (radicand g s z).re) : 4 ≤ ‖root g s z‖ := by
  rw [root,Complex.norm_cpow_real,←Real.sqrt_eq_rpow]
  apply Real.le_sqrt_of_sq_le
  linarith [Complex.re_le_norm (radicand g s z)]

theorem jump_denom (hr : 23 ≤ (radicand g s z).re) :
    4 ≤ ‖root g s z + (Real.sqrt 24:ℂ)‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.add_re,Complex.ofReal_re]
  have h : radicand g s z ≠ 0 := by intro h; rw [h,Complex.zero_re] at hr; linarith
  exact le_add_of_nonneg_of_le (root_re h) (Real.le_sqrt_of_sq_le (by norm_num))

theorem arg_denom (hr : 23 ≤ (radicand g s z).re) (hl : 1/2 ≤ H g) :
    1 ≤ ‖(H g:ℂ)*root g s z‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤H g)]
  nlinarith [root_norm hr]

def radius (g L : ℕ) : ℝ := √g / (16 * L)
def window (g L : ℕ) : ℝ := 2 * (L:ℝ)^2 / g

theorem disk (hg : 0 < g) (gl : g ≤ L) (hs : ‖s‖ ≤ window g L)
    (hz : ‖z‖ ≤ radius g L) :
    23 ≤ (radicand g s z).re ∧ ‖shift g s‖ ≤ 49 * (L:ℝ)^2 / g := by
  have gp : (0:ℝ) < g := by positivity
  have lp : 0 < L := by omega
  have gl' : (g:ℝ) ≤ L := by exact_mod_cast gl
  have hd : ‖shift g s‖ ≤ 49 * (L:ℝ)^2 / g := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_natCast,Complex.norm_ofNat]
    apply (add_le_add_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 24)) _).trans
    unfold window
    field_simp
    apply div_le_div_of_nonneg_right _ gp.le
    nlinarith
  have ha : ‖(shift g s:ℂ)*z^2‖ ≤ 1 := by
    rw [norm_mul,norm_pow]
    apply (mul_le_mul hd (pow_le_pow_left₀ (norm_nonneg _) hz 2) (by positivity) (by positivity)).trans
    unfold radius
    rw [div_pow,Real.sq_sqrt gp.le]
    field_simp
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (L:ℝ)]
  have hr := (Complex.abs_re_le_norm _).trans ha
  refine ⟨?_,hd⟩
  rw [radicand,Complex.add_re,Complex.re_ofNat]
  linarith [(abs_le.mp hr).1]

theorem germ_diff {f h : ℂ → ℂ} {w : ℂ} (d : ℕ) (hg : 0 < g) (hf : DifferentiableAt ℂ f w)
    (hh : DifferentiableAt ℂ h w) (hr : 23 ≤ (radicand g (f w) (h w)).re) :
    DifferentiableAt ℂ (fun t => germ g d (f t) (h t)) w := by
  have hsl : radicand g (f w) (h w) ∈ Complex.slitPlane := Or.inl (by linarith)
  have hrad : DifferentiableAt ℂ (fun t => radicand g (f t) (h t)) w := by
    unfold radicand shift
    fun_prop
  have hroot : DifferentiableAt ℂ (fun t => root g (f t) (h t)) w := hrad.cpow_const hsl
  have hj : DifferentiableAt ℂ (fun t => jump g (f t) (h t)) w := by
    unfold jump
    apply DifferentiableAt.div _ (hroot.add (differentiableAt_const _))
      (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (jump_denom hr)))
    unfold shift
    fun_prop
  have ha : DifferentiableAt ℂ (fun t => arg g (f t) (h t)) w := by
    unfold arg
    exact hh.div ((differentiableAt_const _).mul hroot)
      (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (arg_denom hr (H_range hg).1)))
  unfold germ
  exact (((differentiableAt_const _).mul (hrad.cpow_const hsl)).mul hj.cexp).mul
    (DifferentiableAt.sum (fun i _ => (differentiableAt_const _).mul (ha.pow i)))

theorem germ_real (d : ℕ) {k : ℕ} {x : ℝ} (hp : 23 ≤ (radicand g k x).re) :
    (germ g d k x).re = shape g d k x := by
  have he : radicand g k x = (R g k x:ℂ) := by simp [R,radicand,shift]
  rw [he,Complex.ofReal_re] at hp
  have hr : 0 ≤ R g k x := by linarith
  have hs : root g k x = (Real.sqrt (R g k x):ℂ) := by
    rw [root,he,Real.sqrt_eq_rpow,Complex.ofReal_cpow hr]
  have hw : (radicand g k x)^((-(B g):ℝ):ℂ) = ((1/R g k x)^B g:ℝ) := by
    rw [he,←Complex.ofReal_cpow hr,Real.rpow_neg hr,one_div,Real.inv_rpow hr]
  have hj : jump g k x = (gap g k x:ℂ) := by simp [jump,hs,gap,shift]
  have ha : arg g k x = ((x/(H g*Real.sqrt (R g k x)):ℝ):ℂ) := by simp [arg,hs]
  have hc : germ g d k x = (shape g d k x:ℂ) := by
    simp only [germ,hw,hj,ha,shape,Complex.ofReal_mul,Complex.ofReal_exp,
      Complex.ofReal_sum,Complex.ofReal_pow]
  rw [hc,Complex.ofReal_re]

end
end A002956.Power.Gevrey
