import A002956.CircleProd
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

namespace A002956.Circle
open Filter Topology Finset
noncomputable section

def logDN (n : ℕ) (z : ℂ) :=
  ∑ j ∈ range n, Complex.log (1 - Complex.exp (-((j:ℂ)+1) * z))

theorem logDN_differentiable (n : ℕ) :
    DifferentiableOn ℂ (logDN n) {z : ℂ | 0 < z.re} := by
  apply DifferentiableOn.sum
  intro j _ z hz
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.clog (by fun_prop)
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [Complex.sub_re,Complex.one_re,sub_pos]
  exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans_lt (euler_norm_lt hz j)

theorem open_right_plane : IsOpen {z : ℂ | 0 < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem logDN_uniform {a : ℝ} (ha : 0<a) :
    TendstoUniformlyOn logDN logD atTop {z : ℂ | a ≤ z.re} := by
  have h := summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  unfold logDN logD
  simp only [sub_eq_add_neg]
  apply Complex.tendstoUniformlyOn_tsum_nat_log_one_add _ (h.mul_left (Real.exp (-a)))
  exact Eventually.of_forall fun j z hz => by
    have he : Real.exp (-z.re) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hz)
    rw [norm_neg,norm_euler_term]
    exact mul_le_mul he (pow_le_pow_left₀ (Real.exp_pos _).le he j) (by positivity) (by positivity)

theorem logDN_locally :
    TendstoLocallyUniformlyOn logDN logD atTop {z : ℂ | 0 < z.re} := by
  intro u hu z hz
  have hz' : 0<z.re := hz
  refine ⟨{w : ℂ | z.re/2 ≤ w.re}, nhdsWithin_le_nhds ?_,
    logDN_uniform (half_pos hz') u hu⟩
  exact Complex.continuous_re.continuousAt.preimage_mem_nhds (le_mem_nhds (half_lt_self hz'))

theorem differentiableAt_P {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ P z := by
  have hd := logDN_locally.differentiableOn (Eventually.of_forall logDN_differentiable)
    open_right_plane
  have he : P =ᶠ[𝓝 z] fun w => Complex.exp (-logD w) :=
    (open_right_plane.eventually_mem hz).mono (fun _ hw => P_eq_exp hw)
  exact ((hd.differentiableAt (open_right_plane.mem_nhds hz)).neg.cexp).congr_of_eventuallyEq he

theorem partialP_locally :
    TendstoLocallyUniformlyOn partialP P atTop {z : ℂ | 0 < z.re} := by
  have hc := logDN_locally.continuousOn (Eventually.of_forall fun n =>
    (logDN_differentiable n).continuousOn)
  have he : TendstoLocallyUniformlyOn (fun n z => Complex.exp (-logDN n z))
      (fun z => Complex.exp (-logD z)) atTop {z : ℂ | 0 < z.re} := by
    apply open_right_plane.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro z hz
    have h : Tendsto (fun p : ℕ × ℂ => logD p.2) (atTop ×ˢ 𝓝 z) (𝓝 (logD z)) :=
      (hc.continuousAt (open_right_plane.mem_nhds hz)).tendsto.comp tendsto_snd
    have ht : Tendsto (fun p : ℕ × ℂ => logDN p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (logD z)) :=
      h.congr_uniformity (open_right_plane.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp
        logDN_locally z hz)
    exact (h.neg.cexp.prodMk_nhds ht.neg.cexp).mono_right (nhds_le_uniformity _)
  apply (he.congr_right (fun z hz => (P_eq_exp hz).symm)).congr
  intro n z hz
  simp only [partialP,logDN,Complex.exp_neg,Complex.exp_sum,prod_inv_distrib]
  congr 1
  exact prod_congr rfl fun j _ => Complex.exp_log (euler_ne hz j)

theorem partialP_uniform {K : Set ℂ} (hK : IsCompact K) (hr : ∀ z ∈ K, 0<z.re) :
    TendstoUniformlyOn partialP P atTop K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (partialP_locally.mono (fun z hz => hr z hz))

end
end A002956.Circle
