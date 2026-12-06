import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic

namespace A002956.DistributionAll
open Filter Topology Finset
noncomputable section

variable {p : ℕ} {R f : ℕ → ℝ}

/-- A complete period is used for the comparison mean. The samples
on the left run from 1 to N, even when p does not divide N. -/
theorem periodic_mean (hp : 0<p) (hR : Function.Periodic R p) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ i ∈ range N, R (i+1)) atTop
      (𝓝 ((p:ℝ)⁻¹ * ∑ r ∈ range p, R r)) := by
  let m := (p:ℝ)⁻¹ * ∑ r ∈ range p, R r
  let D (n : ℕ) := (∑ i ∈ range n, R (i+1)) - n*m
  have he : (∑ i ∈ range p, R (i+1)) = ∑ i ∈ range p, R i := by
    have h := sum_range_succ' R p
    rw [sum_range_succ,show R p=R 0 by simpa using hR 0] at h
    exact (add_right_cancel h).symm
  have hd : Function.Periodic D p := by
    intro n
    have hh (i : ℕ) : R (p+i+1) = R (i+1) := by
      rw [show p+i+1=i+1+p by omega,hR (i+1)]
    have hm : (p:ℝ)*m = ∑ i ∈ range p, R i :=
      mul_inv_cancel_left₀ (by positivity) _
    rw [Nat.add_comm n p]
    unfold D
    rw [sum_range_add,he,Nat.cast_add,add_mul,hm]
    simp_rw [hh]
    ring
  let B := ∑ r ∈ range p, |D r|
  have hb (n : ℕ) : |D n| ≤ B := by
    rw [← hd.map_mod_nat n]
    exact single_le_sum (fun i _ => abs_nonneg (D i)) (mem_range.mpr (Nat.mod_lt n hp))
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * D n) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * B) atTop (𝓝 0) := by
      simpa using (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.mul_const B
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ ht
    filter_upwards with n
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (hb n) (by positivity)
  have ht := hlim.add_const m
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold D
  rw [mul_sub,inv_mul_cancel_left₀ (by positivity),sub_add_cancel]

theorem observable_difference (hp : 0<p) (hR : Function.Periodic R p)
    (h : Tendsto (fun n => f n - R n) atTop (𝓝 0)) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Tendsto (fun n => φ (f n) - φ (R n)) atTop (𝓝 0) := by
  have one (r : ℕ) : Tendsto (fun n => φ (f n - R n + R r) - φ (R r)) atTop (𝓝 0) := by
    have ht := (hφ.tendsto (0+R r)).comp (h.add_const (R r))
    rw [zero_add] at ht
    simpa only [Function.comp_apply,sub_self] using ht.sub_const (φ (R r))
  intro S hS
  have hu : ∀ᶠ n in atTop, ∀ r ∈ range p, φ (f n - R n + R r) - φ (R r) ∈ S :=
    (eventually_all _).mpr fun r _ => (one r).eventually hS
  change ∀ᶠ n in atTop, φ (f n) - φ (R n) ∈ S
  filter_upwards [hu] with n hn
  simpa only [hR.map_mod_nat,sub_add_cancel] using hn (n%p) (mem_range.mpr (Nat.mod_lt n hp))

theorem empirical (hp : 0<p) (hR : Function.Periodic R p)
    (h : Tendsto (fun n => f n - R n) atTop (𝓝 0)) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ i ∈ range N, φ (f (i+1))) atTop
      (𝓝 ((p:ℝ)⁻¹ * ∑ r ∈ range p, φ (R r))) := by
  have hp' : Function.Periodic (fun n => φ (R n)) p := fun n => congrArg φ (hR n)
  have hd := ((observable_difference hp hR h φ hφ).comp (tendsto_add_atTop_nat 1)).cesaro
  have ht := hd.add (periodic_mean hp hp')
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards with N
  simp only [Function.comp_apply,sum_sub_distrib,mul_sub,sub_add_cancel]

end
end A002956.DistributionAll

namespace A002956.DistributionAll
open Filter Topology Finset
noncomputable section

variable {p : ℕ} {R f : ℕ → ℝ}

theorem progression (hp : 0<p) (hR : Function.Periodic R p)
    (h : Tendsto (fun n => f n - R n) atTop (𝓝 0)) (r : ℕ) :
    Tendsto (fun i : ℕ => f (r+i*p)) atTop (𝓝 (R r)) := by
  have he : Tendsto (fun i : ℕ => r+i*p) atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_mul_of_pos_right i hp).trans
      (Nat.le_add_left _ _)) tendsto_id
  have ht := (h.comp he).add_const (R r)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards with i
  have hv : R (r+i*p) = R r := by simpa using (hR.nat_mul i) r
  simp only [Function.comp_apply,hv,sub_add_cancel]

theorem cluster (hp : 0<p) (hR : Function.Periodic R p)
    (h : Tendsto (fun n => f n - R n) atTop (𝓝 0)) (y : ℝ) :
    MapClusterPt y atTop f ↔ ∃ r < p, R r = y := by
  constructor
  · intro hy
    let F := comap f (𝓝 y) ⊓ (atTop : Filter ℕ)
    haveI : NeBot F := by
      simpa only [MapClusterPt,ClusterPt,← Filter.push_pull',map_neBot_iff,F] using hy
    have hf : Tendsto f F (𝓝 y) := tendsto_comap.mono_left inf_le_left
    have hr : Tendsto R F (𝓝 y) := by
      have ht := hf.sub (h.mono_left (show F ≤ atTop from inf_le_right))
      simpa only [sub_zero,sub_sub_cancel] using ht
    have hc := ((Set.finite_Iio p).image R).isClosed
    exact hc.mem_of_tendsto hr (Eventually.of_forall fun n =>
      ⟨n%p, Nat.mod_lt n hp,hR.map_mod_nat n⟩)
  · rintro ⟨r,_,rfl⟩
    have he : Tendsto (fun i : ℕ => r+i*p) atTop atTop :=
      tendsto_atTop_mono (fun i => (Nat.le_mul_of_pos_right i hp).trans
        (Nat.le_add_left _ _)) tendsto_id
    exact MapClusterPt.of_comp he (progression hp hR h r).mapClusterPt

/-- The limiting measure gives each residue mass 1/p. Equal profile
values contribute repeatedly, once for each residue realizing them. -/
structure Law (f R : ℕ → ℝ) (p : ℕ) : Prop where
  empirical : ∀ φ : ℝ → ℝ, Continuous φ →
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ i ∈ range N, φ (f (i+1))) atTop
      (𝓝 ((p:ℝ)⁻¹ * ∑ r ∈ range p, φ (R r)))
  cluster : ∀ y, MapClusterPt y atTop f ↔ ∃ r < p, R r = y
  progression : ∀ r : ℕ, Tendsto (fun i : ℕ => f (r+i*p)) atTop (𝓝 (R r))

theorem law (hp : 0<p) (hR : Function.Periodic R p)
    (h : Tendsto (fun n => f n - R n) atTop (𝓝 0)) : Law f R p :=
  ⟨empirical hp hR h,cluster hp hR h,progression hp hR h⟩

end
end A002956.DistributionAll
