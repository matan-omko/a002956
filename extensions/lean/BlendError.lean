import SharpBlend

namespace A002956.Power.Gevrey

open Filter Topology Asymptotics Finset

private theorem shift_error {g : ℕ} (hg : 0<g) (d s : ℕ) :
    (fun q : ℕ => prefactor g q * partitionPart g (q+s) -
      (germ g d s ((1/Real.sqrt q:ℝ):ℂ)).re)
    =O[atTop] (fun q : ℕ => (1/Real.sqrt q)^(d+1)) := by
  have hr : ContinuousAt (R g s) 0 := by unfold R; fun_prop
  have hlim := hr.tendsto.comp parameter_limit
  have hr' : 23 < R g s 0 := by norm_num [R]
  have h := normalize_rate hg (Deep.replace_shift (d:=d) hg s)
  refine h.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [shape_eq hg d s, hlim.eventually (eventually_gt_nhds hr')] with q he hq
  have hrad : 23 ≤ (radicand g s ((1/Real.sqrt q:ℝ):ℂ)).re := by
    rw [show radicand g s ((1/Real.sqrt q:ℝ):ℂ) =
      (R g s (1/Real.sqrt q):ℂ) by generalize (1/Real.sqrt q : ℝ) = x; simp [R, radicand, shift], Complex.ofReal_re]
    exact hq.le
  unfold prefactor
  rw [mul_sub,he,germ_real d hrad]

private theorem difference_error {g : ℕ} (hg : 0<g) (d i s : ℕ) :
    (fun q : ℕ => prefactor g q * delta (partitionPart g) i (q+s) -
      (diff (fun v => germ g d v ((1/Real.sqrt q:ℝ):ℂ)) i s).re)
    =O[atTop] (fun q : ℕ => (1/Real.sqrt q)^(d+1)) := by
  induction i generalizing s with
  | zero => exact shift_error hg d s
  | succ i ih =>
    refine ((ih (s+1)).sub (ih s)).congr (fun q => ?_) (fun _ => rfl)
    simp only [delta,diff,Nat.cast_add,Nat.cast_one,Nat.add_assoc,Complex.sub_re]
    ring

/-- The analytic model matches the original row to the first omitted order. -/
theorem blend_error {g d : ℕ} (hg : 0<g) :
    (fun q : ℕ => localValue g d q - (blend g d ((1/Real.sqrt q:ℝ):ℂ)).re)
    =O[atTop] (fun q : ℕ => (1/Real.sqrt q)^(d+1)) := by
  have ht := IsBigO.sum (s:=range (d+1)) (fun j _ =>
    (difference_error hg d j 0).const_mul_left (Deep.coeff g j:ℝ))
  refine ht.congr (fun q => ?_) (fun _ => rfl)
  simp only [localValue,prefactor,blend,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Nat.cast_zero,Nat.add_zero,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

end A002956.Power.Gevrey
