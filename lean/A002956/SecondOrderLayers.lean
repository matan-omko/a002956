import A002956.Leading

namespace A002956.SecondOrder
open Elementary Leading Descent Filter Topology Finset
noncomputable section

/-- Row normalization on the subsequence n = g*m, before inserting the
totient quotient. The change of variable contributes exactly g^(colorOrder k+1). -/
def rowAmplitude (k g m : ℕ) : ℝ :=
  (g:ℝ)^(colorOrder k+1) * (((m:ℝ)^(colorOrder k)*m / Z (g*m)) * value g m) / K

theorem row_factor {g : ℕ} (k : ℕ) (hg : 0<g) (m : ℕ) :
    (↑(g*m:ℕ):ℝ)^(colorOrder k)*(formulaRow elementaryPart g (g*m) / Leading.main (g*m)) =
      rowAmplitude k g m * (m.totient:ℝ)/(g*m).totient := by
  rw [ratio,formulaRow,if_pos (dvd_mul_right g m),Nat.mul_div_cancel_left _ hg]
  change _ * (unitScale (g*m) * (↑m.totient * value g m) / K) = _
  have gp : 0<(g:ℝ) := by exact_mod_cast hg
  rw [unitScale,rowAmplitude,Nat.cast_mul,Real.mul_rpow gp.le (Nat.cast_nonneg m),
    Real.rpow_add gp,Real.rpow_one]
  ring

theorem row_transfer {k g : ℕ} (hg : 0<g) {c : ℝ}
    (hc : Tendsto (rowAmplitude k g) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(colorOrder k)*(formulaRow elementaryPart g n / Leading.main n)
      - (if g∣n then c * ((n/g).totient:ℝ)/n.totient else 0)) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => n/g) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b*g)] with n hn
    exact (Nat.le_div_iff_mul_le hg).mpr hn
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hh := ((hc.comp hd).sub_const c).abs
  rw [sub_self,abs_zero] at hh
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hh
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  by_cases h : g∣n
  · obtain ⟨m,rfl⟩ := h
    have ht : (0:ℝ)<(g*m).totient := by exact_mod_cast Nat.totient_pos.mpr hn
    have hm : (m.totient:ℝ)≤(g*m).totient := by
      exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hn)
        (Nat.totient_dvd_of_dvd (dvd_mul_left m g))
    simp only [row_factor k hg,Function.comp_apply,if_pos (dvd_mul_right g m),
      Nat.mul_div_cancel_left _ hg]
    rw [← sub_div,← sub_mul,mul_div_assoc,abs_mul,abs_of_nonneg (by positivity :
      (0:ℝ)≤(m.totient:ℝ)/(g*m).totient)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one ht).mpr hm)
  · simp only [formulaRow,if_neg h,zero_div,mul_zero,sub_zero,abs_zero]
    exact abs_nonneg _

theorem large_amplitude {k g : ℕ} (hg : k<g) :
    Tendsto (rowAmplitude k g) atTop (𝓝 0) := by
  have ho : 0<colorOrder g-colorOrder k := by
    unfold colorOrder
    have : (k:ℝ)<g := by exact_mod_cast hg
    linarith
  have h := (value_limit (show 0<g by omega)).div_atTop
    ((tendsto_rpow_atTop ho).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hh := (h.const_mul ((g:ℝ)^(colorOrder k+1))).div_const K
  rw [mul_zero,zero_div] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  simp only [Function.comp_apply,rowAmplitude,Real.rpow_sub mp]
  have hp := (Real.rpow_pos_of_pos mp (colorOrder g)).ne'
  rw [div_div_eq_mul_div]
  have he : ∀ z : ℝ, (m:ℝ)^colorOrder g * z / (m:ℝ)^colorOrder g = z :=
    fun z => mul_div_cancel_left₀ z hp
  rw [show (m:ℝ)^colorOrder g * m / Z (g*m) * value g m * (m:ℝ)^(colorOrder k) =
      (m:ℝ)^colorOrder g * (m / Z (g*m) * value g m * (m:ℝ)^(colorOrder k)) by ring,he]
  ring

theorem large_row {k g : ℕ} (hg : k<g) :
    Tendsto (fun n : ℕ => (n:ℝ)^(colorOrder k)*(formulaRow elementaryPart g n / Leading.main n))
      atTop (𝓝 0) := by
  simpa only [zero_mul,zero_div,ite_self,sub_zero] using
    row_transfer (by omega : 0<g) (large_amplitude hg)


def prefactor (g : ℕ) : ℝ :=
  (g:ℝ)^(colorOrder g+1) * (coeff g 0 * amplitude g) / K

theorem layer_limit {g : ℕ} (hg : 0<g) :
    Tendsto (fun n : ℕ => (n:ℝ)^(colorOrder g)*(formulaRow elementaryPart g n / Leading.main n)
      - (if g∣n then prefactor g * ((n/g).totient:ℝ)/n.totient else 0)) atTop (𝓝 0) := by
  apply row_transfer hg
  exact ((value_limit hg).const_mul ((g:ℝ)^(colorOrder g+1))).div_const K

end
end A002956.SecondOrder
