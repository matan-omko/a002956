import A002956.SecondOrderLayers
import A002956.Unconditional
import A002956.PowerOptimal

namespace A002956.SecondOrder
open Elementary Leading Descent Filter Topology Finset Asymptotics
noncomputable section

/-- Sum all full elementary rows strictly before row g. -/
def earlier (g n : ℕ) : ℝ :=
  ∑ h ∈ rows.filter (· < g), formulaRow elementaryPart h n

theorem split_rows {g : ℕ} (hg : g ∈ rows) (n : ℕ) :
    F n = earlier g n + ((∑ h ∈ rows.filter (g < ·), formulaRow elementaryPart h n)
      + formulaRow elementaryPart g n) := by
  let s := rows.filter (fun h => ¬h<g)
  have h : g ∈ s := mem_filter.mpr ⟨hg,lt_irrefl _⟩
  have hs : s.erase g = rows.filter (g < ·) := by
    ext h
    simp only [s,mem_erase,mem_filter,rows,mem_Icc]
    omega
  rw [← hs,sum_erase_add _ _ h]
  exact (sum_filter_add_sum_filter_not rows (· < g)
    (fun j => formulaRow elementaryPart j n)).symm

theorem layer_replacement {g : ℕ} (hg : g∈rows) :
    Tendsto (fun n : ℕ => (n:ℝ)^colorOrder g*((actual n-F n)/Leading.main n))
      atTop (𝓝 0) := by
  obtain ⟨hp,hu⟩ := mem_Icc.mp hg
  have hpow : ((g-1:ℕ):ℝ)/4 = colorOrder g := by
    rw [Nat.cast_sub hp,Nat.cast_one,colorOrder]
  have hlt : ((g-1:ℕ):ℝ)/4 < 9/4 := by
    rw [hpow,colorOrder]
    linarith [show (g:ℝ)≤9 by exact_mod_cast hu]
  have hs := Power.relative_small (L:=g-1)
    (asymptotic.2.1.trans_isLittleO (Power.faster hlt))
  apply hs.congr'
  filter_upwards with n
  rw [Power.normalized,← sub_div,Power.x_pow,hpow,one_div,div_inv_eq_mul,mul_comm]

theorem later_rows (g : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^colorOrder g *
      ((∑ h ∈ rows.filter (g < ·), formulaRow elementaryPart h n) / Leading.main n))
      atTop (𝓝 0) := by
  have hs := tendsto_finset_sum (rows.filter (g < ·)) (fun h hh =>
    large_row (g:=h) (k:=g) (mem_filter.mp hh).2)
  simpa only [sum_const_zero,Finset.sum_div,mul_sum] using hs

/-- At every order from 0 to 2 in steps of 1/4, subtraction of the complete
earlier rows exposes an arithmetic coefficient supported on multiples of g.
The limit holds along the full sequence of positive integers. -/
theorem residual {g : ℕ} (hg : g∈rows) :
    Tendsto (fun n : ℕ => (n:ℝ)^colorOrder g*((actual n-earlier g n)/Leading.main n)
      - (if g∣n then prefactor g * ((n/g).totient:ℝ)/n.totient else 0)) atTop (𝓝 0) := by
  have h := ((layer_replacement hg).add (later_rows g)).add (layer_limit
    (show 0<g from (mem_Icc.mp hg).1))
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [split_rows hg]
  ring

end
end A002956.SecondOrder
