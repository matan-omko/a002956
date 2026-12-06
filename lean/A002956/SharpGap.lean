import A002956.Leading

namespace A002956.Sharp
open Filter Topology Finset Leading Descent
noncomputable section

/-- Twice a sufficiently large prime isolates rows one and two. -/
theorem isolate (f : ℕ → ℕ → ℝ) {p : ℕ} (hp : Nat.Prime p) (h : 9 < p) :
    total (formulaRow f) (2*p) =
      formulaRow f 1 (2*p) + formulaRow f 2 (2*p) := by
  unfold total
  rw [← add_sum_erase _ _ (show 1 ∈ rows by decide),
    ← add_sum_erase _ _ (show 2 ∈ rows.erase 1 by decide)]
  have hz : ∀ g ∈ (rows.erase 1).erase 2, formulaRow f g (2*p) = 0 := by
    intro g hg
    obtain ⟨h2,hg⟩ := mem_erase.mp hg
    obtain ⟨h1,hg⟩ := mem_erase.mp hg
    obtain ⟨hl,hu⟩ := mem_Icc.mp hg
    have hc : Nat.Coprime p g := hp.coprime_iff_not_dvd.mpr fun hd =>
      not_le.mpr (show g < p by omega) (Nat.le_of_dvd hl hd)
    have hn : ¬g ∣ 2*p := fun hd =>
      not_le.mpr (show 2 < g by omega) (Nat.le_of_dvd (by decide) (hc.symm.dvd_of_dvd_mul_right hd))
    exact if_neg hn
  rw [sum_eq_zero hz,add_zero]

def scaledTwo (m : ℕ) : ℝ :=
  (m:ℝ)^2 * ((m:ℝ)^(1/4:ℝ)*m / Z (2*m)) *
    ((∑ j ∈ range (degree 2+1), coeff 2 j * delta (partitionPart 2) j m) - value 2 m)

theorem normalize {p : ℕ} (hp : Nat.Prime p) (h : 9 < p) :
    ((2*p:ℕ):ℝ)^(9/4:ℝ) *
      ((formulaRow partitionPart 2 (2*p)-formulaRow elementaryPart 2 (2*p))/Leading.main (2*p)) =
      ((2:ℝ)^(9/4:ℝ)*2/K) * scaledTwo p := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have ht : (0:ℝ)<p.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have ho : ¬2 ∣ p := by have := hp.eq_two_or_odd; omega
  rw [show (formulaRow partitionPart 2 (2*p)-formulaRow elementaryPart 2 (2*p))/Leading.main (2*p)
        = unitScale (2*p)*(formulaRow partitionPart 2 (2*p)-formulaRow elementaryPart 2 (2*p))/K
        from ratio (fun n => formulaRow partitionPart 2 n - formulaRow elementaryPart 2 n) (2*p)]
  rw [formulaRow,formulaRow,if_pos (dvd_mul_right 2 p),if_pos (dvd_mul_right 2 p),
    Nat.mul_div_cancel_left _ (by decide : 0<2)]
  unfold scaledTwo value coeff unitScale
  rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two ho,
    show (2:ℕ)-1=1 by decide,one_mul,Nat.cast_mul,Nat.cast_ofNat,
    Real.mul_rpow (by norm_num) hp'.le,
    show (p:ℝ)^(9/4:ℝ) = (p:ℝ)^2*(p:ℝ)^(1/4:ℝ) by
      rw [← Real.rpow_two,← Real.rpow_add hp']; norm_num,
    ← mul_sub, ← mul_assoc _ (p.totient:ℝ) _, show (2:ℝ)*p / (↑p.totient*Z (2*p))*↑p.totient =
      2*p / Z (2*p) by rw [mul_comm (p.totient:ℝ),←div_div,div_mul_cancel₀ _ ht.ne']]
  ring

theorem limit_of_two {L : ℝ}
    (h₁ : Tendsto (fun n : ℕ => (n:ℝ)^(9/4:ℝ) *
      ((formulaRow partitionPart 1 n - formulaRow elementaryPart 1 n) / Leading.main n)) atTop (𝓝 0))
    (h₂ : Tendsto scaledTwo atTop (𝓝 L)) :
    Tendsto (fun p : ℕ => ((2*p:ℕ):ℝ)^(9/4:ℝ) * ((E (2*p)-F (2*p)) / Leading.main (2*p)))
      (atTop ⊓ Filter.principal {p : ℕ | Nat.Prime p}) (𝓝 (((2:ℝ)^(9/4:ℝ)*2/K) * L)) := by
  have hd : Tendsto (fun p : ℕ => 2*p) atTop atTop := tendsto_atTop_mono
    (fun p => show p ≤ 2*p by omega) tendsto_id
  have ha := (h₁.comp hd).add (h₂.const_mul ((2:ℝ)^(9/4:ℝ)*2/K))
  rw [zero_add] at ha
  apply (ha.mono_left inf_le_left).congr'
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_gt_atTop 9] with p h hp
  simp only [Function.comp_apply,E,F,isolate _ hp h,← normalize hp h]
  ring

end
end A002956.Sharp
