import A002956.Envelope

namespace A002956.Descent
open Filter Asymptotics LiftedParts Elementary Finset
noncomputable section

def Z (n : ℕ) := Real.exp (c*Real.sqrt n)
theorem c_pos : 0<c := by unfold c; positivity
theorem zpos (n : ℕ) : 0<Z n := Real.exp_pos _

theorem ordinary (tr : Truncation) :
    ∃ l u : ℝ, 0<l ∧ 0<u ∧ ∀ᶠ n : ℕ in atTop,
      l*Z n ≤ partitionPart 1 n*n ∧ partitionPart 1 n*n ≤ u*Z n := by
  simpa [normMass,mainExp,colorOrder,Z] using partition_comparison tr (show 1∈rows by decide)

theorem term_scale (tr : Truncation) {g : ℕ} (hg : g∈rows) (b : ℕ) :
    defectTerm g b =O[atTop] Z := by
  have gp : 0<g := (mem_Icc.mp hg).1
  have co : 0≤colorOrder g := by
    have : (1:ℝ)≤g := by exact_mod_cast gp
    unfold colorOrder; linarith
  obtain ⟨_,U,_,hU,hu⟩ := ordinary tr
  obtain ⟨D,hD,hb⟩ := shifts_of_window (window tr hg) gp b
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  have pp : 0≤price g b := by unfold price; positivity
  apply isBigO_iff.mpr
  refine ⟨price g b*D*U,?_⟩
  filter_upwards [hu,eventually_ge_atTop (g*(N+2*b+1))] with n hn hnn
  by_cases hd : g∣n
  · obtain ⟨q,rfl⟩ := hd
    have hh := Nat.le_of_mul_le_mul_left hnn gp
    have q1 : 0<q := by omega
    have gn := Nat.mul_pos gp q1
    have hi := hN q (by omega)
    have hp : 1 ≤ ((g*q:ℕ):ℝ)^colorOrder g :=
      Real.one_le_rpow (by exact_mod_cast gn) co
    have pn : 0≤partitionPart 1 (g*q) := Nat.cast_nonneg _
    have hq := hi.trans (div_le_self (mul_nonneg hD pn) hp)
    have hc : (localCount g b q:ℝ) ≤ price g b*partitionPart g (q+b) := by
      unfold price partitionPart
      exact_mod_cast local_crude gp (by omega : 2*b<q)
    have hl := hc.trans (mul_le_mul_of_nonneg_left hq pp)
    have tm : (q.totient:ℝ)≤((g*q:ℕ):ℝ) := by
      exact_mod_cast (Nat.totient_le q).trans (Nat.le_mul_of_pos_left q gp)
    rw [defectTerm,if_pos (dvd_mul_right g q),Nat.mul_div_cancel_left _ gp,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),Real.norm_eq_abs,abs_of_pos (zpos _)]
    apply (mul_le_mul tm hl (by positivity) (by positivity)).trans
    convert mul_le_mul_of_nonneg_left hn.2 (mul_nonneg pp hD) using 1 <;> ring
  · simp only [defectTerm,if_neg hd,norm_zero]
    positivity

theorem total_scale (tr : Truncation) : total localRow =O[atTop] Z := by
  unfold total
  apply IsBigO.sum
  intro g hg
  have eq : localRow g = fun n => ∑ b ∈ range (maxDefect g+1), defectTerm g b n := by
    funext n
    by_cases h : g∣n <;> simp [localRow,defectTerm,h,mul_sum]
  rw [eq]
  exact IsBigO.sum (fun b _ => term_scale tr hg b)

theorem rate_scale (tr : Truncation) : remainderScale =O[atTop] Z := by
  obtain ⟨_,U,_,hU,hu⟩ := ordinary tr
  apply isBigO_iff.mpr
  refine ⟨U,?_⟩
  filter_upwards [hu,eventually_ge_atTop (1:ℕ)] with n hn h
  have hn1 : (1:ℝ)≤n := by exact_mod_cast h
  have h1 : rate n ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (Real.one_le_rpow hn1 (by norm_num : (0:ℝ) ≤ 9/4)) |>.trans_eq (by norm_num)
  have hs : 0 ≤ scale n := by unfold scale; positivity
  have hr : 0 ≤ rate n := by unfold rate; positivity
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (zpos _),remainderScale,
    abs_of_nonneg (mul_nonneg hs hr)]
  apply (mul_le_of_le_one_right hs h1).trans
  apply le_trans _ hn.2
  rw [mul_comm (partitionPart 1 n)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le n) (Nat.cast_nonneg _)

theorem z_rate (tr : Truncation) :
    (fun n : ℕ => Z n/(n:ℝ)^4) =O[atTop] remainderScale := by
  obtain ⟨l,_,hl,_,hu⟩ := ordinary tr
  apply isBigO_iff.mpr
  refine ⟨1/l,?_⟩
  filter_upwards [hu,eventually_ge_atTop (1:ℕ)] with n hn h
  have hn1 : (1:ℝ)≤n := by exact_mod_cast h
  have hnp : (0:ℝ)<n := by linarith
  have hphi : (1:ℝ)≤n.totient := by exact_mod_cast Nat.totient_pos.mpr h
  have pp : 0≤partitionPart 1 n := Nat.cast_nonneg _
  have hz := zpos n
  have hr : 0≤remainderScale n := by unfold remainderScale scale rate; positivity
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg (by positivity)]
  have he : (n:ℝ)^(9/4:ℝ) ≤ (n:ℝ)^3 := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hh := mul_le_mul hn.1 he (by positivity) (by positivity)
  have bound : l*Z n*(n:ℝ)^(9/4:ℝ) ≤ (n.totient:ℝ)*partitionPart 1 n*n^4 := by
    apply hh.trans
    rw [mul_assoc,← pow_succ',show (3:ℕ)+1=4 by rfl]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left pp hphi) (by positivity)
  unfold remainderScale scale rate
  unfold partitionPart at bound
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end
end A002956.Descent
