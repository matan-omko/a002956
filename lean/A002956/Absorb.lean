import A002956.MassScale

namespace A002956.Descent
open Filter Asymptotics Elementary Finset
noncomputable section

def Budget (n e : ℕ) := ((e:ℝ)+4)*Real.log n ≤ c/4*Real.sqrt n

/-- An arbitrary polynomial with this logarithmic budget still leaves
a four-power saving after descent to a proper subgroup. -/
theorem shrink {n j e : ℕ} (hn : 2≤n) (hj : j≤n/2) (sm : Budget n e) :
    (n:ℝ)^e * Z j ≤ Z n / (n:ℝ)^4 := by
  have np : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have jt : 2*(j:ℝ)≤n := by exact_mod_cast (show 2*j≤n by omega)
  have hs : Real.sqrt j ≤ 3/4 * Real.sqrt n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt np.le]
  rw [le_div_iff₀ (by positivity),mul_right_comm,← pow_add,Z,Z]
  have he : (n:ℝ)^(e+4) = Real.exp (((e:ℝ)+4)*Real.log n) := by
    rw [show (e:ℝ)+4=((e+4:ℕ):ℝ) by push_cast; rfl,Real.exp_nat_mul,Real.exp_log np]
  rw [he,← Real.exp_add,Real.exp_le_exp]
  unfold Budget at sm
  linarith [mul_le_mul_of_nonneg_left hs c_pos.le]

theorem recurse {n e : ℕ} (hn : 2≤n) (sm : Budget n e) {C : ℝ} (hc : 0≤C)
    (ih : ∀ j<n, actual j ≤ C*Z j) :
    (n:ℝ)^e * previous n ≤ C*(Z n/(n:ℝ)^4) := by
  obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup (range (n/2+1)) (by simp) a
  have hs := mem_range.mp hj
  rw [previous,eq]
  apply (mul_le_mul_of_nonneg_left (ih j (by omega)) (by positivity : 0≤(n:ℝ)^e)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (shrink hn (by omega) sm) hc

/-- No asymptotic information about the atom count is used in the base
case. A maximum over a finite interval supplies a single induction constant. -/
theorem induction_bound {e : ℕ → ℕ} {F : ℕ → ℝ} (hF : F =O[atTop] Z)
    (budget : ∀ᶠ n in atTop, Budget n (e n))
    (step : ∀ᶠ n in atTop, actual n ≤ F n + (n:ℝ)^e n*previous n) :
    ∃ C : ℝ, 0≤C ∧ ∀ n, actual n ≤ C*Z n := by
  obtain ⟨B,hB,hb⟩ := isBigO_iff'.mp hF
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.and (budget.and (step.and (eventually_ge_atTop (2:ℕ)))))
  let C := 2*B+(previous (2*N):ℝ)
  have cp : 0≤C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<N
    · have hle : a n ≤ previous (2*N) := le_sup
        (mem_range.mpr (by omega : n<(2*N)/2+1))
      have hz : 1≤Z n := Real.one_le_exp (by exact mul_nonneg c_pos.le (Real.sqrt_nonneg _))
      apply le_trans _ (le_mul_of_one_le_right cp hz)
      have ha : actual n≤(previous (2*N):ℝ) := by unfold actual; exact_mod_cast hle
      unfold C; linarith
    obtain ⟨hf,hs,st,hn⟩ := hN n (by omega)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (zpos n)] at hf
    have hrem := recurse hn hs cp ih
    have htwo : (2:ℝ)≤(n:ℝ)^4 := by
      have rn : (2:ℝ)≤n := by exact_mod_cast hn
      exact rn.trans (le_self_pow₀ (by linarith) (by decide))
    have low := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (zpos n).le (by norm_num : (0:ℝ)<2) htwo) cp
    have bc : 2*B≤C := le_add_of_nonneg_right (by positivity)
    apply st.trans
    apply (add_le_add ((le_abs_self _).trans hf) (hrem.trans low)).trans
    have b2 : B ≤ C/2 := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((mul_comm B 2).trans_le bc)
    have hbC := mul_le_mul_of_nonneg_right b2 (zpos n).le
    exact (add_le_add hbC le_rfl).trans_eq (by ring)

theorem absorb (tr : Truncation) {e : ℕ → ℕ} {F : ℕ → ℝ}
    (hF : F =O[atTop] remainderScale)
    (budget : ∀ᶠ n in atTop, Budget n (e n))
    (step : ∀ᶠ n in atTop, |actual n - total localRow n| ≤ F n + (n:ℝ)^e n*previous n) :
    (fun n => actual n - total localRow n) =O[atTop] remainderScale := by
  have he := (total_scale tr).add (hF.trans (rate_scale tr))
  obtain ⟨C,hc,ih⟩ := induction_bound he budget (by
    filter_upwards [step] with n h
    change actual n ≤ total localRow n + F n + _
    linarith [le_abs_self (actual n-total localRow n)])
  have hbound := hF.add ((z_rate tr).const_mul_left C)
  apply IsBigO.trans _ hbound
  apply isBigO_iff.mpr
  refine ⟨1,?_⟩
  filter_upwards [step,budget,eventually_ge_atTop (2:ℕ)] with n s b hn
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  exact s.trans (add_le_add_left (recurse hn b hc (fun j _ => ih j)) _)

end
end A002956.Descent
