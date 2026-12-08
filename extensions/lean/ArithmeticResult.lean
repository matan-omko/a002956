import Unconditional

/-! # Paper I, arithmetic error law in the original variables

The cutoff for the finite positive correction is independent of m.
The exponential and logarithmic estimates below refer to the residual
of the uncorrected periodic polynomial. -/
namespace A002956.ArithmeticLaw
noncomputable section
open Filter Real Finset
open scoped Topology

theorem cost_ceiling {n : ℕ} (hn : 0 < n) :
    D n ≤ (√24 + pole) * R n := by
  have hp : 1 ≤ R n := one_le_sqrt.mpr (by exact_mod_cast hn)
  have h1 : 1 ∈ small n := (mem_small hn).mpr ⟨one_dvd _,by simpa only [Nat.cast_one] using hp⟩
  have hr : 0 < R n := zero_lt_one.trans_le hp
  apply (D_le h1).trans
  rw [cost,Nat.cast_one,div_one,div_one,add_mul]
  change 1/2 * log (√24 * R n) + pole * R n ≤ _
  linarith [log_le_sub_one_of_pos (by positivity : 0 < √24 * R n),
    show 0 ≤ √24 * R n by positivity]

theorem cost_envelope {r : ℕ → ℝ} (h : Envelope atTop R D r) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, |r n| ≤ exp (-η*D n) := by
  obtain ⟨ξ,hξ,hb⟩ := h (1/2) (by norm_num) (by norm_num)
  let c := √24 + pole
  have hc : 0 < c := by unfold c; have := pole_pos; positivity
  let η := min (1/4) (ξ/(2*c))
  have hη : 0 < η := by unfold η; positivity
  have h1 : η ≤ 1/4 := min_le_left _ _
  have h2 : η*(2*c) ≤ ξ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_gt_atTop 0,hb,
    D_tendsto.eventually (eventually_ge_atTop (log 2/η))] with n hn he ht
  have hlog := (div_le_iff₀' hη).mp ht
  have h3 := mul_le_mul_of_nonneg_right h1 (D_pos hn).le
  have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ R n from sqrt_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left (show D n ≤ c * R n from cost_ceiling hn) hη.le
  have h6 : exp (-(1-1/2)*D n) + exp (-ξ*R n) ≤ exp (-η*D n) :=
    exp_pair_le (by linarith) (by linarith)
  rw [abs_le]
  exact ⟨by linarith [he.1,exp_pos (-(1+1/2)*D n),exp_pos (-(1-1/2)*D n)],he.2.trans h6⟩

/-- The error is normalized by M(n). The depth may depend on n.
One constant η suffices for the upper bound and the positive regime. -/
theorem signed_error :
    ∃ u K : ℝ, 0 < u ∧ 0 < K ∧ ∀ m : ℕ → ℕ, Proportional u m →
      FamilyLaw (fun n => residual (m n) n) ∧
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
        |residual (m n) n| ≤ exp (-η * D n) ∧
        (D n ≤ η * √(n:ℝ) → 0 < residual (m n) n ∧
          |log (residual (m n) n) + D n| ≤ K *
            (√(D n) * log (2*D n)^5 + (D n)^2/√(n:ℝ))) := by
  obtain ⟨_,K,C,_,hK,hC,ha,h⟩ := corrected_expansion
  refine ⟨1/(4*C^2),512*K+9,by positivity,by positivity,fun m hm => ?_⟩
  have hd := hm.deep (by field_simp : 4*C^2*(1/(4*C^2)) ≤ 1)
  obtain ⟨hf,y,hy,hl⟩ := application h ha hd
  obtain ⟨x,hx,hu⟩ := cost_envelope (h.envelope hd)
  refine ⟨hf,min x y,lt_min hx hy,?_⟩
  filter_upwards [eventually_gt_atTop 0,hu,hl] with n hn hu' hl'
  refine ⟨hu'.trans (exp_monotone (mul_le_mul_of_nonneg_right
    (neg_le_neg (min_le_left _ _)) (D_pos hn).le)),fun hs => ?_⟩
  have he := hl' (hs.trans (mul_le_mul_of_nonneg_right (min_le_right x y) (sqrt_nonneg _)))
  simpa only [logLoss,defectError,one_mul,mul_one] using he

/-- The correction is evaluated in the concrete finite Bessel model.
All truncation orders m use the same secondary sum. -/
theorem fixed_correction :
    ∃ δ C η : ℝ, 0 < δ ∧ 0 < C ∧ 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      Correction.secondary ⌊δ*R n⌋₊ n ≤ exp (-η*D n) ∧
      0 ≤ Correction.secondary ⌊δ*R n⌋₊ n ∧
      (0 < Correction.secondary ⌊δ*R n⌋₊ n ↔
        ∃ g ∈ Correction.rows ⌊δ*R n⌋₊ n, 24 < g) ∧
      ∀ m : ℕ, 0 < m →
        |residual m n - Correction.secondary ⌊δ*R n⌋₊ n| ≤ (C * √((m:ℝ)/R n))^m := by
  obtain ⟨δ,K,hδ,_,hd⟩ := analytic_inputs_uniform
  have he := hd δ hδ le_rfl
  obtain ⟨C,hC,h⟩ := he.corrected
  obtain ⟨_,_,_,_,hs⟩ := he.estimates
  have hraw : RawContributions (secondary (rowsAt (fun j => ⌊δ*R j⌋₊)))
      (rowsAt (fun j => ⌊δ*R j⌋₊)) :=
    ⟨⟨1,one_pos,Eventually.of_forall fun n => by
      unfold secondary; rw [sub_self,abs_zero]; exact (exp_pos _).le⟩,h.rows⟩
  obtain ⟨η,hη,hu⟩ := cost_envelope hraw.envelope
  refine ⟨δ,C,η,hδ,hC,hη,?_⟩
  filter_upwards [eventually_gt_atTop 0,hs,hu] with n hn hx hu'
  have ht : 2*⌊δ*R n⌋₊^2 ≤ n := hx.2.1
  have hlt : (⌊δ*R n⌋₊:ℝ) ≤ R n := le_sqrt_of_sq_le
    (by exact_mod_cast (show ⌊δ*R n⌋₊^2 ≤ n by omega))
  rw [secondary_eq (t:=fun j => ⌊δ*R j⌋₊) hlt] at hu'
  refine ⟨(le_abs_self _).trans hu',Correction.secondary_nonneg ht,
    Correction.secondary_pos_iff ht,fun m hm => ?_⟩
  have hh := h.error m n hm hn
  rw [secondary_eq (t:=fun j => ⌊δ*R j⌋₊) hlt] at hh
  exact hh
/-- Direct sequence formulation at a fixed small proportional depth. -/
theorem exponential_criterion :
    ∃ u : ℝ, 0 < u ∧ ∀ ε : ℝ, 0 < ε → ε ≤ u →
      ∀ v : ℕ → ℕ, Tendsto v atTop atTop →
      ((∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ i in atTop,
        |residual ⌊ε*√(v i:ℝ)⌋₊ (v i)| ≤ M*exp (-c*√(v i:ℝ))) ↔
      (∃ B : ℕ, 0 < B ∧ ∀ᶠ i in atTop,
        (∃ b p : ℕ, b ≤ B ∧ p.Prime ∧ v i = b*p) ∨
        (∃ b p q : ℕ, b ≤ B ∧ p.Prime ∧ q.Prime ∧ p ≤ q ∧
          b*q ≤ B^2*p ∧ v i = b*p*q))) := by
  obtain ⟨u,K,hu,_,h⟩ := arithmetic_error_law
  refine ⟨u,hu,fun ε he he' v hv => ?_⟩
  let m := fun n => ⌊ε*R n⌋₊
  have hd : Proportional u m := by
    obtain ⟨b,hb,hh⟩ := floor_depth (C:=0) he (by norm_num)
    refine ⟨b,hb,?_⟩
    filter_upwards [hh] with n hn
    have hr : 0 ≤ R n := sqrt_nonneg _
    exact ⟨hn.1,(Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right he' hr)⟩
  have hshape := ((h m hd).1 hv).1
  refine hshape.trans ((gap_iff_shape (hv.eventually (eventually_gt_atTop 0))).symm.trans ?_)
  constructor
  · rintro ⟨B,hB,hg⟩
    refine ⟨B,hB,?_⟩
    filter_upwards [hg,hv.eventually (eventually_gt_atTop (B^6))] with i hi hn
    exact (gap_iff_factor hB hn).mp hi
  · rintro ⟨B,hB,hg⟩
    refine ⟨B,hB,?_⟩
    filter_upwards [hg,hv.eventually (eventually_gt_atTop (B^6))] with i hi hn
    exact (gap_iff_factor hB hn).mpr hi

end
end A002956.ArithmeticLaw
