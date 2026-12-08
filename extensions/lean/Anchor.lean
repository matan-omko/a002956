import CountingLaw
import CorrectedExpansion
import CapEndpoint
import DescentBound

/-! Reduction to analytic estimates at a single reference depth.
The two comparisons and the upper and logarithmic row estimates remain
hypotheses. Positivity, descent and the arithmetic conclusions are proved. -/
namespace A002956.ArithmeticLaw
noncomputable section
open Filter Finset Real PolarEnvelope
open scoped Topology

def coefD : ℝ := 2 * (24 * 72000^2 * 16 * 9)

def rowsAt (t : ℕ → ℕ) (n g : ℕ) :=
  if g ≤ t n then Correction.secondaryRow (t n) n g else 0

theorem secondary_eq {t : ℕ → ℕ} {n : ℕ} (ht : (t n:ℝ) ≤ R n) :
    secondary (rowsAt t) n = Correction.secondary (t n) n := by
  unfold secondary rowsAt Correction.secondary Correction.rows small
  rw [← sum_filter,filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext g
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h =>
    ⟨h.1, (Nat.cast_le.mpr h.2).trans ht, h.2⟩⟩

/-- The paper supplies precisely these size estimates. No signed statement
about the remainder, or even the sign of a row, is postulated here. -/
structure AnalyticInputs (t : ℕ → ℕ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  estimates : ∃ c ξ : ℝ, 0 < c ∧ 0 < ξ ∧ ∀ᶠ n : ℕ in atTop,
    c * R n ≤ t n ∧ 2*(t n)^2 ≤ n ∧ 4*coefD^2*(t n:ℝ) ≤ R n ∧
    |Power.normalized n - Correction.full (t n) n| ≤ exp (-ξ * R n) ∧
    |Correction.principal (t n) n -
      Power.trunc (Power.C Minimax.A002956Result.rows) (t n-1) n| ≤ exp (-ξ * R n) ∧
    ∀ g ∈ Correction.rows (t n) n,
      Correction.secondaryRow (t n) n g ≤ exp (-(cost n g)/2) ∧
      (24 < g → |log (Correction.secondaryRow (t n) n g) + cost n g| ≤ K*rowLoss n g)

theorem AnalyticInputs.fine {t : ℕ → ℕ} {K : ℝ} (h : AnalyticInputs t K) :
    FineRows (rowsAt t) K := by
  obtain ⟨c,ξ,hc,_,he⟩ := h.estimates
  refine ⟨h.nonneg,25,c,by norm_num,hc,?_⟩
  filter_upwards [he] with n hn
  obtain ⟨ht,hs,_,_,_,hu⟩ := hn
  intro g hg
  have hd := (mem_filter.mp hg).1
  unfold rowsAt
  split
  · next hl =>
      have hmem : g ∈ Correction.rows (t n) n := mem_filter.mpr ⟨hd,hl⟩
      refine ⟨Correction.secondaryRow_nonneg hs hmem,(hu g hmem).1,fun hb _ => ?_⟩
      have hp : 24 < g := by exact_mod_cast (show (24:ℝ) < g by linarith)
      exact ⟨(Correction.secondaryRow_pos_iff hs hmem).mpr hp,(hu g hmem).2 hp⟩
  · next hl =>
      exact ⟨le_rfl,(exp_pos _).le,fun _ hg' => (hl (Nat.cast_le.mp (hg'.trans ht))).elim⟩

theorem normalized_cap :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ n : ℕ, |Power.normalized n| ≤ H := by
  have hl := Minimax.A002956Result.limit
  apply uniform_cap (b := 2)
  filter_upwards [hl.eventually (lt_mem_nhds (show (-2:ℝ) < 1 by norm_num)),
    hl.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with n h1 h2
  exact abs_le.mpr ⟨le_of_lt h1,le_of_lt h2⟩

theorem AnalyticInputs.corrected {t : ℕ → ℕ} {K : ℝ} (h : AnalyticInputs t K) :
    ∃ C : ℝ, 0 < C ∧ Corrected residual (rowsAt t) C := by
  have hr := h.fine.rawRows
  obtain ⟨c,ξ,hc,hξ,he⟩ := h.estimates
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and
    (R_top.eventually (eventually_ge_atTop (2*log 2/ξ))))
  obtain ⟨H,hH,hf⟩ := normalized_cap
  obtain ⟨J,_,hj⟩ := hr.bounded
  have hH' := hH.trans (le_max_left H J)
  have hd : 0 < coefD := by unfold coefD; positivity
  have hcoeff : ∀ k : ℕ, 0 < k → ∀ n : ℕ,
      |Power.C Minimax.A002956Result.rows k n| ≤ coefD^k * √(k.factorial:ℝ) :=
    fun _ hk n => Power.Gevrey.upper Minimax.A002956Result.local_rows hk n
  let B := √(1/ξ)
  have hb : 0 < B := by unfold B; positivity
  have hb' : 1 ≤ 2*(ξ/2)*B^2 := by
    unfold B
    rw [sq_sqrt (by positivity)]
    field_simp
  have hw : ∀ m n : ℕ, 0 < m → 0 < n → N ≤ n → (m:ℝ) ≤ c * √(n:ℝ) →
      |Power.normalized n - (∑ k ∈ range m,
        Power.C Minimax.A002956Result.rows k n * (X n)⁻¹ ^ k) - secondary (rowsAt t) n| ≤
        (3 * max coefD B * √((m:ℝ) / √(n:ℝ)))^m := by
    intro m n hm hn hN' hmc
    obtain ⟨⟨ht,hs,hstep,hfull,hmain,_⟩,hlog⟩ := hN n hN'
    have ht' : m ≤ t n := Nat.cast_le.mp (hmc.trans ht)
    have htR : (t n:ℝ) ≤ R n := by
      apply le_sqrt_of_sq_le
      exact_mod_cast (show (t n)^2 ≤ n by omega)
    have hl : log 2 ≤ ξ * √(n:ℝ)/2 := by
      change log 2 ≤ ξ * R n / 2
      nlinarith [(div_le_iff₀ hξ).mp hlog]
    have he' := Correction.corrected_exp hl hfull hmain
    rw [← secondary_eq htR,Power.trunc,Nat.sub_add_cancel (hm.trans_le ht'),x_inv] at he'
    exact corrected_descent (C := fun k => Power.C Minimax.A002956Result.rows k n)
      hd (show 0 < R n by unfold R; positivity) hm ht' hstep
      (fun k hk => hcoeff k hk n) hb hb' he'
  have hz : ∀ n : ℕ, 0 < n → |Power.C Minimax.A002956Result.rows 0 n| ≤ max H J := by
    intro n _
    rw [Minimax.A002956Result.local_rows.C_zero,abs_one]
    exact hH'
  obtain ⟨C,hC,hu⟩ := uniform_from_window hH' (by positivity : 0 ≤ 3 * max coefD B)
    hd.le hc (fun n _ => (hf n).trans (le_max_left _ J))
    (fun n _ => (hj n).trans (le_max_right H _)) hz hcoeff hw
  refine ⟨C,hC,hC.le,hr,fun m n hm hn => ?_⟩
  rw [residual,x_inv]
  exact hu m n hm hn

/-- Both the sharp uniform type and the signed law follow from the
same local estimates. The depth function can vary with the integer. -/
theorem from_anchor {t : ℕ → ℕ} {K : ℝ} (h : AnalyticInputs t K) :
    (∃ C : ℝ, 0 < C ∧ Corrected residual (rowsAt t) C ∧
      ∀ m : ℕ → ℕ, DeepEnough C m →
        FamilyLaw (fun n => residual (m n) n) ∧ Effective (fun n => residual (m n) n) K) ∧
    (∀ᶠ m in atTop, BddAbove (Set.range (scaledResidual m))) ∧
    Tendsto (fun m : ℕ => √(log (m:ℝ)) / m * (maxError scaledResidual m) ^ ((m:ℝ)⁻¹))
      atTop (𝓝 (1 / (exp 1 * √(48*saddle)))) := by
  obtain ⟨C,hC,hcorr⟩ := h.corrected
  exact ⟨⟨C,hC,hcorr,fun _ hm => application hcorr h.fine hm⟩,sharp_from_rows hcorr⟩
end
end A002956.ArithmeticLaw
