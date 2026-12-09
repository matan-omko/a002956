import Transition

/-! # Relative equivalents on the two open sides of the transitions -/
namespace A002956.Joint
noncomputable section
open Filter Real Minimax PolarEnvelope
open scoped Topology

theorem half_uniform {u : ℝ} (hu : 0 < u) (hu' : u < exp 1 * L)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ N : ℕ, Tilt.scale s * X N ≤ u →
      |E s N / H s - 1/2| < ε := by
  classical
  let bad := fun s N => Tilt.scale s * X N ≤ u ∧ ¬ |E s N / H s - 1/2| < ε
  have hx (s : ℕ) : ∃ N, Tilt.scale s * X N ≤ u ∧ ((∃ n, bad s n) → bad s N) := by
    by_cases h : ∃ n, bad s n
    · exact ⟨_,h.choose_spec.1,fun _ => h.choose_spec⟩
    · exact ⟨0,by simpa [X] using hu.le,fun hp => (h hp).elim⟩
  choose N hn using hx
  have ha := Metric.tendsto_nhds.mp (half (N:=N) hu hu'
    (Eventually.of_forall fun m => (hn m).1)) ε hε
  filter_upwards [ha] with s hs
  intro n h
  by_contra hbad
  exact ((hn s).2 ⟨n,h,hbad⟩).2 (by simpa [Real.dist_eq] using hs)

theorem budget_endpoint (N : ℕ) :
    Tendsto (fun b => E (degree b) N / H (degree b)) atTop (𝓝 (1/2)) :=
  (endpoint N).comp degree_top

/-- Until the information floor catches the analytic term, half the tail
supremum of the original error is the sharp multiplicative answer. -/
theorem relative_uniform {d : ℝ} (hd : d < 1/2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, 0 < N → loss (degree b) N ≤ d →
      |E (degree b) N / raw (degree b) N - 1/2| < ε := by
  let f := fun b N => exp (exponent (degree b) N)
  have hf : ∀ b N, 0 ≤ f b N ∧ f b N ≤ exp 1 := by
    intro b N
    exact ⟨(exp_pos _).le,exp_monotone (max_le (by norm_num)
      (sub_le_self _ (loss_nonneg _ _)))⟩
  have hresult := _root_.Joint.uniform_compact (l:=atTop) (G:=fun _ => True)
    (P:=fun b N => 0 < N ∧ loss (degree b) N ≤ d)
    (u:=fun b N => E (degree b) N / raw (degree b) N - 1/2)
    le_rfl (Eventually.of_forall fun _ => trivial) hf
  suffices ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, (0 < N ∧ loss (degree b) N ≤ d) →
      |E (degree b) N / raw (degree b) N - 1/2| < ε from
    this.mono fun b h N hn hd' => h N ⟨hn,hd'⟩
  refine hresult ?_ ε hε
  intro b N D hb _ hN hlim
  let s := fun i => degree (b i)
  have hs : Tendsto s atTop atTop := degree_top.comp hb
  have hd' : exp (1/2) < D := by
    apply lt_of_lt_of_le (Real.exp_lt_exp.mpr (show (1:ℝ)/2 < 1-d by linarith))
    exact ge_of_tendsto hlim (Eventually.of_forall fun i => exp_monotone
      ((sub_le_sub_left (hN i).2 1).trans (le_max_right _ _)))
  have hm : Tendsto (fun i => E (s i) (N i) ^ ((Tilt.z (s i))⁻¹)) atTop (𝓝 D) := by
    have he : Tendsto (fun i => E (s i) (N i) ^ ((Tilt.z (s i))⁻¹) - f (b i) (N i))
        atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
      filter_upwards [hb.eventually (second_root_uniform δ hδ)] with i hi
      rw [Real.dist_eq,sub_zero]
      exact hi _ (hN i).1
    simpa using he.add hlim
  obtain ⟨C,hC,hc⟩ := raw_estimate
  have hq := _root_.Joint.separated_ratio (w:=fun i => Tilt.z (s i))
    (B:=fun i => (C*√(s i:ℝ))^(s i)) (T:=fun i => E (s i) (N i))
    (E:=fun i => raw (s i) (N i)/4) (Tilt.z_top.comp hs) (exp_pos _) hd'
    (Eventually.of_forall fun i => by positivity)
    (Eventually.of_forall fun _ => E_nonneg _ _)
    (Eventually.of_forall fun i => by
      have h := abs_le.mp (hc _ (degree_pos (b i)) (N i))
      change -(C*√(s i:ℝ))^(s i) ≤ 2 * E (s i) (N i) - raw (s i) (N i) ∧
        2 * E (s i) (N i) - raw (s i) (N i) ≤ (C*√(s i:ℝ))^(s i) at h
      rw [abs_le]
      constructor <;> linarith) hm ((_root_.Joint.gevrey_log_root hC).comp hs)
  have hq' := hq.inv₀ (by norm_num : (1:ℝ)/2 ≠ 0)
  have hlim' := (hq'.div_const 4).sub_const (1/2)
  norm_num [inv_div] at hlim'
  refine hlim'.congr' (Eventually.of_forall fun i => ?_)
  dsimp [s]
  ring

end
end A002956.Joint
