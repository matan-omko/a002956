import MeshFit

namespace A002956.Power.Gevrey
open EvenStep Elementary Real Finset Filter Asymptotics

/-- Uniform elementary Taylor estimate in the entire adaptive band m ≤ gh ≤ 3m. -/
theorem adaptive_tail {a : ℕ → ℕ → ℝ} (ha : Local a) {g q m d h : ℕ}
    (hg : 0 < g) (hd : g + 2*d ≤ m) (hq : g ≤ q)
    (hl : m ≤ g*h) (hh : g*h ≤ 3*m) (hx : 2*(1/Real.sqrt q) ≤ radius g m) :
    |meshLocal g d h q - ∑ i ∈ range (d+1), a g i * (1/Real.sqrt q)^i| ≤
      2 * (exp (13*(m:ℝ)) * (|lead g| * 18^m)) * ((1/Real.sqrt q) / radius g m)^(d+1) := by
  have mp : 0 < m := by omega
  have hp : 0 < h := by by_contra! he; simp [show h=0 by omega] at hl; omega
  have hr : 0 < radius g m := by unfold radius; positivity
  let M := exp (13*(m:ℝ)) * (|lead g| * 18^m)
  obtain ⟨b,_,ht⟩ := complexGermTail hr (show 0 ≤ M by unfold M; positivity)
    (mesh_diff hg hd hh) (mesh_bound hg hd hl hh) d
  have hfit : Fit (meshLocal g d h) b d := by
    refine isBigO_iff.mpr ⟨2*M / (radius g m)^(d+1), ?_⟩
    filter_upwards [eventually_ge_atTop g, parameter_limit.eventually (eventually_lt_nhds
      (show 0<radius g m/2 by linarith))] with n hn he
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity),←mesh_eq hg hn]
    refine (ht _ (by positivity) (by linarith)).trans_eq ?_
    rw [div_pow]
    ring
  have eq : ∑ i ∈ range (d+1), a g i * (1/Real.sqrt q)^i =
      ∑ i ∈ range (d+1), b i * (1/Real.sqrt q)^i := by
    refine sum_congr rfl fun i hi => ?_
    rw [(mesh_fit ha hg d hp).unique hfit (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [eq,←mesh_eq hg hq]
  exact ht _ (by positivity) hx

theorem rounded_tail {a : ℕ → ℕ → ℝ} (ha : Local a) {g q m : ℕ}
    (hg : 0 < g) (hm : g ≤ m) (hq : g ≤ q) (hx : 2*(1/Real.sqrt q) ≤ radius g m) :
    |meshLocal g ((m-g)/2) (rounded m g) q -
      ∑ i ∈ range ((m-g)/2+1), a g i * (1/Real.sqrt q)^i| ≤
      2 * (exp (13*(m:ℝ)) * (|lead g| * 18^m)) *
        ((1/Real.sqrt q) / radius g m)^((m-g)/2+1) :=
  adaptive_tail ha hg (by omega) hq (rounded_lower m hg)
    (by have := rounded_upper m hg; omega) hx

end A002956.Power.Gevrey
