import LogRatio
import Drift

/-! Uniform transfer on all input tails, with an arbitrary subselection
of the admissible degrees. -/
namespace Joint
open Filter Real
open scoped Topology
noncomputable section

/-- To prove a uniform estimate over an unbounded family of tails, test
every sequence along which the bounded comparison curve converges. -/
theorem uniform_compact {l : Filter ℕ} {f u : ℕ → ℕ → ℝ}
    {M : ℝ} {G : ℕ → Prop} {P : ℕ → ℕ → Prop}
    (hl : l ≤ atTop) (hg : ∀ᶠ m in l, G m)
    (hf : ∀ m N, 0 ≤ f m N ∧ f m N ≤ M)
    (h : ∀ (s N : ℕ → ℕ) (D : ℝ), Tendsto s atTop atTop →
      (∀ i, G (s i)) → (∀ i, P (s i) (N i)) →
      Tendsto (fun i => f (s i) (N i)) atTop (𝓝 D) →
      Tendsto (fun i => u (s i) (N i)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in l, ∀ N, P m N → |u m N| < ε := by
  intro ε hε
  by_contra hbad
  have hx (k : ℕ) : ∃ m N, k ≤ m ∧ G m ∧ P m N ∧ ¬ |u m N| < ε := by
    obtain ⟨m,hm,hm',hG⟩ := ((not_eventually.mp hbad).and_eventually
      (((eventually_ge_atTop k).filter_mono hl).and hg)).exists
    obtain ⟨N,hN⟩ := not_forall.mp hm
    obtain ⟨hp,hu⟩ := _root_.not_imp.mp hN
    exact ⟨m,N,hm',hG,hp,hu⟩
  choose s N hs hG hp hu using hx
  have htop : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_id
  obtain ⟨D,_,φ,hφ,hconv⟩ := isCompact_Icc.tendsto_subseq
    (x := fun i => f (s i) (N i)) (fun i => hf _ _)
  have hlim := h (s ∘ φ) (N ∘ φ) D (htop.comp hφ.tendsto_atTop)
    (fun i => hG (φ i)) (fun i => hp (φ i)) hconv
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  exact hu (φ i) (by simpa [Real.dist_eq] using hi)

end
end Joint
