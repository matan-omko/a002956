import Mathlib

/-! # Uniformity on a moving grid

If every point in the compactified ray admits an approximating path,
convergence along each such path implies uniform convergence on the grid.
The paths need not be monotone. -/
namespace Tilt
noncomputable section
open Filter Real
open scoped Topology

private theorem paste {f p b : ℕ → ℕ} {q : ℕ → ℕ → ℝ} {l : Filter ℝ}
    (hf : StrictMono f) (hp : Tendsto (fun j => q (f j) (p j)) atTop l)
    (hb : Tendsto (fun m => q m (b m)) atTop l) :
    Tendsto (fun m => q m (Function.extend f p b m)) atTop l := by
  intro s hs
  change ∀ᶠ m in atTop, q m (Function.extend f p b m) ∈ s
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hp.eventually hs)
  filter_upwards [eventually_ge_atTop (f J), hb.eventually hs] with m hm hbm
  by_cases he : ∃ j, f j = m
  · obtain ⟨j,rfl⟩ := he
    rw [hf.injective.extend_apply]
    exact hJ j (hf.le_iff_le.mp hm)
  · rw [Function.extend_apply' _ _ _ he]
    exact hbm

private theorem exclude_bad {f p : ℕ → ℕ} {q F : ℕ → ℕ → ℝ} {g : ℝ → ℝ}
    {l : Filter ℝ} {v ε : ℝ} (hε : 0 < ε) (hf : StrictMono f)
    (bad : ∀ j, ε ≤ |F (f j) (p j) - g (q (f j) (p j))|)
    (hp : Tendsto (fun j => q (f j) (p j)) atTop l)
    (hb : ∃ b : ℕ → ℕ, Tendsto (fun m => q m (b m)) atTop l)
    (hg : Tendsto g l (𝓝 v))
    (hF : ∀ N : ℕ → ℕ, Tendsto (fun m => q m (N m)) atTop l →
      Tendsto (fun m => F m (N m)) atTop (𝓝 v)) : False := by
  obtain ⟨b,hb⟩ := hb
  have ht := paste hf hp hb
  have hu := ((hF _ ht).sub (hg.comp ht)).abs
  rw [sub_self,abs_zero] at hu
  obtain ⟨j,hj⟩ := ((hu.comp hf.tendsto_atTop).eventually_lt_const hε).exists
  change |F (f j) (Function.extend f p b (f j)) - g (q (f j) (Function.extend f p b (f j)))| < ε at hj
  rw [hf.injective.extend_apply] at hj
  exact (not_lt.mpr (bad j)) hj

theorem uniform_of_paths {q F : ℕ → ℕ → ℝ} {g : ℝ → ℝ} {v : ℝ}
    (hn : ∀ m n, 0 ≤ q m n)
    (hb : ∀ t : ℝ, 0 ≤ t → ∃ b : ℕ → ℕ, Tendsto (fun m => q m (b m)) atTop (𝓝 t))
    (hu : ∃ b : ℕ → ℕ, Tendsto (fun m => q m (b m)) atTop atTop)
    (hc : Continuous g) (hg : Tendsto g atTop (𝓝 v))
    (hf : ∀ t : ℝ, 0 ≤ t → ∀ N : ℕ → ℕ, Tendsto (fun m => q m (N m)) atTop (𝓝 t) →
      Tendsto (fun m => F m (N m)) atTop (𝓝 (g t)))
    (hi : ∀ N : ℕ → ℕ, Tendsto (fun m => q m (N m)) atTop atTop →
      Tendsto (fun m => F m (N m)) atTop (𝓝 v))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, |F m n - g (q m n)| < ε := by
  by_contra hbad
  have hb' : ∃ᶠ m in atTop, ∃ n, ε ≤ |F m n - g (q m n)| := by
    simpa [frequently_atTop, eventually_atTop] using hbad
  obtain ⟨f,hf',h⟩ := extraction_of_frequently_atTop hb'
  choose p hp using h
  by_cases he : Tendsto (fun j => q (f j) (p j)) atTop atTop
  · exact exclude_bad hε hf' hp he hu hg hi
  rw [tendsto_atTop] at he
  push_neg at he
  obtain ⟨B,hB⟩ := he
  have hbnd : ∃ᶠ j in atTop, q (f j) (p j) < B := by
    simpa [frequently_atTop, eventually_atTop] using hB
  obtain ⟨a,ha,haB⟩ := extraction_of_frequently_atTop hbnd
  let r := fun j => q (f (a j)) (p (a j))
  have hr : ∀ j, r j ∈ Set.Icc 0 B := fun j => ⟨hn _ _, (haB j).le⟩
  obtain ⟨t,ht,d,hd,hdt⟩ := isCompact_Icc.tendsto_subseq hr
  exact exclude_bad (f := f ∘ a ∘ d) (p := p ∘ a ∘ d) (q := q) (F := F)
    hε (hf'.comp (ha.comp hd)) (fun j => hp _) hdt (hb t ht.1)
    (hc.tendsto _) (hf t ht.1)

end
end Tilt
