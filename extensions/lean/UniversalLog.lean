import UniformLog
import UniformTail

/-! The logarithmic minimax curve for arbitrary matching floor and error types. -/
namespace Tilt
open Filter Real
open scoped Topology
noncomputable section

/-- A floor and an error allowance of the same positive logarithmic type
clip the entire moment curve at that type, uniformly in the input tail.
The admissible orders need only tend to infinity along the chosen filter. -/
theorem Law.uniform_transfer {x S B F : ℕ → ℝ} {E : ℕ → ℕ → ℝ} {L a : ℝ} {l : Filter ℕ}
    (h : Law x S L) (hl : l ≤ atTop) (ha : 0 < a)
    (hnn : ∀ᶠ m in l, 0 ≤ B m ∧ 0 ≤ F m)
    (hb : Tendsto (fun m => B m ^ ((z m)⁻¹)) l (𝓝 a))
    (hf : Tendsto (fun m => F m ^ ((z m)⁻¹)) l (𝓝 a))
    (he : ∀ᶠ m in l, ∀ N : ℕ, 0 < N →
      F m ≤ E m N ∧ |2 * E m N - tail (mass x S m) N| ≤ 2 * B m)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in l, ∀ N : ℕ, 0 < N →
      |E m N ^ ((z m)⁻¹) - max a (exp (1 - (x N / w m) / (exp 1 * L)))| < ε := by
  classical
  let f := fun m N => exp (1 - (x N / w m) / (exp 1 * L))
  let bad := fun m N => 0 < N ∧ ¬ |E m N ^ ((z m)⁻¹) - max a (f m N)| < ε
  by_contra hbad
  let N := fun m => if e : ∃ n, bad m n then Classical.choose e else 1
  have hfreq : ∃ᶠ m in l, bad m (N m) := by
    refine (not_eventually.mp hbad).mono fun m hm => ?_
    obtain ⟨n,hn⟩ := not_forall.mp hm
    have e : ∃ n, bad m n := ⟨n,_root_.not_imp.mp hn⟩
    simpa only [N,dif_pos e] using Classical.choose_spec e
  let g := l ⊓ principal {m | bad m (N m)}
  haveI : g.NeBot := frequently_iff_neBot.mp hfreq
  let v := fun m => f m (N m)
  have hv : ∀ m, v m ∈ Set.Icc (0:ℝ) (exp 1) := by
    intro m
    have h₁ : 0 ≤ x (N m) / w m := div_nonneg (h.hx _) (by unfold w; positivity)
    exact ⟨(exp_pos _).le,Real.exp_le_exp.mpr (sub_le_self _
      (div_nonneg h₁ (mul_pos (exp_pos _) h.hL).le))⟩
  obtain ⟨D,_,hd⟩ := isCompact_Icc.exists_mapClusterPt (u := v) (f := g)
    (tendsto_principal.mpr (Eventually.of_forall hv))
  let q := comap v (𝓝 D) ⊓ g
  haveI : q.NeBot := neBot_inf_comap_iff_map'.mpr hd
  have hq : q ≤ l := inf_le_right.trans inf_le_left
  have htop := hq.trans hl
  have hn : ∀ᶠ m in q, bad m (N m) := le_principal_iff.mp (inf_le_right.trans inf_le_right)
  have hD : Tendsto v q (𝓝 D) := tendsto_iff_comap.mpr inf_le_left
  let T := fun m => tail (mass x S m) (N m)
  have ht : Tendsto (fun m => T m ^ ((z m)⁻¹) - v m) q (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [(h.uniform_late δ hδ).filter_mono htop,hn] with m hm hm'
    simpa only [Real.dist_eq,sub_zero] using hm _ hm'.1
  have hmom := ht.add hD
  simp only [sub_add_cancel,zero_add] at hmom
  have he' := ((he.filter_mono hq).and hn).mono fun m hm => hm.1 _ hm.2.1
  have hnn' := hnn.filter_mono hq
  have heq := (Joint.max_transfer (E := fun m => E m (N m))
    (T := T) (B := B) (L := F) (z_top.mono_left htop) ha
    (hnn'.mono fun _ h' => h'.1)
    ((h.bounded.filter_mono htop).mono fun m hm => h.tail_nn hm (N m))
    (hnn'.mono fun _ h' => h'.2) (he'.mono fun _ h' => h'.2)
    (he'.mono fun _ h' => h'.1) hmom (hb.mono_left hq) (hf.mono_left hq)).1
  have hdif := heq.sub ((tendsto_const_nhds (x := a)).max hD)
  rw [sub_self] at hdif
  obtain ⟨m,hm,hbad'⟩ := ((Metric.tendsto_nhds.mp hdif ε hε).and hn).exists
  exact hbad'.2 (by simpa only [Real.dist_eq,sub_zero] using hm)

end
end Tilt
