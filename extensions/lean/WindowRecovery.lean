import FiberTransfer
import Sample

namespace FiberMinimax
open AsymptoticMinimax Filter Topology
noncomputable section

/-- Remove the first s terms and rescale, without using the target coefficient. -/
def residual (p : ℕ → ℕ → ℝ) (s : ℕ) (f : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (f n - ∑ i ∈ Finset.range s, c i n * p i n) / p s n

variable {Y : Type*} {obs : ℕ → Y} {p c : ℕ → ℕ → ℝ} {f : ℕ → ℝ} {s P : ℕ}

theorem residual_limit (hp : Scale atTop p s) (hf : Fits atTop p s f c) :
    Tendsto (fun n => residual p s f c n - c s n) atTop (𝓝 0) := by
  refine Tendsto.congr' ?_ hf
  filter_upwards [hp.ne s le_rfl] with n hn
  rw [residual,trunc,Finset.sum_range_succ,← sub_sub,sub_div,mul_div_cancel_right₀ _ hn]

/-- Optimizing the scaled residual on a sliding window converges to the
asymptotic optimum among all admissible expansions. -/
theorem window_recovery (hp : Scale atTop p s) (hf : Fits atTop p s f c)
    (hc : ∀ i ≤ s, ∃ t : ℕ, 0 < t ∧ Function.Periodic (c i) t)
    (hP : 0 < P) (ho : Function.Periodic obs P) (htop : Function.Periodic (c s) P)
    (hlow : ∀ i < s, Factors obs (c i)) :
    IsLeast {r | ∃ u, Uses atTop p s u (fun _ => Factors obs) ∧ AtMost atTop (p s) f u r}
      (radius obs (c s)) ∧
    Tendsto (fun N : ℕ => radius (fun i : Fin P => obs (N + i.val))
      (fun i => residual p s f c (N + i.val))) atTop (𝓝 (radius obs (c s))) :=
  ⟨periodic_observation_minimax hp hf hc ⟨P,hP,ho⟩ hlow,
    window_tendsto hP ho htop (residual_limit hp hf)⟩

/-- Two translates of one extremal pair already suffice to recover the sharp
constant. The observation takes identical values at the two sample points. -/
theorem pair_recovery {a D : ℝ} {w : ℕ → ℝ}
    (hp : Scale atTop p s) (hf : Fits atTop p s f c)
    (hc : ∀ i ≤ s, ∃ t : ℕ, 0 < t ∧ Function.Periodic (c i) t)
    (hP : 0 < P) (ho : Function.Periodic obs P) (hper : Function.Periodic (c s) P)
    (hlow : ∀ i < s, Factors obs (c i))
    (htop : ∀ x y, obs x = obs y → c s x - c s y = a * (w x - w y))
    (hbound : ∀ x y, obs x = obs y → |w x - w y| ≤ D)
    {i j : ℕ} (e : obs i = obs j) (he : |w i - w j| = D) :
    IsLeast {r | ∃ u, Uses atTop p s u (fun _ => Factors obs) ∧ AtMost atTop (p s) f u r}
      (|a| * D / 2) ∧
    (∀ k : ℕ, obs (i + k*P) = obs (j + k*P)) ∧
    Tendsto (fun k : ℕ =>
      |residual p s f c (i + k*P) - residual p s f c (j + k*P)| / 2)
      atTop (𝓝 (|a| * D / 2)) := by
  refine ⟨periodic_minimax_of_gap hp hf hc ⟨P,hP,ho⟩ hlow htop hbound ⟨i,j,e,he⟩,?_,?_⟩
  · exact fun k => (ho.nat_mul k i).trans (e.trans (ho.nat_mul k j).symm)
  have h (x : ℕ) : Tendsto (fun k : ℕ => residual p s f c (x + k*P)) atTop (𝓝 (c s x)) := by
    have h' : Tendsto (fun k : ℕ => x + k*P) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop b] with k hk
      exact (hk.trans (Nat.le_mul_of_pos_right k hP)).trans (Nat.le_add_left _ _)
    have hh := ((residual_limit hp hf).comp h').add_const (c s x)
    rw [zero_add] at hh
    refine hh.congr fun k => ?_
    simp only [Function.comp_apply, show c s (x+k*P) = c s x from hper.nat_mul k x,
      sub_add_cancel]
  have ht := ((h i).sub (h j)).abs.div_const (2:ℝ)
  rw [htop i j e,abs_mul,he] at ht
  exact ht

end
end FiberMinimax
