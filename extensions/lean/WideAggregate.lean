import WideTail

namespace A002956.Power.Gevrey
open Finset Real Elementary

/-- All positive spacings with row mass increments bounded by 3 B m.
The constant B and the mesh may both be chosen separately at each depth. -/
theorem bounded_elementary {a : ℕ → ℕ → ℝ} (ha : Local a) {m n B : ℕ}
    (hm : 0 < m) (hB : 0 < B) (hn : 32 * ((B*m:ℕ):ℝ) ≤ Real.sqrt n)
    {h : ℕ → ℕ} (hh : ∀ g, 0 < g → g ≤ m → 0 < h g ∧ g*h g ≤ 3*(B*m)) :
    |EvenStep.series h m (Deep.elementary m) n / Leading.main n -
      trunc (C a) (m-1) n| ≤
      (6144 * ((exp 13 * 18)^B * (B:ℝ)) * (Real.sqrt m * x n))^m := by
  have hL : m ≤ B*m := Nat.le_mul_of_pos_left m hB
  have hn' : 32 * (m:ℝ) ≤ Real.sqrt n := le_trans (by gcongr) hn
  have hp : 0 < n := by
    by_contra! h
    have hmp : (0:ℝ) < m := by positivity
    rw [show n=0 by omega,Nat.cast_zero,Real.sqrt_zero] at hn'
    linarith
  let P (g q : ℕ) := if n = g*q then meshLocal g ((m-g)/2) (h g) q
    else ∑ i ∈ range ((m-g)/2+1), a g i * (1/Real.sqrt q)^i
  have he : EvenStep.series h m (Deep.elementary m) n / Leading.main n =
      ∑ g ∈ Icc 1 m, factor g * w g n * x n^(g-1) * P g (n/g) := by
    rw [mesh_series_eq h m hp]
    refine sum_congr rfl fun g hg => ?_
    by_cases hd : g ∣ n
    · simp only [P,Nat.mul_div_cancel' hd,if_true]
    · simp [w_of_not_dvd hd]
  rw [he]
  refine aggregate (a:=a) hm hn' (by positivity : 0 ≤ (exp 13 * 18)^B * (B:ℝ)) (P:=P) ?_
  intro g q hg hgm hq _
  unfold P
  split
  · next he =>
      rw [he] at hn
      have hx := (band hg (hgm.trans hL) hn).2.1
      exact wide_band ha hg hgm hq (hh g hg hgm).1 hB (hh g hg hgm).2 hx
  · rw [sub_self,abs_zero]
    unfold radius
    positivity

/-- Uniform elementary estimate at any fixed positive step. -/
theorem fixed_elementary {a : ℕ → ℕ → ℝ} (ha : Local a) {m n h : ℕ}
    (hm : 0 < m) (hh : 0 < h) (hn : 32 * ((h*m:ℕ):ℝ) ≤ Real.sqrt n) :
    |EvenStep.series (fun _ => h) m (Deep.elementary m) n / Leading.main n -
      trunc (C a) (m-1) n| ≤
      (6144 * ((exp 13 * 18)^h * (h:ℝ)) * (Real.sqrt m * x n))^m := by
  refine bounded_elementary ha hm hh hn fun g _ hgm => ⟨hh, ?_⟩
  try dsimp
  nlinarith

end A002956.Power.Gevrey
