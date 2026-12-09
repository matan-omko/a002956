import FiberTransfer

/-! A bound on an entire tail forces equality at each lower order.
The only remaining optimization is prediction of the signed residual
on that very tail. The observation map and the scales are arbitrary. -/

namespace FiberMinimax
open AsymptoticMinimax Filter Finset
open scoped Topology
noncomputable section

variable {X Y : Type*} {obs : X → Y} {L : Filter X} {s : ℕ}
  {p c b : ℕ → X → ℝ} {f : X → ℝ} {A : Set X} {r : ℝ}

/-- Signed residual after removing exactly the terms of index less than s. -/
def topResidual (p c : ℕ → X → ℝ) (s : ℕ) (f : X → ℝ) (x : X) : ℝ :=
  (f x - ∑ i ∈ range s, c i x * p i x) / p s x

/-- Uniform performance on A by an exact polynomial in the prescribed scales.
Only the observation is available to each coefficient decoder. -/
def PolynomialBound (obs : X → Y) (p : ℕ → X → ℝ) (s : ℕ)
    (f : X → ℝ) (A : Set X) (r : ℝ) : Prop :=
  ∃ d : ℕ → Y → ℝ, ∀ x ∈ A,
    |(f x - trunc p s (fun i z => d i (obs z)) x) / p s x| ≤ r

theorem split_top (hl : ∀ i < s, c i = b i) {x : X} (hn : p s x ≠ 0) :
    (f x - trunc p s b x) / p s x = topResidual p c s f x - b s x := by
  have hsum : (∑ i ∈ range s, b i x * p i x) = ∑ i ∈ range s, c i x * p i x := by
    refine sum_congr rfl fun i hi => ?_
    rw [hl i (mem_range.mp hi)]
  rw [trunc, sum_range_succ, hsum, ← sub_sub, sub_div, mul_div_cancel_right₀ _ hn]
  rfl

theorem topResidual_limit (hp : Scale L p s) (hf : Fits L p s f c) :
    Tendsto (fun x => topResidual p c s f x - c s x) L (𝓝 0) := by
  apply Tendsto.congr' _ hf
  filter_upwards [hp.ne s le_rfl] with x hx
  exact split_top (fun _ _ => rfl) hx

theorem Factors.decoder {v : X → ℝ} (h : Factors obs v) :
    ∃ d : Y → ℝ, ∀ x, v x = d (obs x) := by
  obtain ⟨d,hd⟩ := (feasible_iff obs v 0).mpr (fun x y e => by simp [h x y e])
  exact ⟨d,fun x => sub_eq_zero.mp (abs_nonpos_iff.mp (hd x))⟩

/-- The exact polynomial restriction matters. An arbitrary little-o addition
could change the prediction at any finite collection of inputs. -/
theorem polynomialBound_iff (hp : Scale L p s) (hf : Fits L p s f c)
    (hr : ∀ b, (∀ i ≤ s, Factors obs (b i)) → Recurrent L s c b)
    (hA : A ∈ L) (hn : ∀ x ∈ A, p s x ≠ 0) :
    PolynomialBound obs p s f A r ↔
      (∀ i < s, Factors obs (c i)) ∧
      ∃ d : Y → ℝ, ∀ x ∈ A, |topResidual p c s f x - d (obs x)| ≤ r := by
  constructor
  · rintro ⟨d,hd⟩
    let b := fun i x => d i (obs x)
    have hb : ∀ i ≤ s, Factors obs (b i) := fun i _ _ _ e => congrArg (d i) e
    have ha : AtMost L (p s) f (trunc p s b) r := by
      intro R hR
      filter_upwards [hA] with x hx using (hd x hx).trans hR.le
    have hl := ((bound_iff hp hf (fits_trunc L p b s) (hr b hb)).mp ha).1
    refine ⟨fun i hi => (hl i hi).symm ▸ hb i hi.le,d s,fun x hx => ?_⟩
    have e : |(f x - trunc p s b x) / p s x| ≤ r := hd x hx
    rw [split_top hl (hn x hx)] at e
    exact e
  · rintro ⟨hl,d,hd⟩
    have hd' : ∀ i, ∃ g : Y → ℝ, i < s → ∀ x, c i x = g (obs x) := by
      intro i
      by_cases hi : i < s
      · obtain ⟨g,hg⟩ := (hl i hi).decoder
        exact ⟨g,fun _ => hg⟩
      · exact ⟨d,fun h => (hi h).elim⟩
    choose g hg using hd'
    let b := fun i => if i < s then g i else d
    have he : ∀ i < s, c i = fun x => b i (obs x) := by
      intro i hi
      simpa only [b,if_pos hi] using funext (hg i hi)
    refine ⟨b,fun x hx => ?_⟩
    rw [split_top (b := fun i z => b i (obs z)) he (hn x hx)]
    simpa only [b, if_neg (lt_irrefl s)] using hd x hx

end
end FiberMinimax

namespace FiberMinimax
open Filter
open scoped Topology

/-- In the periodic setting every signed residual has a finite global bound,
including the initial segment before the asymptotic expansion is accurate. -/
theorem bounded_by_periodic {z c : ℕ → ℝ} {p : ℕ} (hp : 0 < p)
    (hc : Function.Periodic c p)
    (hz : Tendsto (fun n => z n - c n) atTop (𝓝 0)) :
    ∃ B : ℝ, ∀ n, |z n| ≤ B := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.abs.eventually (gt_mem_nhds
    (by simp : |(0:ℝ)| < 1)))
  obtain ⟨a,ha⟩ := ((Set.finite_Iio N).image (fun n => |z n|)).bddAbove
  obtain ⟨b,hb⟩ := ((Set.finite_Iio p).image (fun n => |c n|)).bddAbove
  refine ⟨max a (1+b),fun n => ?_⟩
  rcases lt_or_ge n N with h|h
  · exact (ha ⟨n,h,rfl⟩).trans (le_max_left _ _)
  · have hn : |c n| ≤ b := by
      have he := hc.nat_mul (n / p) (n % p)
      rw [Nat.cast_id,Nat.mod_add_div'] at he
      exact hb ⟨n % p,Nat.mod_lt _ hp,congrArg _ he.symm⟩
    refine le_trans ?_ (le_max_right _ _)
    have hh := add_le_add (hN n h).le hn
    simpa using (abs_add_le (z n - c n) (c n)).trans hh

end FiberMinimax
