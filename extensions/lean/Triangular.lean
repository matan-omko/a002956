import ArithmeticInfo
import Budget
import FiberTransfer

/-! # Nonlinear prediction in triangular divisor expansions

Earlier rows may enter through arbitrary functions. Only the new row
is required to have a fixed nonzero slope on fibers of its predecessors.
-/

namespace Minimax
open Filter FiberMinimax AsymptoticMinimax
noncomputable section

variable {D : Dictionary} {c : ℕ → ℕ → ℝ} {a : ℕ → ℝ} {S : Set ℕ} {m N : ℕ}

/-- On a fiber of the first i rows, only row i+1 contributes to the difference. -/
structure Triangular (D : Dictionary) (c : ℕ → ℕ → ℝ) (a : ℕ → ℝ) : Prop where
  nz : ∀ i, a i ≠ 0
  step : ∀ i x y, (∀ g, 0 < g → g ≤ i → D.w g x = D.w g y) →
    c i x - c i y = a i * (D.w (i+1) x - D.w (i+1) y)

theorem first_gt_one (hm : IsLeast (Missing S) m) : 1 < m := by
  obtain ⟨p,e,hp,he,rfl,_⟩ := hm.1
  exact Nat.one_lt_pow he.ne' hp.one_lt

theorem Design.covers_iff (hm : IsLeast (Missing S) m) : Design.Covers N S ↔ N < m := by
  constructor
  · intro h
    obtain ⟨p,e,hp,he,rfl,hno⟩ := hm.1
    exact lt_of_not_ge (fun hle => hno (h p e hp he hle))
  · intro h p e hp he hle
    exact seen_before hm hp he (hle.trans_lt h)

abbrev Dictionary.profile (D : Dictionary) (N : ℕ) := D.observe (Set.Icc 1 N)

/-- Equality of two information partitions at just one cutoff. No requirement
on how the coefficients within the block are ordered or encoded. -/
def SameInfo (D : Dictionary) (c : ℕ → ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ x y, (∀ i < N, c i x = c i y) ↔ D.profile N x = D.profile N y

theorem Triangular.sameInfo (h : Triangular D c a) (N : ℕ) : SameInfo D c N := by
  induction N with
  | zero => intro x y; simp [Dictionary.profile,D.observe_eq_iff]
  | succ N ih =>
    intro x y
    have he := ih x y
    rw [Dictionary.profile,D.observe_eq_iff] at he
    rw [Dictionary.profile,D.observe_eq_iff]
    constructor
    · intro H
      have prev := he.mp (fun i hi => H i (by omega))
      intro d hd
      rcases hd.2.eq_or_lt with hd'|hl
      · subst d
        have e := h.step N x y (fun g h1 h2 => prev g ⟨h1,h2⟩)
        rw [H N (by omega),sub_self] at e
        exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (h.nz N))
      exact prev d ⟨hd.1,by omega⟩
    · intro H i hi
      apply sub_eq_zero.mp
      rw [h.step i x y (fun g h1 h2 => H g ⟨h1,by omega⟩),
        H (i+1) ⟨by omega,by omega⟩,sub_self,mul_zero]

namespace SameInfo

theorem recovers (h : SameInfo D c N) (hS : S.Finite) :
    (∀ i < N, Factors (D.observe S) (c i)) ↔ Design.Covers N S := by
  obtain ⟨k,hk⟩ := exists_first_missing hS
  rw [Design.covers_iff hk]
  constructor
  · intro H
    by_contra! he
    obtain ⟨x,y,_,_,eq,hgap⟩ := D.info_witness hk
    have heq := (h x y).mp fun i hi => H i hi _ _ eq
    have hk' := first_gt_one hk
    rw [D.observe_eq_iff.mp heq k ⟨by omega,he⟩,sub_self] at hgap
    exact (D.infoGap_pos hk).ne hgap
  · exact fun hn i hi x y he => (h x y).mpr (D.observe_eq_iff.mpr
      fun _ hd => D.info_before hk hd.1 (hd.2.trans_lt hn) he) i hi

theorem periodic (h : SameInfo D c N) (i : ℕ) (hi : i < N) :
    ∃ t : ℕ, 0 < t ∧ Function.Periodic (c i) t := by
  obtain ⟨t,ht,hp⟩ := D.observe_periodic (Set.finite_Icc 1 N) (by simp)
  exact ⟨t,ht,fun x => (h _ _).mpr (hp x) i hi⟩

end SameInfo

namespace Triangular
variable (hc : Triangular D c a)
include hc

theorem periodic (i : ℕ) : ∃ t : ℕ, 0 < t ∧ Function.Periodic (c i) t :=
  (hc.sameInfo (i+1)).periodic i (by omega)

theorem lower (hm : IsLeast (Missing S) m) (i : ℕ) (hi : i < m-1) :
    Factors (D.observe S) (c i) := by
  intro x y he
  apply sub_eq_zero.mp
  rw [hc.step i _ _ (fun _ hg hg' => D.info_before hm hg (by omega) he),
    D.info_before hm (Nat.succ_pos i) (by omega) he, sub_self, mul_zero]

theorem first (hm : IsLeast (Missing S) m) {x y : ℕ} (he : D.observe S x = D.observe S y) :
    c (m-1) x - c (m-1) y = a (m-1) * (D.w m x - D.w m y) := by
  have hm' := first_gt_one hm
  rw [hc.step (m-1) _ _ (fun _ hg hg' => D.info_before hm hg (by omega) he),
    Nat.sub_add_cancel (by omega : 1 ≤ m)]

theorem recovers_iff (hS : S.Finite) :
    (∀ i < N, Factors (D.observe S) (c i)) ↔ Design.Covers N S :=
  (hc.sameInfo N).recovers hS

theorem cheapest (N : ℕ) :
    IsLeast {b | ∃ T : Finset ℕ, 0 ∉ T ∧
      (∀ i < N, Factors (D.observe T) (c i)) ∧ T.card = b} (Design.cost N) := by
  refine ⟨⟨_, Design.design_pos N, (hc.recovers_iff (Finset.finite_toSet _)).2
    (Design.design_covers N), Design.card_design N⟩, ?_⟩
  rintro b ⟨T,_,h,rfl⟩
  exact Design.cost_le ((hc.recovers_iff T.finite_toSet).1 h)

variable {p : ℕ → ℕ → ℝ} {f : ℕ → ℝ}

def feasible (D : Dictionary) (S : Set ℕ) (p : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (s : ℕ) : Set ℝ :=
  {r | ∃ u, Uses atTop p s u (fun _ => Factors (D.observe S)) ∧ AtMost atTop (p s) f u r}

/-- The first missing prime power determines the order and the attained sharp constant. -/
theorem minimax (hS : S.Finite) (h0 : 0 ∉ S) (hm : IsLeast (Missing S) m)
    (hp : Scale atTop p (m-1)) (hf : Fits atTop p (m-1) f c) :
    IsLeast (feasible D S p f (m-1)) (|a (m-1)| * D.infoGap m / 2) := by
  refine periodic_minimax_of_gap (w := D.w m) hp hf (fun i _ => hc.periodic i)
    (D.observe_periodic hS h0) (hc.lower hm) (fun _ _ e => hc.first hm e)
    (fun _ _ e => D.info_bound hm e) ?_
  obtain ⟨x,y,_,_,e,hxy⟩ := D.info_witness hm
  exact ⟨x,y,e, by rw [hxy, abs_of_pos (D.infoGap_pos hm)]⟩

omit hc in
theorem at_cut {b : ℕ} (hm : 0 < m) (hlt : b < Design.cost m)
    (T : Finset ℕ) (ht : T.card ≤ b) (h : Design.Covers (m-1) T) :
    IsLeast (Missing T) m := by
  obtain ⟨k,hk⟩ := exists_first_missing T.finite_toSet
  have hkm := (Design.covers_iff hk).1 h
  have hmk : ¬m < k := fun e => not_le.mpr hlt
    ((Design.cost_le ((Design.covers_iff hk).2 e)).trans ht)
  rwa [show m = k by omega]

/-- Complete classification at the first unaffordable coefficient. -/
theorem budget_iff {b : ℕ} (hm : 0 < m) (hlt : b < Design.cost m)
    (hp : Scale atTop p (m-1)) (hf : Fits atTop p (m-1) f c)
    {T : Finset ℕ} (h0 : 0 ∉ T) (ht : T.card ≤ b) (r : ℝ) :
    r ∈ feasible D T p f (m-1) ↔
      Design.Covers (m-1) T ∧ |a (m-1)| * D.infoGap m / 2 ≤ r := by
  have hbest (h : Design.Covers (m-1) T) := hc.minimax T.finite_toSet h0
    (at_cut hm hlt T ht h) hp hf
  constructor
  · intro hr
    have h := (periodic_observation_iff hp hf (fun i _ => hc.periodic i)
      (D.observe_periodic T.finite_toSet h0)).1 hr
    have hv := (hc.recovers_iff T.finite_toSet).1 h.1
    exact ⟨hv,(hbest hv).2 hr⟩
  · rintro ⟨hv,hb⟩
    obtain ⟨u,hu,he⟩ := (hbest hv).1
    exact ⟨u,hu,fun R hR => he R (hb.trans_lt hR)⟩

/-- Minimize jointly over the observation set and all coefficient decoders. -/
theorem budget_minimax {b : ℕ} (hm : 0 < m) (hle : Design.cost (m-1) ≤ b)
    (hlt : b < Design.cost m) (hp : Scale atTop p (m-1)) (hf : Fits atTop p (m-1) f c) :
    IsLeast {r | ∃ S : Finset ℕ, 0 ∉ S ∧ S.card ≤ b ∧ r ∈ feasible D S p f (m-1)}
      (|a (m-1)| * D.infoGap m / 2) := by
  have hs := (Design.card_design (m-1)).le.trans hle
  exact ⟨⟨_,Design.design_pos _,hs,(hc.budget_iff hm hlt hp hf (Design.design_pos _) hs _).2
    ⟨Design.design_covers _,le_rfl⟩⟩,fun _ ⟨_,h0,ht,hr⟩ =>
      ((hc.budget_iff hm hlt hp hf h0 ht _).1 hr).2⟩

end Triangular
end
end Minimax
