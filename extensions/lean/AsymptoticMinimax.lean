import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Minimax transfer for recurrent coefficients

A finite asymptotic expansion is tested on subfilters where its coefficient
discrepancies approach their values at a prescribed point. This needs neither
periodicity nor bounded coefficients. The admissible coefficient classes can
depend on the order and need not be linear, closed, or finite dimensional.
-/

namespace AsymptoticMinimax
open Finset Filter Topology
noncomputable section

variable {X : Type*}

/-- Scales through order s are eventually nonzero and strictly separated. -/
structure Scale (L : Filter X) (p : ℕ → X → ℝ) (s : ℕ) : Prop where
  ne : ∀ i ≤ s, ∀ᶠ x in L, p i x ≠ 0
  sep : ∀ i j, i < j → j ≤ s → Tendsto (fun x => p j x / p i x) L (𝓝 0)

/-- The truncation with coefficient list c. -/
def trunc (p : ℕ → X → ℝ) (s : ℕ) (c : ℕ → X → ℝ) (x : X) : ℝ :=
  ∑ i ∈ range (s+1), c i x * p i x

/-- One little-o remainder at the final scale suffices. -/
def Fits (L : Filter X) (p : ℕ → X → ℝ) (s : ℕ) (f : X → ℝ) (c : ℕ → X → ℝ) : Prop :=
  Tendsto (fun x => (f x - trunc p s c x) / p s x) L (𝓝 0)

/-- The scaled absolute error has upper limit at most r.
This definition handles unbounded competitors without a finiteness assumption. -/
def AtMost (L : Filter X) (q f u : X → ℝ) (r : ℝ) : Prop :=
  ∀ R > r, ∀ᶠ x in L, |(f x - u x) / q x| ≤ R

/-- Every vector of discrepancies is approached jointly along a subfilter. -/
def Recurrent (L : Filter X) (s : ℕ) (c b : ℕ → X → ℝ) : Prop :=
  ∀ x, ∃ F : Filter X, F.NeBot ∧ F ≤ L ∧
    ∀ i ≤ s, Tendsto (fun y => c i y - b i y) F (𝓝 (c i x - b i x))

/-- The competitor has some admissible expansion through order s. -/
def Uses (L : Filter X) (p : ℕ → X → ℝ) (s : ℕ) (u : X → ℝ)
    (V : ℕ → (X → ℝ) → Prop) : Prop :=
  ∃ b, (∀ i ≤ s, V i (b i)) ∧ Fits L p s u b

variable {L F : Filter X} {s i : ℕ} {p c b : ℕ → X → ℝ}
  {f u : X → ℝ} {r : ℝ} {V : ℕ → (X → ℝ) → Prop}

theorem fits_trunc (L : Filter X) (p c : ℕ → X → ℝ) (s : ℕ) :
    Fits L p s (trunc p s c) c := by
  simpa [Fits] using (tendsto_const_nhds (x := (0:ℝ)) (f := L))

/-- After lower coefficients agree, division by the current scale isolates
the corresponding discrepancy along any witnessing subfilter. -/
theorem leading_limit (hp : Scale L p s) (hf : Fits L p s f c) (hu : Fits L p s u b)
    (hi : i ≤ s) (hlo : ∀ j < i, c j = b j) {z : X} (hF : F ≤ L)
    (hr : ∀ j ≤ s, Tendsto (fun y => c j y - b j y) F (𝓝 (c j z - b j z))) :
    Tendsto (fun x => (f x - u x) / p i x) F (𝓝 (c i z - b i z)) := by
  have hn := (hp.ne i hi).filter_mono hF
  have hsum : Tendsto (fun x => (trunc p s c x - trunc p s b x) / p i x)
      F (𝓝 (c i z - b i z)) := by
    let e := fun j x => (c j x - b j x) * (p j x / p i x)
    let d := fun j => if j = i then c i z - b i z else 0
    have h : Tendsto (fun x => ∑ j ∈ range (s+1), e j x) F
        (𝓝 (∑ j ∈ range (s+1), d j)) := by
      refine tendsto_finset_sum _ fun j hj => ?_
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      rcases lt_trichotomy j i with hji|rfl|hij
      · simp [e, d, hlo j hji, hji.ne]
        exact tendsto_const_nhds
      · simp only [d, if_true]
        refine (hr j hj').congr' ?_
        filter_upwards [hn] with x hx
        simp [e, hx]
      · simpa [e, d, hij.ne'] using
          (hr j hj').mul ((hp.sep i j hij hj').mono_left hF)
    have h' : (∑ j ∈ range (s+1), d j) = c i z - b i z := by
      simp [d, Nat.lt_succ_of_le hi]
    rw [h'] at h
    refine h.congr fun x => ?_
    rw [trunc, trunc, ← sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp [e, ← sub_mul, div_eq_mul_inv, mul_assoc]
  have hq : Tendsto (fun x => p s x / p i x) F (𝓝 (if i = s then 1 else 0)) := by
    rcases hi.eq_or_lt with rfl|h
    · simp only [if_true]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hn] with x hx using (div_self hx).symm
    · simpa [h.ne] using (hp.sep i s h le_rfl).mono_left hF
  have h := (((hf.sub hu).mono_left hF).mul hq).add hsum
  rw [sub_self, zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [(hp.ne s le_rfl).filter_mono hF] with x hx
  rw [← sub_div, ← mul_div_assoc, div_mul_cancel₀ _ hx, ← add_div]
  congr 1
  ring

/-- A scaled bound forces exact agreement before s, and a pointwise bound at s.
The converse allows every lower-order perturbation of an admissible truncation. -/
theorem bound_iff (hp : Scale L p s) (hf : Fits L p s f c) (hu : Fits L p s u b)
    (hr : Recurrent L s c b) :
    AtMost L (p s) f u r ↔ (∀ i < s, c i = b i) ∧ ∀ x, |c s x - b s x| ≤ r := by
  constructor
  · intro h
    have hlo (i : ℕ) (hi : i < s) : c i = b i := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        funext z
        obtain ⟨F, hF, hFL, hz⟩ := hr z
        have ht := leading_limit hp hf hu hi.le (fun j hj => ih j hj (hj.trans hi)) hFL hz
        have ht' := ((hp.sep i s hi le_rfl).mono_left hFL).abs.const_mul (r+1)
        rw [abs_zero, mul_zero] at ht'
        have hle : |c i z - b i z| ≤ 0 := by
          apply le_of_tendsto_of_tendsto ht.abs ht'
          filter_upwards [(h _ (lt_add_one r)).filter_mono hFL,
            (hp.ne s le_rfl).filter_mono hFL] with x h₁ h₂
          have ha := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (p s x / p i x))
          rwa [← abs_mul, ← mul_div_assoc, div_mul_cancel₀ _ h₂] at ha
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    refine ⟨hlo, fun z => ?_⟩
    obtain ⟨F,hF,hFL,hz⟩ := hr z
    have ht := leading_limit hp hf hu le_rfl hlo hFL hz
    exact le_of_forall_gt_imp_ge_of_dense fun R hR =>
      le_of_tendsto ht.abs ((h R hR).filter_mono hFL)
  · rintro ⟨hlo, hs⟩ R hR
    have ht := (hf.sub hu).abs.add_const r
    rw [sub_self, abs_zero, zero_add] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hR), hp.ne s le_rfl] with x hx hn
    have he : trunc p s c x - trunc p s b x = (c s x - b s x) * p s x := by
      have hel : (∑ j ∈ range s, c j x * p j x) = ∑ j ∈ range s, b j x * p j x := by
        refine sum_congr rfl fun j hj => ?_
        rw [hlo j (mem_range.mp hj)]
      rw [trunc, trunc, sum_range_succ, sum_range_succ, hel, sub_mul]
      ring
    have hid : (f x - u x) / p s x =
        ((f x - trunc p s c x) / p s x - (u x - trunc p s b x) / p s x) +
          (c s x - b s x) := by
      rw [← sub_div, show f x - trunc p s c x - (u x - trunc p s b x) =
        f x - u x - (trunc p s c x - trunc p s b x) by ring, he, sub_div (f x - u x),
        mul_div_cancel_right₀ _ hn, sub_add_cancel]
    rw [hid]
    exact (abs_add_le _ _).trans ((add_le_add le_rfl (hs x)).trans (le_of_lt hx))

/-- The minimax problem is exactly the one-coefficient approximation problem,
including attainability of the endpoint. -/
theorem approximation_iff (hp : Scale L p s) (hf : Fits L p s f c)
    (hr : ∀ b, (∀ i ≤ s, V i (b i)) → Recurrent L s c b) :
    (∃ u, Uses L p s u V ∧ AtMost L (p s) f u r) ↔
      (∀ i < s, V i (c i)) ∧ ∃ v, V s v ∧ ∀ x, |c s x - v x| ≤ r := by
  constructor
  · rintro ⟨u, ⟨b,hb,hu⟩,h⟩
    obtain ⟨hl,hs⟩ := (bound_iff hp hf hu (hr b hb)).mp h
    exact ⟨fun i hi => (hl i hi).symm ▸ hb i hi.le, b s, hb s le_rfl, hs⟩
  · rintro ⟨hl,v,hv,hv'⟩
    let b := fun i => if i < s then c i else v
    have hb : ∀ i ≤ s, V i (b i) := by
      intro i hi
      rcases hi.eq_or_lt with rfl|h
      · simpa [b] using hv
      · simpa [b,h] using hl i h
    have hu := fits_trunc L p b s
    refine ⟨_, ⟨b,hb,hu⟩, (bound_iff hp hf hu (hr b hb)).mpr ⟨?_,?_⟩⟩
    · intro i hi
      simp [b,hi]
    · simpa [b] using hv'

/-- A normalizing factor tending to one leaves all admissible bounds unchanged.
In particular take w = f when f tends to one and relative errors are desired. -/
theorem atMost_mul_iff {q w : X → ℝ} (hw : Tendsto w L (𝓝 1)) :
    AtMost L (fun x => q x * w x) f u r ↔ AtMost L q f u r := by
  have hn := hw.eventually_ne one_ne_zero
  constructor
  · intro h R hR
    obtain ⟨t,ht,ht'⟩ := exists_between hR
    have hlim := hw.abs.const_mul t
    rw [abs_one, mul_one] at hlim
    filter_upwards [h t ht, hlim.eventually (gt_mem_nhds ht'), hn] with x h₁ h₂ hx
    have ha := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (w x))
    rw [← abs_mul, ← div_div, div_mul_cancel₀ _ hx] at ha
    exact ha.trans h₂.le
  · intro h R hR
    obtain ⟨t,ht,ht'⟩ := exists_between hR
    have hlim := (tendsto_const_nhds (x := t)).div hw.abs (by simp)
    rw [abs_one, div_one] at hlim
    filter_upwards [h t ht, hlim.eventually (gt_mem_nhds ht')] with x h₁ h₂
    rw [← div_div, abs_div]
    exact (div_le_div_of_nonneg_right h₁ (abs_nonneg _)).trans h₂.le

/-- Powers of any asymptotically small, eventually nonzero parameter. -/
theorem scale_pow {t : X → ℝ} (ht : Tendsto t L (𝓝 0)) (hne : ∀ᶠ x in L, t x ≠ 0)
    (s : ℕ) : Scale L (fun i x => t x ^ i) s := by
  constructor
  · intro i _
    exact hne.mono fun x hx => pow_ne_zero _ hx
  · intro i j hij _
    have h := ht.pow (j-i)
    rw [zero_pow (Nat.sub_pos_of_lt hij).ne'] at h
    refine h.congr' ?_
    filter_upwards [hne] with x hx
    exact pow_sub₀ _ hx hij.le

section Periodic

variable {c b : ℕ → ℕ → ℝ} {f : ℕ → ℝ} {V : ℕ → (ℕ → ℝ) → Prop}

/-- Finitely many periodic functions admit a common positive period. -/
theorem common_period (hc : ∀ i ≤ s, ∃ t : ℕ, 0 < t ∧ Function.Periodic (c i) t) :
    ∃ t : ℕ, 0 < t ∧ ∀ i ≤ s, Function.Periodic (c i) t := by
  induction s with
  | zero =>
    obtain ⟨t,ht,h⟩ := hc 0 le_rfl
    exact ⟨t,ht,fun i hi => (Nat.eq_zero_of_le_zero hi).symm ▸ h⟩
  | succ k ih =>
    obtain ⟨t,ht,h⟩ := ih fun i hi => hc i (Nat.le_succ_of_le hi)
    obtain ⟨v,hv,h'⟩ := hc (k+1) le_rfl
    refine ⟨t*v,Nat.mul_pos ht hv,fun i hi => ?_⟩
    rcases hi.eq_or_lt with rfl | hl
    · simpa using h'.nat_mul t
    · simpa [mul_comm] using (h i (Nat.le_of_lt_succ hl)).nat_mul v

/-- Periodic profiles can be tested on a common arithmetic progression. -/
theorem recurrent_periodic
    (hc : ∀ i ≤ s, ∃ t : ℕ, 0 < t ∧ Function.Periodic (c i) t)
    (hb : ∀ i ≤ s, ∃ t : ℕ, 0 < t ∧ Function.Periodic (b i) t) :
    Recurrent atTop s c b := by
  obtain ⟨p,hp,hc'⟩ := common_period hc
  obtain ⟨q,hq,hb'⟩ := common_period hb
  intro d
  let g := fun j : ℕ => d + j * (p*q)
  have hg : Tendsto g atTop atTop :=
    tendsto_atTop.2 fun z => by
      filter_upwards [eventually_ge_atTop z] with j hj
      exact (hj.trans (Nat.le_mul_of_pos_right j (Nat.mul_pos hp hq))).trans
        (Nat.le_add_left _ _)
  refine ⟨map g atTop, inferInstance, hg, fun i hi => ?_⟩
  have h₁ : Function.Periodic (c i) (p*q) := by
    simpa [mul_comm] using (hc' i hi).nat_mul q
  have h₂ : Function.Periodic (b i) (p*q) := by simpa using (hb' i hi).nat_mul p
  refine tendsto_const_nhds.congr' ?_
  apply eventually_map.mpr
  exact Eventually.of_forall fun j => by
    change c i d - b i d = c i (d + j * (p*q)) - b i (d + j * (p*q))
    rw [show c i (d + j * (p*q)) = c i d from h₁.nat_mul j d,
        show b i (d + j * (p*q)) = b i d from h₂.nat_mul j d]

/-- Polynomial asymptotic scales with arbitrary positive exponent. -/
def power (a : ℝ) (i n : ℕ) := (1 / (n:ℝ)^a)^i

theorem scale_power {a : ℝ} (ha : 0 < a) (s : ℕ) : Scale atTop (power a) s := by
  apply scale_pow (t := fun n : ℕ => 1 / (n:ℝ)^a)
  · exact ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop _
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact one_div_ne_zero (Real.rpow_pos_of_pos (by exact_mod_cast hn) a).ne'

/-- The normalized relative-error version, including quarter powers at a = 1/4. -/
theorem periodic_relative_iff {a : ℝ} (ha : 0 < a)
    (hf : Fits atTop (power a) s f c) (h1 : Tendsto f atTop (𝓝 1))
    (hc : ∀ i ≤ s, ∃ t : ℕ, 0 < t ∧ Function.Periodic (c i) t)
    (hV : ∀ i ≤ s, ∀ v, V i v → ∃ t : ℕ, 0 < t ∧ Function.Periodic v t) :
    (∃ u, Uses atTop (power a) s u V ∧ AtMost atTop (fun n => power a s n * f n) f u r) ↔
      (∀ i < s, V i (c i)) ∧ ∃ v, V s v ∧ ∀ n, |c s n - v n| ≤ r := by
  simp_rw [atMost_mul_iff h1]
  exact approximation_iff (scale_power ha s) hf
    (fun b hb => recurrent_periodic hc (fun i hi => hV i hi _ (hb i hi)))

end Periodic
end
end AsymptoticMinimax
