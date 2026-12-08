import Mathlib

/-!
# Signed logarithmic asymptotics from an exponentially accurate envelope

The residual may have either sign in the exponential range. Its sign
is forced once the cost becomes sublinear in the large parameter.
-/
open Filter Real
open scoped Topology
noncomputable section
namespace A002956.ArithmeticLaw

variable {α : Type*}

/-- Two-sided control with a freely chosen relative loss in the
exponent and an additive error exponentially small on the scale R. -/
def Envelope (l : Filter α) (R d r : α → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in l,
    exp (-(1+ε)*d i) - exp (-η*R i) ≤ r i ∧
    r i ≤ exp (-(1-ε)*d i) + exp (-η*R i)

lemma exp_pair_le {a b t : ℝ} (ha : a + log 2 ≤ t) (hb : b + log 2 ≤ t) :
    exp a + exp b ≤ exp t := by
  have h1 := exp_le_exp.mpr ha
  have h2 := exp_le_exp.mpr hb
  rw [exp_add, exp_log (by norm_num : (0:ℝ) < 2)] at h1 h2
  linarith

variable {l : Filter α} {R d r : α → ℝ}

theorem Envelope.comp {β : Type*} {l' : Filter β} {f : β → α}
    (h : Envelope l R d r) (hf : Tendsto f l' l) :
    Envelope l' (R ∘ f) (d ∘ f) (r ∘ f) := by
  intro ε he he'
  obtain ⟨η,hη,hh⟩ := h ε he he'
  exact ⟨η,hη,hf.eventually hh⟩

/-- The logarithmic law already holds with an arbitrarily small fixed
relative loss throughout a sufficiently narrow sublinear window. -/
theorem Envelope.window (h : Envelope l R d r) (hd : Tendsto d l atTop)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l, d i ≤ δ * R i →
      exp (-(1+ε)*d i) ≤ r i ∧ r i ≤ exp (-(1-ε)*d i) := by
  obtain ⟨η,hη,hh⟩ := h (ε/2) (by positivity) (by linarith)
  refine ⟨η/4,by positivity,?_⟩
  filter_upwards [hh,hd.eventually (eventually_ge_atTop (log 2 / (ε/2))),
    hd.eventually (eventually_ge_atTop 0)] with i hi ht hp
  intro hsmall
  have hm := (div_le_iff₀ (by positivity : 0 < ε/2)).mp ht
  have he1 := mul_le_mul_of_nonneg_right he' hp
  have he2 := mul_nonneg he.le hp
  constructor
  · apply le_trans _ hi.1
    rw [le_sub_iff_add_le]
    apply exp_pair_le <;> linarith
  · apply hi.2.trans
    apply exp_pair_le <;> linarith

theorem Envelope.log_law (h : Envelope l R d r) (hR : Tendsto R l atTop)
    (hd : Tendsto d l atTop) (hsmall : Tendsto (fun i => d i / R i) l (𝓝 0)) :
    (∀ᶠ i in l, 0 < r i) ∧ Tendsto (fun i => log (r i) / d i) l (𝓝 (-1)) := by
  have hs (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
      ∀ᶠ i in l, exp (-(1+ε)*d i) ≤ r i ∧ r i ≤ exp (-(1-ε)*d i) := by
    obtain ⟨δ,hδ,hw⟩ := h.window hd he he'
    filter_upwards [hw,hR.eventually (eventually_gt_atTop 0),
      hsmall.eventually (gt_mem_nhds hδ)] with i hi hp hs
    exact hi ((div_lt_iff₀ hp).mp hs).le
  have hr : ∀ᶠ i in l, 0 < r i := by
    filter_upwards [hs 1 one_pos le_rfl] with i hi
    exact (exp_pos _).trans_le hi.1
  refine ⟨hr,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  let t := min (ε/2) 1
  have ht : 0 < t := lt_min (by positivity) one_pos
  have ht' : t < ε := (min_le_left _ _).trans_lt (by linarith)
  filter_upwards [hr,hs t ht (min_le_right _ _),hd.eventually (eventually_gt_atTop 0)]
    with i hi hw hp
  have hlo := log_le_log (exp_pos _) hw.1
  have hhi := log_le_log hi hw.2
  rw [log_exp] at hlo hhi
  have ha := (le_div_iff₀ hp).mpr hlo
  have hb := (div_le_iff₀ hp).mpr hhi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma log_absorb (hR : Tendsto R l atTop) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in l, log 2 ≤ c * R i := by
  filter_upwards [hR.eventually (eventually_ge_atTop (log 2 / c))] with i hi
  simpa only [mul_comm] using (div_le_iff₀ hc).mp hi

/-- Exponential accuracy on an arbitrary family is equivalent to a
positive uniform lower bound for the cost divided by the large scale. -/
theorem Envelope.exp_iff (h : Envelope l R d r) (hR : Tendsto R l atTop) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, |r i| ≤ exp (-c * R i)) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c * R i ≤ d i) := by
  obtain ⟨η,hη,hh⟩ := h (1/2) (by norm_num) (by norm_num)
  constructor
  · rintro ⟨c,hc,hr⟩
    let a := min c η / 2
    have ha : 0 < a := by unfold a; exact half_pos (lt_min hc hη)
    have ha1 : 2*a ≤ c := by unfold a; linarith [min_le_left c η]
    have ha2 : 2*a ≤ η := by unfold a; linarith [min_le_right c η]
    refine ⟨a/2, by positivity, ?_⟩
    filter_upwards [hh,hr,log_absorb hR ha,hR.eventually (eventually_ge_atTop 0)]
      with i hi hi' hl hp
    have hc' := mul_le_mul_of_nonneg_right ha1 hp
    have hη' := mul_le_mul_of_nonneg_right ha2 hp
    have hu : exp (-(1+1/2)*d i) ≤ exp (-a * R i) := by
      apply (sub_le_iff_le_add.mp hi.1).trans
      apply (add_le_add ((le_abs_self _).trans hi') (le_refl _)).trans
      apply exp_pair_le <;> linarith
    have := exp_le_exp.mp hu
    linarith [mul_nonneg ha.le hp]
  · rintro ⟨c,hc,hd⟩
    let a := min (c/2) η / 2
    have ha : 0 < a := by unfold a; exact half_pos (lt_min (half_pos hc) hη)
    have ha1 : 2*a ≤ c/2 := by unfold a; linarith [min_le_left (c/2) η]
    have ha2 : 2*a ≤ η := by unfold a; linarith [min_le_right (c/2) η]
    refine ⟨a, ha, ?_⟩
    filter_upwards [hh,hd,log_absorb hR ha,hR.eventually (eventually_ge_atTop 0)]
      with i hi hi' hl hp
    have hc' := mul_le_mul_of_nonneg_right ha1 hp
    have hη' := mul_le_mul_of_nonneg_right ha2 hp
    have hu : exp (-(1-1/2)*d i) + exp (-η * R i) ≤ exp (-a * R i) :=
      exp_pair_le (by linarith) (by linarith)
    rw [abs_le]
    exact ⟨by linarith [exp_pos (-(1+1/2)*d i),exp_pos (-(1-1/2)*d i),hi.1],hi.2.trans hu⟩

/-- Any fixed multiplicative constant can be absorbed by slightly
weakening the exponential rate. -/
theorem Envelope.exp_bound_iff (h : Envelope l R d r) (hR : Tendsto R l atTop) :
    (∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in l, |r i| ≤ K * exp (-c * R i)) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c * R i ≤ d i) := by
  rw [← h.exp_iff hR]
  constructor
  · rintro ⟨c,K,hc,hK,hr⟩
    refine ⟨c/2,half_pos hc,?_⟩
    filter_upwards [hr,hR.eventually (eventually_ge_atTop (log K / (c/2)))] with i hi ha
    have ht := (div_le_iff₀ (half_pos hc)).mp ha
    apply hi.trans
    conv_lhs => lhs; rw [← exp_log hK]
    rw [← exp_add,exp_le_exp]
    linarith
  · rintro ⟨c,hc,hr⟩
    exact ⟨c,1,hc,one_pos,by simpa using hr⟩

/-- The same envelope holds after any exponentially small perturbation. -/
theorem Envelope.perturb {s : α → ℝ} (h : Envelope l R d r)
    (hR : Tendsto R l atTop) {ζ : ℝ} (hz : 0 < ζ)
    (hs : ∀ᶠ i in l, |s i - r i| ≤ exp (-ζ * R i)) : Envelope l R d s := by
  intro ε he he'
  obtain ⟨η,hη,hh⟩ := h ε he he'
  let a := min ζ η / 2
  have ha : 0 < a := half_pos (lt_min hz hη)
  have ha1 : 2*a ≤ ζ := by unfold a; linarith [min_le_left ζ η]
  have ha2 : 2*a ≤ η := by unfold a; linarith [min_le_right ζ η]
  refine ⟨a,ha,?_⟩
  filter_upwards [hh,hs,log_absorb hR ha,hR.eventually (eventually_ge_atTop 0)]
    with i hi hi' hl hp
  have hz' := mul_le_mul_of_nonneg_right ha1 hp
  have hη' := mul_le_mul_of_nonneg_right ha2 hp
  have hu : exp (-ζ * R i) + exp (-η * R i) ≤ exp (-a * R i) :=
    exp_pair_le (by linarith) (by linarith)
  obtain ⟨hs1,hs2⟩ := abs_le.mp hi'
  constructor <;> linarith [hi.1,hi.2]

private theorem power_half {m : ℕ} {a x v : ℝ}
    (hp : 0 ≤ v) (hb : v ≤ 1/2) (hl : a*x ≤ m) :
    v^m ≤ exp (-(log 2 * a)*x) := by
  have he : (1:ℝ)/2 = exp (-(log 2)) := by
    rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2),one_div]
  apply (pow_le_pow_left₀ hp hb m).trans
  rw [he,← exp_nat_mul,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hl (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))]

/-- On any proportional depth window satisfying this upper bound,
the factorial-scale analytic error is exponentially small in x. -/
theorem power_at_depth {m : ℕ} {C a x : ℝ} (hx : 0 < x) (hc : 0 ≤ C)
    (hl : a*x ≤ m) (hu : 4*C^2*(m:ℝ) ≤ x) :
    (C * √((m:ℝ)/x))^m ≤ exp (-(log 2 * a)*x) := by
  apply power_half (by positivity) _ hl
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ hx]
  linarith

/-- The previous estimate in the fourth-root coordinate used by the
elementary approximation. -/
theorem power_at_depth' {m : ℕ} {C a x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hxy : y^2*x=1) (hc : 0 ≤ C) (hl : a*x ≤ m) (hu : 4*C^2*(m:ℝ) ≤ x) :
    (C * (√(m:ℝ) * y))^m ≤ exp (-(log 2 * a)*x) := by
  have h : √(m:ℝ) * y = √((m:ℝ)/x) := by
    symm
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity),mul_pow,sq_sqrt (by positivity),
      div_eq_iff hx.ne',mul_assoc,hxy,mul_one]
  rw [h]
  exact power_at_depth hx hc hl hu

end A002956.ArithmeticLaw
