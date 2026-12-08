import A002956.PowerPolynomial

namespace A002956.Power
open Filter Topology Asymptotics Finset

/-- A complete quarter-power expansion, allowing n-dependent coefficients. -/
def Good (f : ℕ → ℝ) (c : ℕ → ℕ → ℝ) : Prop :=
  ∀ K : ℕ, (fun n => f n - trunc c K n) =O[atTop] (fun n => x n ^ (K+1))

variable {f a : ℕ → ℝ} {c b : ℕ → ℕ → ℝ} {p q : ℕ}

/-- A further power is negligible even when the exponent varies. -/
theorem moving_power_small (d : ℕ → ℕ) :
    (fun n => x n^(d n+1)) =o[atTop] (fun n => x n^(d n)) := by
  have hx : x =o[atTop] (fun _ => (1:ℝ)) := (isLittleO_one_iff ℝ).mpr <|
    ((tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop _
  simpa only [mul_one,←pow_succ] using
    (isBigO_refl (fun n => x n^(d n)) atTop).mul_isLittleO hx

theorem next_power_small (k : ℕ) :
    (fun n => x n^(k+1)) =o[atTop] (fun n => x n^k) :=
  moving_power_small (fun _ => k)

theorem Good.little (h : Good f c) (k : ℕ) :
    (fun n => f n - trunc c k n) =o[atTop] (fun n => x n^k) :=
  (h k).trans_isLittleO (next_power_small k)

/-- A periodic coefficient cannot disappear into a smaller-order remainder.
The progression starting at zero also detects its value at zero. -/
theorem periodic_zero (hp : 0<p) (ha : Function.Periodic a p) (k : ℕ)
    (h : (fun n => a n * x n^k) =o[atTop] (fun n => x n^k)) : ∀ n, a n = 0 := by
  have ht : Tendsto a atTop (𝓝 0) := by
    apply h.tendsto_div_nhds_zero.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hx : 0<x n := by unfold x; positivity
    rw [mul_div_cancel_right₀ _ (pow_pos hx k).ne']
  intro n
  have hprog : Tendsto (fun i : ℕ => n+i*p) atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_mul_of_pos_right i hp).trans
      (Nat.le_add_left _ _)) tendsto_id
  have he : Tendsto (fun _ : ℕ => a n) atTop (𝓝 0) := by
    apply (ht.comp hprog).congr'
    exact Eventually.of_forall (fun i => by simpa using (ha.nat_mul i) n)
  exact tendsto_nhds_unique tendsto_const_nhds he

/-- Every periodic candidate for the coefficient of x^k with a little-o
remainder is forced to agree pointwise with the original coefficient. -/
theorem Good.identify (h : Good f c) (k : ℕ) (hp : 0<p) (hc : Function.Periodic (c k) p)
    (hq : 0<q) (ha : Function.Periodic a q)
    (ho : (fun n => f n - ∑ j ∈ range k, c j n * x n^j - a n * x n^k)
      =o[atTop] (fun n => x n^k)) :
    c k = a := by
  have he : Function.Periodic (fun n => c k n - a n) (p*q) :=
    (show Function.Periodic (c k) (p*q) by simpa [mul_comm] using hc.nat_mul q).sub (ha.nat_mul p)
  have hs : (fun n => (c k n - a n) * x n^k) =o[atTop] (fun n => x n^k) := by
    refine (ho.sub (h.little k)).congr (fun n => ?_) (fun _ => rfl)
    rw [trunc,sum_range_succ]
    ring
  funext n
  exact sub_eq_zero.mp (periodic_zero (Nat.mul_pos hp hq) he k hs n)

theorem Good.sharp (h : Good f c) (K : ℕ) (r : ℝ) {p : ℕ} (hp : 0<p)
    (hper : Function.Periodic (c (K+1)) p)
    (hne : ¬ ∀ n : ℕ, 0<n → c (K+1) n = r) :
    ¬ (fun n => f n - trunc c K n - r*x n^(K+1)) =o[atTop] (fun n => x n^(K+1)) := by
  intro he
  have eq := h.identify (a:=fun _ => r) (K+1) hp hper (q:=1) one_pos (fun _ => rfl) he
  exact hne (fun n _ => congrFun eq n)

theorem periodic_mul {p : ℕ} {a : ℕ → ℝ} (hp : 0<p)
    (ha : Function.Periodic a p) (u : ℕ → ℝ) :
    (fun n => a n * u n) =O[atTop] u := by
  refine isBigO_of_le' (c:=∑ i ∈ range p, ‖a i‖) _ (fun n => ?_)
  rw [norm_mul,←ha.map_mod_nat n]
  exact mul_le_mul_of_nonneg_right (single_le_sum (fun i _ => norm_nonneg (a i))
    (mem_range.mpr (Nat.mod_lt n hp))) (norm_nonneg _)

theorem periodic_term_bound (hp : 0<p) (ha : Function.Periodic a p) (k : ℕ) :
    (fun n => a n * x n^k) =O[atTop] (fun n => x n^k) :=
  periodic_mul hp ha _

theorem lower_little {j K : ℕ} (hj : j≤K)
    (hb : ∀ k, ∃ p : ℕ, 0<p ∧ Function.Periodic (b k) p)
    (he : (fun n => f n - trunc b K n) =o[atTop] (fun n => x n ^ K)) :
    (fun n => f n - trunc b j n) =o[atTop] (fun n => x n ^ j) := by
  induction K,hj using Nat.le_induction with
  | base => exact he
  | succ k _ ih =>
    obtain ⟨p,hp,ha⟩ := hb (k+1)
    apply ih
    have ht := (he.isBigO.add (periodic_term_bound hp ha (k+1))).trans_isLittleO
      (next_power_small k)
    refine ht.congr (fun n => ?_) (fun _ => rfl)
    rw [trunc,trunc,sum_range_succ]
    ring

/-- A single periodic candidate at order K determines all coefficients
through K whenever its error is little-o of the last retained power. -/
theorem Good.unique_le (h : Good f c) (K : ℕ)
    (he : (fun n => f n - trunc b K n) =o[atTop] (fun n => x n ^ K))
    (hc : ∀ k, ∃ p : ℕ, 0<p ∧ Function.Periodic (c k) p)
    (hb : ∀ k, ∃ p : ℕ, 0<p ∧ Function.Periodic (b k) p)
    {k : ℕ} (hk : k≤K) : c k = b k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨p,hp,hcp⟩ := hc k
    obtain ⟨q,hq,hbq⟩ := hb k
    apply h.identify k hp hcp hq hbq
    refine (lower_little hk hb he).congr (fun n => ?_) (fun _ => rfl)
    have hs : (∑ j ∈ range k, c j n * x n^j) = ∑ j ∈ range k, b j n * x n^j :=
      sum_congr rfl fun j hj => by
        rw [ih j (mem_range.mp hj) ((mem_range.mp hj).le.trans hk)]
    rw [trunc,sum_range_succ,hs,sub_add_eq_sub_sub]

theorem Good.unique_through (h : Good f c) (K : ℕ)
    (he : (fun n => f n - trunc b K n) =o[atTop] (fun n => x n ^ K))
    (hc : ∀ k, ∃ p : ℕ, 0<p ∧ Function.Periodic (c k) p)
    (hb : ∀ k, ∃ p : ℕ, 0<p ∧ Function.Periodic (b k) p) : c K = b K :=
  h.unique_le K he hc hb le_rfl

/-- Periods may vary with the order and between the two expansions. -/
theorem Good.unique (h : Good f c) (h' : Good f b)
    (hc : ∀ k, ∃ p : ℕ, 0<p ∧ Function.Periodic (c k) p)
    (hb : ∀ k, ∃ p : ℕ, 0<p ∧ Function.Periodic (b k) p) : c = b :=
  funext fun k => h.unique_through k (h'.little k) hc hb

end A002956.Power
