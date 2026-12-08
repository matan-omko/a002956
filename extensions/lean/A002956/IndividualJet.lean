import A002956.PowerCoefficients
import A002956.AllColorsExplicit
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.FieldTheory.AlgebraicClosure

/-! Specialization of Taylor coefficients in one auxiliary parameter.
We work with pairs of analytic germs, at the given parameter and at zero. -/
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace A002956.Power.Specialize
open Filter Topology Polynomial Finset
noncomputable section

def Rel (t a b : ℝ) : Prop := ∃ p : (algebraicClosure ℚ ℝ)[X], aeval t p = a ∧ aeval (0 : ℝ) p = b

variable {t a b c d : ℝ}

theorem Rel.alg (t : ℝ) (ha : IsAlgebraic ℚ a) : Rel t a a :=
  ⟨Polynomial.C (⟨a, mem_algebraicClosure_iff.mpr ha⟩ : algebraicClosure ℚ ℝ),
    by rw [aeval_C]; rfl, by rw [aeval_C]; rfl⟩

theorem Rel.rat (t : ℝ) (r : ℚ) : Rel t r r := Rel.alg t (isAlgebraic_rat ℚ r)

theorem Rel.param (t : ℝ) : Rel t t 0 := ⟨X, by simp, by simp⟩

theorem Rel.add (h : Rel t a b) (k : Rel t c d) : Rel t (a+c) (b+d) := by
  obtain ⟨p,hp,hp'⟩ := h
  obtain ⟨q,hq,hq'⟩ := k
  exact ⟨p+q,by rw [map_add,hp,hq],by rw [map_add,hp',hq']⟩

theorem Rel.sub (h : Rel t a b) (k : Rel t c d) : Rel t (a-c) (b-d) := by
  obtain ⟨p,hp,hp'⟩ := h
  obtain ⟨q,hq,hq'⟩ := k
  exact ⟨p-q,by rw [map_sub,hp,hq],by rw [map_sub,hp',hq']⟩

theorem Rel.mul (h : Rel t a b) (k : Rel t c d) : Rel t (a*c) (b*d) := by
  obtain ⟨p,hp,hp'⟩ := h
  obtain ⟨q,hq,hq'⟩ := k
  exact ⟨p*q,by rw [map_mul,hp,hq],by rw [map_mul,hp',hq']⟩

theorem Rel.zero (t : ℝ) : Rel t 0 0 := ⟨0, by simp, by simp⟩
theorem Rel.one (t : ℝ) : Rel t 1 1 := ⟨1, by simp, by simp⟩

theorem Rel.sum {ι : Type} (s : Finset ι) {f g : ι → ℝ}
    (h : ∀ i, Rel t (f i) (g i)) : Rel t (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Rel.zero t
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i).add ih

theorem Rel.ne (h : Rel t a b) (ht : Transcendental ℚ t) (hb : b ≠ 0) : a ≠ 0 := by
  obtain ⟨p,hp,hp'⟩ := h
  intro ha
  exact ht.extendScalars (algebraicClosure ℚ ℝ) ⟨p,fun he => hb (by rw [←hp',he,map_zero]),hp.trans ha⟩

structure Jet (t : ℝ) (n : ℕ) (f g : ℝ → ℝ) : Prop where
  left : AnalyticAt ℝ f 0
  right : AnalyticAt ℝ g 0
  spec : ∀ i ≤ n, Rel t (iteratedDeriv i f 0) (iteratedDeriv i g 0)

namespace Jet
variable {n : ℕ} {f g u v : ℝ → ℝ}

theorem value (h : Jet t n f g) : Rel t (f 0) (g 0) := by
  simpa using h.spec 0 (Nat.zero_le n)

theorem lower (h : Jet t (n+1) f g) : Jet t n f g :=
  ⟨h.left,h.right,fun i hi => h.spec i (by omega)⟩

theorem diff (h : Jet t (n+1) f g) : Jet t n (deriv f) (deriv g) :=
  ⟨h.left.deriv,h.right.deriv,fun i hi => by
    simpa only [iteratedDeriv_succ'] using h.spec (i+1) (by omega)⟩

theorem base (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h : Rel t (f 0) (g 0)) : Jet t 0 f g :=
  ⟨hf,hg,fun i hi => by obtain rfl := Nat.eq_zero_of_le_zero hi; simpa using h⟩

theorem step (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h : Rel t (f 0) (g 0)) (hd : Jet t n u v)
    (he : deriv f =ᶠ[𝓝 0] u) (he' : deriv g =ᶠ[𝓝 0] v) : Jet t (n+1) f g := by
  refine ⟨hf,hg,?_⟩
  rintro (_|i) hi
  · simpa using h
  · rw [iteratedDeriv_succ',iteratedDeriv_succ',he.iteratedDeriv_eq i,he'.iteratedDeriv_eq i]
    exact hd.spec _ (by omega)

theorem const (n : ℕ) (h : Rel t a b) : Jet t n (fun _ => a) (fun _ => b) := by
  induction n generalizing a b with
  | zero => exact base analyticAt_const analyticAt_const h
  | succ n ih =>
    exact step analyticAt_const analyticAt_const h (ih (Rel.zero t))
      (by filter_upwards with x; simp) (by filter_upwards with x; simp)

theorem var (t : ℝ) (n : ℕ) : Jet t n (fun x => x) (fun x => x) := by
  cases n with
  | zero => exact base analyticAt_id analyticAt_id (Rel.zero t)
  | succ n =>
    exact step analyticAt_id analyticAt_id (Rel.zero t) (const n (Rel.one t))
      (by filter_upwards with x; simp) (by filter_upwards with x; simp)

theorem add (h : Jet t n f g) (k : Jet t n u v) :
    Jet t n (fun x => f x + u x) (fun x => g x + v x) := by
  have hf := h.left.fun_add k.left
  have hg := h.right.fun_add k.right
  have hv := h.value.add k.value
  induction n generalizing f g u v with
  | zero => exact base hf hg hv
  | succ n ih =>
    have aux {p q : ℝ → ℝ} (hp : AnalyticAt ℝ p 0) (hq : AnalyticAt ℝ q 0) :
        deriv (fun x => p x + q x) =ᶠ[𝓝 0] fun x => deriv p x + deriv q x := by
      filter_upwards [hp.eventually_analyticAt,hq.eventually_analyticAt] with x hpx hqx
      exact deriv_add hpx.differentiableAt hqx.differentiableAt
    exact step hf hg hv (ih h.diff k.diff (h.left.deriv.fun_add k.left.deriv)
      (h.right.deriv.fun_add k.right.deriv) (h.diff.value.add k.diff.value))
      (aux h.left k.left) (aux h.right k.right)

theorem mul (h : Jet t n f g) (k : Jet t n u v) :
    Jet t n (fun x => f x * u x) (fun x => g x * v x) := by
  induction n generalizing f g u v with
  | zero => exact base (h.left.fun_mul k.left) (h.right.fun_mul k.right) (h.value.mul k.value)
  | succ n ih =>
    have aux {p q : ℝ → ℝ} (hp : AnalyticAt ℝ p 0) (hq : AnalyticAt ℝ q 0) :
        deriv (fun x => p x * q x) =ᶠ[𝓝 0] fun x => deriv p x * q x + p x * deriv q x := by
      filter_upwards [hp.eventually_analyticAt,hq.eventually_analyticAt] with x hpx hqx
      exact deriv_mul hpx.differentiableAt hqx.differentiableAt
    exact step (h.left.fun_mul k.left) (h.right.fun_mul k.right) (h.value.mul k.value)
      ((ih h.diff k.lower).add (ih h.lower k.diff)) (aux h.left k.left) (aux h.right k.right)

theorem pow (h : Jet t n f g) (k : ℕ) :
    Jet t n (fun x => f x ^ k) (fun x => g x ^ k) := by
  induction k with
  | zero => simpa using const n (Rel.one t)
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem sum {ι : Type} (s : Finset ι) {p q : ι → ℝ → ℝ} (h : ∀ i, Jet t n (p i) (q i)) :
    Jet t n (fun x => ∑ i ∈ s, p i x) (fun x => ∑ i ∈ s, q i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const n (Rel.zero t)
  | @insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih

end Jet
end
end A002956.Power.Specialize

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace A002956.Power.Specialize.Jet
open Filter Topology Finset
noncomputable section
variable {t a b : ℝ} {n : ℕ} {f g u v : ℝ → ℝ}

theorem inv (h : Jet t n f g) (hf : f 0 ≠ 0) (hg : g 0 ≠ 0)
    (hr : Rel t (f 0)⁻¹ (g 0)⁻¹) :
    Jet t n (fun x => (f x)⁻¹) (fun x => (g x)⁻¹) := by
  induction n with
  | zero => exact base (h.left.fun_inv hf) (h.right.fun_inv hg) hr
  | succ n ih =>
    have aux {p : ℝ → ℝ} (hp : AnalyticAt ℝ p 0) (h0 : p 0 ≠ 0) :
        deriv (fun x => (p x)⁻¹) =ᶠ[𝓝 0] fun x => -1 * deriv p x * ((p x)⁻¹)^2 := by
      filter_upwards [hp.eventually_analyticAt,hp.continuousAt.eventually_ne h0] with x hx hx'
      rw [deriv_inv'' hx.differentiableAt hx',div_eq_mul_inv,inv_pow]
      ring
    have hn : Rel t (-1) (-1) := by simpa using Rel.rat t (-1)
    exact step (h.left.fun_inv hf) (h.right.fun_inv hg) hr
      (((const n hn).mul h.diff).mul ((ih h.lower).pow 2)) (aux h.left hf) (aux h.right hg)

theorem exp (h : Jet t n f g) (hf : f 0 = 0) (hg : g 0 = 0) :
    Jet t n (fun x => Real.exp (f x)) (fun x => Real.exp (g x)) := by
  have hv : Rel t (Real.exp (f 0)) (Real.exp (g 0)) := by simp [hf,hg,Rel.one]
  induction n with
  | zero => exact base h.left.rexp' h.right.rexp' hv
  | succ n ih =>
    have aux {p : ℝ → ℝ} (hp : AnalyticAt ℝ p 0) :
        deriv (fun x => Real.exp (p x)) =ᶠ[𝓝 0] fun x => Real.exp (p x) * deriv p x := by
      filter_upwards [hp.eventually_analyticAt] with x hx
      exact hx.differentiableAt.hasDerivAt.exp.deriv
    exact step h.left.rexp' h.right.rexp' hv ((ih h.lower).mul h.diff)
      (aux h.left) (aux h.right)

theorem rpow (h : Jet t n f g) (hf : f 0 = 1) (hg : g 0 = 1) (ha : Rel t a a) :
    Jet t n (fun x => (f x)^a) (fun x => (g x)^a) := by
  have hf' : 0 < f 0 := by rw [hf]; norm_num
  have hg' : 0 < g 0 := by rw [hg]; norm_num
  have hv : Rel t (f 0 ^ a) (g 0 ^ a) := by simp [hf,hg,Rel.one]
  induction n with
  | zero => exact base (analytic_power h.left hf' _) (analytic_power h.right hg' _) hv
  | succ n ih =>
    have aux {p : ℝ → ℝ} (hp : AnalyticAt ℝ p 0) (h0 : 0 < p 0) :
        deriv (fun x => p x ^ a) =ᶠ[𝓝 0] fun x => deriv p x * a * (p x ^ a * (p x)⁻¹) := by
      filter_upwards [hp.eventually_analyticAt,hp.continuousAt.eventually_ne h0.ne'] with x hx hx'
      rw [(hx.differentiableAt.hasDerivAt.rpow_const (p:=a) (Or.inl hx')).deriv,
        Real.rpow_sub_one hx',div_eq_mul_inv]
    have hi := h.lower.inv hf'.ne' hg'.ne' (by simp [hf,hg,Rel.one])
    exact step (analytic_power h.left hf' _) (analytic_power h.right hg' _) hv
      ((h.diff.mul (const n ha)).mul ((ih h.lower).mul hi)) (aux h.left hf') (aux h.right hg')

theorem sqrt (h : Jet t n f g) (hf : f 0 = 1) (hg : g 0 = 1) :
    Jet t n (fun x => Real.sqrt (f x)) (fun x => Real.sqrt (g x)) := by
  simp only [Real.sqrt_eq_rpow]
  exact h.rpow hf hg (by simpa using Rel.rat t (1/2))

end
end A002956.Power.Specialize.Jet
