import Hull
import Dictionary
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# When does the peak fiber determine all oscillations?

For decreasing profiles on any finite prime set, the answer is precisely
subadditivity of the loss. Neither products nor a fixed observation are needed.
-/
namespace Minimax.Hull
open Finset

def active (P : Finset ℕ) (a : ℕ) := P.filter (· ∣ a)

def box (m : ℕ) (P : Finset ℕ) := m * ∏ p ∈ P, p

/-- A nonnegative decreasing profile on the extra prime factors of multiples of m. -/
structure Profile (m : ℕ) (P : Finset ℕ) (f : ℕ → ℝ) (v : Finset ℕ → ℝ) : Prop where
  primes : ∀ p ∈ P, Nat.Prime p
  off : ∀ n, ¬ m ∣ n → f n = 0
  value : ∀ a, f (m*a) = v (active P a)
  lower : ∀ A ⊆ P, 0 ≤ v A
  anti : ∀ {A B}, A ⊆ B → B ⊆ P → v B ≤ v A

/-- Subadditivity of the loss A ↦ v ∅ - v A. -/
def SubLoss (P : Finset ℕ) (v : Finset ℕ → ℝ) :=
  ∀ A ⊆ P, ∀ B ⊆ P, v A - v (A ∪ B) ≤ v ∅ - v B

variable {m : ℕ} {P : Finset ℕ} {f : ℕ → ℝ} {v : Finset ℕ → ℝ}
variable {Y : Type*} {obs : ℕ → Y} {x y : ℕ}

theorem box_pos (hm : 0 < m) (hp : ∀ p ∈ P, Nat.Prime p) : 0 < box m P :=
  Nat.mul_pos hm (prod_pos fun p h => (hp p h).pos)

private theorem active_subset (P : Finset ℕ) (a : ℕ) : active P a ⊆ P := filter_subset _ _

private theorem active_prod (hp : ∀ p ∈ P, Nat.Prime p) {T : Finset ℕ} (ht : T ⊆ P) :
    active P (∏ p ∈ T, p) = T := by
  ext p
  rw [active,mem_filter]
  constructor
  · rintro ⟨h,hd⟩
    obtain ⟨q,hq,hpq⟩ := ((hp _ h).prime.dvd_finset_prod_iff id).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq (hp _ h) (hp _ (ht hq))).mp hpq).symm ▸ hq
  · exact fun h => ⟨ht h,dvd_prod_of_mem id h⟩

namespace Profile
variable (h : Profile m P f v)
include h

theorem peak : f m = v ∅ := by
  simpa only [prod_empty,mul_one,active_prod h.primes (empty_subset P)] using
    (h.value (∏ p ∈ (∅ : Finset ℕ), p)).trans (congrArg v (active_prod h.primes (empty_subset P)))

theorem range (n : ℕ) : 0 ≤ f n ∧ f n ≤ f m := by
  rw [h.peak]
  by_cases hn : m ∣ n
  · obtain ⟨q,rfl⟩ := hn
    rw [h.value]
    exact ⟨h.lower _ (active_subset _ _),h.anti (empty_subset _) (active_subset _ _)⟩
  · rw [h.off n hn]
    exact ⟨le_rfl,h.lower _ (empty_subset _)⟩

/-- Taking a gcd with the witness strips away shared primes and pushes a
one-sided oscillation to the peak fiber. -/
theorem compress (hm : 0 < m) (hl : SubLoss P v) (hc : Compatible obs)
    (hx : 0 < x) (hy : 0 < y) (he : obs x = obs y) :
    ∃ z ∈ (box m P).divisors, obs m = obs z ∧ f x - f y ≤ f m - f z := by
  have hb := (box_pos hm h.primes).ne'
  by_cases hmx : m ∣ x
  · by_cases hmy : m ∣ y
    · obtain ⟨a,rfl⟩ := hmx
      obtain ⟨b,rfl⟩ := hmy
      let T := active P b \ active P a
      let t := ∏ p ∈ T, p
      have ht : T ⊆ P := sdiff_subset.trans (active_subset _ _)
      have hd : t ∣ b := by
        have hh : T ⊆ b.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
          ⟨h.primes _ (ht hp),(mem_filter.mp (mem_sdiff.mp hp).1).2,
            (Nat.pos_of_mul_pos_left hy).ne'⟩
        exact (prod_dvd_prod_of_subset T _ id hh).trans (Nat.prod_primeFactors_dvd b)
      have ha : t.Coprime a := Nat.coprime_prod_left_iff.mpr fun p hp =>
        (h.primes _ (ht hp)).coprime_iff_not_dvd.mpr fun he' =>
          (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨ht hp,he'⟩)
      refine ⟨m*t,Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left m
        (prod_dvd_prod_of_subset T _ id ht),hb⟩,?_,?_⟩
      · have eq := hc hx hy (Nat.mul_pos hm (prod_pos fun p hp => (h.primes _ (ht hp)).pos)) he
        rw [Nat.gcd_eq_right (Nat.mul_dvd_mul_left m hd),Nat.gcd_mul_left,
          ha.symm.gcd_eq_one,mul_one] at eq
        exact eq
      · rw [h.value,h.value,h.peak,h.value,show active P t = T from active_prod h.primes ht]
        have hh := hl _ (active_subset P a) _ ht
        rw [show active P a ∪ T = active P a ∪ active P b from union_sdiff_self_eq_union] at hh
        exact (sub_le_sub_left (h.anti subset_union_right
          (union_subset (active_subset _ _) (active_subset _ _))) _).trans hh
    · have e := hc hx hy hm he
      rw [Nat.gcd_eq_right hmx] at e
      have hn : ¬m ∣ y.gcd m := fun hd => hmy (hd.trans (Nat.gcd_dvd_left _ _))
      exact ⟨y.gcd m,Nat.mem_divisors.mpr ⟨(Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _),hb⟩,
        e,by rw [h.off _ hmy,h.off _ hn]; exact sub_le_sub (h.range x).2 le_rfl⟩
  · refine ⟨m,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hb⟩,rfl,?_⟩
    rw [h.off x hmx,sub_self]
    exact sub_nonpos.mpr (h.range y).1

theorem diameter_iff (hm : 0 < m) (hl : SubLoss P v) (hc : Compatible obs) (B : ℝ) :
    (∀ x y : ℕ, 0 < x → 0 < y → obs x = obs y → |f x - f y| ≤ B) ↔
    ∀ z ∈ (box m P).divisors, obs m = obs z → f m - f z ≤ B := by
  constructor
  · intro hd z hz he
    exact (le_abs_self _).trans (hd m z hm (Nat.pos_of_dvd_of_pos
      (Nat.mem_divisors.mp hz).1 (box_pos hm h.primes)) he)
  · intro hu x y hx hy he
    obtain ⟨z,hz,h₁,h₂⟩ := h.compress hm hl hc hx hy he
    obtain ⟨t,ht,h₃,h₄⟩ := h.compress hm hl hc hy hx he.symm
    exact abs_sub_le_iff.mpr ⟨h₂.trans (hu z hz h₁), h₄.trans (hu t ht h₃)⟩

/-- Necessity needs only finite tests. To isolate B, read divisibility by
m and every m*p with p outside B. -/
theorem subLoss_iff (hm : 0 < m) :
    SubLoss P v ↔ ∀ obs : ℕ → Set ℕ, Compatible obs → ∀ R : ℝ,
      (∀ z ∈ (box m P).divisors, obs m = obs z → f m - f z ≤ R) →
      ∀ x y : ℕ, 0 < x → 0 < y → obs x = obs y → |f x - f y| ≤ R := by
  refine ⟨fun hl _ hc R => (h.diameter_iff hm hl hc R).mpr,?_⟩
  intro hu A hA B hB
  let D : Set ℕ := {d | d = m ∨ ∃ p ∈ P \ B, d = m*p}
  let O := fun n => {d | d ∈ D ∧ d ∣ n}
  have eq (x y : ℕ) : O x = O y ↔ Same D x y := by
    simp only [O, Set.ext_iff,Set.mem_setOf_eq, and_congr_right_iff,Same]
  have hc : Compatible O := (compatible_iff O).mpr ⟨D,fun x y _ _ => eq x y⟩
  have hb : ∀ z ∈ (box m P).divisors, O m = O z → f m - f z ≤ v ∅ - v B := by
    intro z _ he
    have hz := (eq _ _).mp he
    obtain ⟨a,rfl⟩ := (hz m (Or.inl rfl)).mp dvd_rfl
    rw [h.peak,h.value]
    apply sub_le_sub_left
    apply h.anti _ hB
    intro p hp
    obtain ⟨hp,hpa⟩ := mem_filter.mp hp
    by_contra hn
    have hd := (hz (m*p) (Or.inr ⟨p,mem_sdiff.mpr ⟨hp,hn⟩,rfl⟩)).mpr
      (Nat.mul_dvd_mul_left m hpa)
    have hd' : m*p ∣ m*1 := by simpa using hd
    exact (h.primes _ hp).ne_one (Nat.eq_one_of_dvd_one ((Nat.mul_dvd_mul_iff_left hm).mp hd'))
  let pt := fun T : Finset ℕ => m * ∏ p ∈ T, p
  have pos {T} (ht : T ⊆ P) : 0 < pt T := box_pos hm fun p hp => h.primes _ (ht hp)
  have mem {T} (ht : T ⊆ P) {p} (hp : p ∈ P) : m*p ∣ pt T ↔ p ∈ T := by
    change m*p ∣ m * ∏ p ∈ T, p ↔ _
    rw [Nat.mul_dvd_mul_iff_left hm]
    have he := active_prod h.primes ht
    simpa [active,hp] using (show p ∈ active P (∏ p ∈ T, p) ↔ p ∈ T by rw [he])
  have hAB := union_subset hA hB
  have hs : Same D (pt A) (pt (A ∪ B)) := by
    rintro d (rfl | ⟨p,hp,rfl⟩)
    · exact iff_of_true (dvd_mul_right _ _) (dvd_mul_right _ _)
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    rw [mem hA hp,mem hAB hp,mem_union,or_iff_left hn]
  have H := (le_abs_self _).trans (hu O hc _ hb _ _ (pos hA) (pos hAB) ((eq _ _).mpr hs))
  simpa only [pt,h.value,active_prod h.primes hA,active_prod h.primes hAB] using H

end Profile

/-- Product attenuation implies both monotonicity and subadditive loss. -/
theorem product_profile {ρ : ℕ → ℝ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hf : 0 ≤ f m) (ho : ∀ n, ¬m ∣ n → f n = 0)
    (hv : ∀ a, f (m*a) = f m * ∏ p ∈ active P a, ρ p)
    (hb : ∀ p ∈ P, 0 ≤ ρ p ∧ ρ p ≤ 1) :
    let V := fun T : Finset ℕ => f m * ∏ p ∈ T, ρ p
    Profile m P f V ∧ SubLoss P V := by
  have bound {A : Finset ℕ} (ha : A ⊆ P) :
      0 ≤ (∏ p ∈ A, ρ p) ∧ (∏ p ∈ A, ρ p) ≤ 1 :=
    ⟨prod_nonneg fun p h => (hb _ (ha h)).1,
      prod_le_one (fun p h => (hb _ (ha h)).1) (fun p h => (hb _ (ha h)).2)⟩
  have anti {A B : Finset ℕ} (ha : A ⊆ B) (hb' : B ⊆ P) :
      (∏ p ∈ B, ρ p) ≤ ∏ p ∈ A, ρ p := by
    rw [← prod_sdiff ha]
    exact mul_le_of_le_one_left (bound (ha.trans hb')).1 (bound (sdiff_subset.trans hb')).2
  refine ⟨⟨hp,ho,hv,fun _ ha => mul_nonneg hf (bound ha).1,
    fun ha hb' => mul_le_mul_of_nonneg_left (anti ha hb') hf⟩,?_⟩
  intro A ha B hb'
  simp only [prod_empty,← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ hf
  rw [← union_sdiff_self_eq_union,prod_union disjoint_sdiff,← mul_one_sub]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (bound (sdiff_subset.trans hb')).2)
    (bound ha).2).trans (sub_le_sub_left (anti sdiff_subset hb') _)

/-- All multiplicative dictionaries induce product profiles. -/
theorem dictionary_profile (D : Dictionary) (hm : 0 < m) :
    ∃ v, Profile m m.primeFactors (D.w m) v ∧ SubLoss m.primeFactors v := by
  suffices ∃ ρ : ℕ → ℝ, (∀ a, D.w m (m*a) = D.w m m * ∏ p ∈ active m.primeFactors a, ρ p) ∧
      (∀ p ∈ m.primeFactors, 0 ≤ ρ p ∧ ρ p ≤ 1) by
    obtain ⟨ρ,hv,hb⟩ := this
    exact ⟨_,product_profile (fun _ hp => Nat.prime_of_mem_primeFactors hp)
      (D.diag hm).le (fun _ h => D.zero h) hv hb⟩
  induction m using Nat.recOnPosPrimePosCoprime with
  | h0 => omega
  | h1 => exact ⟨fun _ => 1, by simp [D.one], by simp⟩
  | hp p e hp he =>
    let r := D.w (p^e) 0 / D.w (p^e) (p^e)
    have hx := D.bounds hp he
    refine ⟨fun _ => r,?_,fun _ _ =>
      ⟨(div_pos hx.1 (D.diag hm)).le,(div_le_one (D.diag hm)).mpr hx.2.le⟩⟩
    intro a
    rw [active,Nat.primeFactors_prime_pow he.ne' hp,filter_singleton]
    by_cases ha : p ∣ a
    · have hd : p^(e+1) ∣ p^e*a := by rw [pow_succ]; exact Nat.mul_dvd_mul_left _ ha
      rw [if_pos ha,prod_singleton,D.tail hp he hd]
      exact (mul_div_cancel₀ _ (D.diag hm).ne').symm
    · have hn : ¬p^(e+1) ∣ p^e*a := by rwa [pow_succ,Nat.mul_dvd_mul_iff_left hm]
      rw [if_neg ha,prod_empty,mul_one,D.peak hp he (dvd_mul_right _ _) hn]
  | h a b ha hb hc ia ib =>
    have hap : 0 < a := by omega
    have hbp : 0 < b := by omega
    obtain ⟨r,hr,hra⟩ := ia hap
    obtain ⟨s,hs,hsb⟩ := ib hbp
    rw [Nat.primeFactors_mul hap.ne' hbp.ne']
    let t := fun p => if p ∈ a.primeFactors then r p else s p
    refine ⟨t,?_,fun p hp => ?_⟩
    · intro n
      have hd : Disjoint (active a.primeFactors n) (active b.primeFactors n) :=
        hc.disjoint_primeFactors.mono (active_subset _ _) (active_subset _ _)
      have eq : active (a.primeFactors ∪ b.primeFactors) n =
          active a.primeFactors n ∪ active b.primeFactors n := filter_union _ _ _
      have ea : ∏ p ∈ active a.primeFactors n, t p = ∏ p ∈ active a.primeFactors n, r p :=
        prod_congr rfl fun _ hp => if_pos (active_subset _ _ hp)
      have eb : ∏ p ∈ active b.primeFactors n, t p = ∏ p ∈ active b.primeFactors n, s p :=
        prod_congr rfl fun _ hp => if_neg
          (disjoint_right.mp hc.disjoint_primeFactors (active_subset _ _ hp))
      rw [D.diag_mul hap hbp hc,D.mul hap hbp hc,eq,prod_union hd,ea,eb,
        mul_assoc,D.stable hbp hc.symm,← mul_assoc,mul_comm a b,mul_assoc,D.stable hap hc,
        hr,hs,mul_mul_mul_comm]
    · unfold t
      split
      next h => exact hra _ h
      next h => exact hsb _ ((mem_union.mp hp).resolve_left h)

end Minimax.Hull
