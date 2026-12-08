import Dictionary
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp coefficient extraction on a divisor box

At a prime-power level the lower rows at the top form a strict convex
combination of their values at every preceding level. Half the difference
from this combination extracts the top coefficient. Tensoring the maps
gives a norm-one extractor, with equality forcing saturation at every
divisor. No monotonicity of the tails across levels is required.
-/

namespace Minimax.Dictionary
open Finset
noncomputable section

variable (D : Dictionary)

/-- The radius of one row after removing all proper unitary factors. -/
def radius (m : ℕ) : ℝ := D.w m m / 2 ^ m.primeFactors.card

theorem radius_pos {m : ℕ} (hm : 0 < m) : 0 < D.radius m :=
  div_pos (D.diag hm) (by positivity)

theorem radius_mul {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hc : g.Coprime h) :
    D.radius (g*h) = D.radius g * D.radius h := by
  rw [radius, radius, radius, D.diag_mul hg hh hc,
    Nat.primeFactors_mul hg.ne' hh.ne', card_union_of_disjoint hc.disjoint_primeFactors,
    pow_add, div_mul_div_comm]

theorem radius_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    D.radius (p^e) = D.w (p^e) (p^e) / 2 := by
  simp [radius, Nat.primeFactors_pow p he.ne', hp]

abbrev Form := (ℕ → ℝ) →ₗ[ℝ] ℝ

private def ev (n : ℕ) : Form := LinearMap.proj n

def below (p n : ℕ) : ℕ → Form
  | 0 => ev n
  | k+1 =>
    let t := D.w (p^(k+1)) 0 / D.w (p^(k+1)) (p^(k+1))
    t • ev (p^(k+1)*n) + (1-t) • below p n k

theorem below_step (p n k : ℕ) (f : ℕ → ℝ) :
    D.below p n (k+1) f =
      let t := D.w (p^(k+1)) 0 / D.w (p^(k+1)) (p^(k+1))
      t * f (p^(k+1)*n) + (1-t) * D.below p n k f := by
  rw [below]
  rfl

private theorem convex_tight {x y t C : ℝ} (ht : 0 < t) (hu : t < 1)
    (hx : |x| ≤ C) (hy : |y| ≤ C) :
    |t*x+(1-t)*y| ≤ C ∧ (|t*x+(1-t)*y| = C → |x| = C ∧ |y| = C) := by
  have hs := sub_pos.mpr hu
  have h := abs_add_le (t*x) ((1-t)*y)
  rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_pos hs] at h
  have hx' := mul_le_mul_of_nonneg_left hx ht.le
  have hy' := mul_le_mul_of_nonneg_left hy hs.le
  refine ⟨by linarith, fun he => ⟨hx.eq_or_lt.resolve_right ?_,hy.eq_or_lt.resolve_right ?_⟩⟩
  · intro h'
    linarith [mul_lt_mul_of_pos_left h' ht]
  · intro h'
    linarith [mul_lt_mul_of_pos_left h' hs]

theorem below_tight {p : ℕ} (hp : p.Prime) (n k : ℕ) (f : ℕ → ℝ) (C : ℝ)
    (h : ∀ i ≤ k, |f (p^i*n)| ≤ C) :
    |D.below p n k f| ≤ C ∧
      (|D.below p n k f| = C → ∀ i ≤ k, |f (p^i*n)| = C) := by
  induction k with
  | zero =>
    have hx := h 0 le_rfl
    simp only [pow_zero,one_mul] at hx
    change |f n| ≤ C ∧ (|f n| = C → _)
    exact ⟨hx, fun he i hi => by simpa [show i=0 by omega] using he⟩
  | succ k ih =>
    obtain ⟨ht,hu⟩ := D.bounds hp (Nat.succ_pos k)
    have hd := D.diag (pow_pos hp.pos (k+1))
    obtain ⟨hb,hb'⟩ := ih (fun i hi => h i (by omega))
    rw [D.below_step]
    have hc := convex_tight (div_pos ht hd) ((div_lt_one hd).mpr hu) (h _ le_rfl) hb
    refine ⟨hc.1,fun he i hi => ?_⟩
    rcases hi.eq_or_lt with rfl|hlt
    · exact (hc.2 he).1
    · exact hb' (hc.2 he).2 i (by omega)

private theorem pow_not_dvd {p n : ℕ} (hp : p.Prime) (hn : ¬p ∣ n)
    {i j : ℕ} (hi : i < j) : ¬p^j ∣ p^i*n := by
  intro hd
  exact hn ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos i)).mp
    (by rw [← pow_succ]; exact dvd_trans (pow_dvd_pow p hi) hd))

private theorem below_zero {p n : ℕ} (hp : p.Prime) (hn : ¬p ∣ n) (k b : ℕ) :
    D.below p n k (D.w (p^(k+1)*b)) = 0 := by
  apply abs_nonpos_iff.mp
  refine (D.below_tight hp n k _ _ (fun i hi => ?_)).1
  rw [D.zero (fun h => pow_not_dvd hp hn (Nat.lt_succ_of_le hi)
    (dvd_trans (dvd_mul_right _ _) h)),abs_zero]

private def axis (p k n : ℕ) : Form :=
  (1/2 : ℝ) • (ev (p^(k+1)*n) - D.below p n k)

private theorem axis_apply (p k n : ℕ) (f : ℕ → ℝ) :
    D.axis p k n f = (f (p^(k+1)*n) - D.below p n k f)/2 := by
  change (1/2 : ℝ) * (f (p^(k+1)*n) - D.below p n k f) = _
  ring

private theorem axis_tight {p : ℕ} (hp : p.Prime) (n k : ℕ) (f : ℕ → ℝ) (C : ℝ)
    (h : ∀ i ≤ k+1, |f (p^i*n)| ≤ C) :
    |D.axis p k n f| ≤ C ∧
      (|D.axis p k n f| = C → ∀ i ≤ k+1, |f (p^i*n)| = C) := by
  have hb := D.below_tight hp n k f C (fun i hi => h i (by omega))
  have hh := h _ le_rfl
  have ht := abs_sub (f (p^(k+1)*n)) (D.below p n k f)
  rw [D.axis_apply, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine ⟨by linarith [hb.1],fun he i hi => ?_⟩
  rcases hi.eq_or_lt with rfl|hlt
  · linarith [hb.1]
  · exact hb.2 (by linarith [hb.1]) i (by omega)

theorem shift_weight {p n b : ℕ} (hp : p.Prime) (hn : ¬p ∣ n)
    (hb : 0 < b) (hb' : ¬p ∣ b) (i j : ℕ) :
    D.w (p^j*b) (p^i*n) = D.w (p^j) (p^i) * D.w b n := by
  have hc := hp.coprime_iff_not_dvd.mpr hb'
  rw [D.mul (pow_pos hp.pos j) hb (hc.pow_left _), D.stable hb (hc.pow_left _).symm,
    mul_comm (p^i) n, D.stable (pow_pos hp.pos j) ((hp.coprime_iff_not_dvd.mpr hn).pow_left _)]

theorem below_lower {p n b : ℕ} (hp : p.Prime) (hn : ¬p ∣ n)
    (hb : 0 < b) (hb' : ¬p ∣ b) (k j : ℕ) (hj : j ≤ k) :
    D.below p n k (D.w (p^j*b)) = D.w (p^j*b) (p^(k+1)*n) := by
  induction k with
  | zero =>
    have hj0 : j = 0 := by omega
    rw [hj0,pow_zero,one_mul,D.stable hb ((hp.coprime_iff_not_dvd.mpr hb').pow_left _).symm]
    rfl
  | succ k ih =>
    rw [D.below_step]
    dsimp only
    rcases hj.eq_or_lt with rfl|hlt
    · rw [D.below_zero hp hn, D.shift_weight hp hn hb hb', D.shift_weight hp hn hb hb',
        D.tail hp (Nat.succ_pos k) dvd_rfl]
      have hd := D.diag (pow_pos hp.pos (k+1))
      rw [mul_zero,add_zero,← mul_assoc,div_mul_cancel₀ _ hd.ne']
    · rw [ih (by omega), D.shift_weight hp hn hb hb', D.shift_weight hp hn hb hb']
      have eq : D.w (p^j) (p^(k+1)) = D.w (p^j) (p^(k+1+1)) := by
        by_cases hj0 : j = 0
        · simp [hj0,D.one]
        · rw [D.tail hp (by omega : 0 < j) (pow_dvd_pow p (by omega)),
            D.tail hp (by omega : 0 < j) (pow_dvd_pow p (by omega))]
      rw [eq]
      ring

private theorem axis_row {p n b : ℕ} (hp : p.Prime) (hn : ¬p ∣ n)
    (hb : 0 < b) (hb' : ¬p ∣ b) (k j : ℕ) (hj : j ≤ k+1) :
    D.axis p k n (D.w (p^j*b)) =
      if j = k+1 then D.radius (p^(k+1)) * D.w b n else 0 := by
  rw [D.axis_apply]
  split_ifs with h
  · subst j
    rw [D.below_zero hp hn,sub_zero,D.shift_weight hp hn hb hb',D.radius_pow hp (Nat.succ_pos k)]
    ring
  · rw [D.below_lower hp hn hb hb' _ _ (by omega),sub_self,zero_div]

/-- A signed functional on the divisors of m, of total variation at most
one, supported on the entire box. It extracts a single scalar from any
finite sum of dictionary rows. -/
structure Extractor (m : ℕ) where
  L : Form
  tight : ∀ (f : ℕ → ℝ) (C : ℝ), (∀ n, n ∣ m → |f n| ≤ C) →
    |L f| ≤ C ∧ (|L f| = C → ∀ n, n ∣ m → |f n| = C)
  on_row : ∀ g, g ∣ m → L (D.w g) = if g = m then D.radius m else 0

variable {D} {m : ℕ}

theorem Extractor.congr (E : D.Extractor m) {f g : ℕ → ℝ}
    (h : ∀ n, n ∣ m → f n = g n) : E.L f = E.L g := by
  have hh := (E.tight (f-g) 0 (fun n hn => by simp [h n hn])).1
  rw [map_sub,abs_nonpos_iff,sub_eq_zero] at hh
  exact hh

theorem Extractor.delta (E : D.Extractor m) (g : ℕ) :
    E.L (D.w g) = if g = m then D.radius m else 0 := by
  by_cases hg : g ∣ m
  · exact E.on_row g hg
  have hne : g ≠ m := fun h => hg (h ▸ dvd_refl _)
  rw [if_neg hne,← map_zero E.L]
  exact E.congr fun _ hn => D.zero (fun hd => hg (hd.trans hn))

variable (D)

theorem extractor_exists (hm : 0 < m) : Nonempty (D.Extractor m) := by
  induction m using Nat.recOnPrimePow with
  | h0 => omega
  | h1 =>
    refine ⟨⟨ev 1,fun f C h => ⟨h 1 dvd_rfl,fun he n hn => ?_⟩,fun g hg => ?_⟩⟩
    · rwa [Nat.eq_one_of_dvd_one hn]
    · change D.w g 1 = _
      simp [Nat.eq_one_of_dvd_one hg,radius,D.one]
  | h a p e hp hpa he ih =>
    obtain _|k := e
    · omega
    have ha : 0 < a := Nat.pos_of_ne_zero fun h => hpa (h ▸ dvd_zero p)
    obtain ⟨E⟩ := ih ha
    let q := p^(k+1)
    have hq : 0 < q := pow_pos hp.pos _
    have hc : q.Coprime a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left _
    let A : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) := LinearMap.pi (D.axis p k)
    refine ⟨⟨E.L.comp A,?_,?_⟩⟩
    · intro f C h
      have ax (n : ℕ) (hn : n ∣ a) := D.axis_tight hp n k f C
        (fun i hi => h _ (mul_dvd_mul (pow_dvd_pow p hi) hn))
      have et := E.tight (A f) C (fun n hn => (ax n hn).1)
      refine ⟨et.1,fun eq n hn => ?_⟩
      obtain ⟨r,b,hr,hb,rfl⟩ := Nat.dvd_mul.mp hn
      obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hr
      exact (ax b hb).2 (et.2 eq b hb) j hj
    · intro g hg
      obtain ⟨r,b,hr,hb,rfl⟩ := Nat.dvd_mul.mp hg
      obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hr
      have hb' : ¬p ∣ b := fun hd => hpa (hd.trans hb)
      have bp := Nat.pos_of_dvd_of_pos hb ha
      change E.L (A (D.w (p^j*b))) = _
      have hx (n : ℕ) (hn : n ∣ a) : (A (D.w (p^j*b))) n =
          if j = k+1 then D.radius q * D.w b n else 0 :=
        D.axis_row hp (fun hd => hpa (hd.trans hn)) bp hb' k j hj
      by_cases hj' : j = k+1
      · subst j
        rw [E.congr (g := D.radius q • D.w b) (fun n hn => by rw [hx n hn, if_pos rfl]; rfl),
          map_smul, E.on_row b hb, smul_eq_mul, D.radius_mul hq ha hc]
        simp only [Nat.mul_right_inj (show p^(k+1) ≠ 0 from hq.ne')]
        split <;> simp
      · have hne : p^j*b ≠ p^(k+1)*a := fun h =>
          pow_not_dvd hp hb' (lt_of_le_of_ne hj hj') (h.symm ▸ dvd_mul_right _ _)
        rw [E.congr (g := 0) (fun n hn => by rw [hx n hn, if_neg hj']; rfl),
          map_zero,if_neg hne]

end
end Minimax.Dictionary
