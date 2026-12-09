import Application

/-! # The extrema of the first unread coefficient on each observation class

Only the prime at the next cost increase needs to change. At a composite
increase, the preceding row already detects divisibility by that index.
The resulting interval describes the convex hull of the possible values.
-/

namespace Minimax.Dictionary
open Finset Design
noncomputable section

variable (D : Dictionary) {s p e n j : ℕ}

private theorem same_dvd (hp : p.Prime) (he : 0 < e) (hm : s+1 = p^e)
    (ha : IsLeast (Missing (design s)) (s+1)) (h : ¬ (s+1).Prime)
    (hj : D.observe (design s) j = D.observe (design s) n) : s+1 ∣ j ↔ s+1 ∣ n := by
  have ht : 1 < e := by
    by_contra! h'
    rw [show e = 1 by omega, pow_one] at hm
    exact h (hm.symm ▸ hp)
  have hu := D.info_before ha (pow_pos hp.pos (e-1))
    (show p^(e-1) < s+1 by rw [hm]; exact Nat.pow_lt_pow_right hp.one_lt (by omega)) hj
  have hv := ((D.prime_eq_iff hp (show 0 < e-1 by omega) j n).mp hu).2
  rwa [Nat.sub_add_cancel he, ← hm] at hv

/-- Replace the p-part of an input without changing any of the scheduled
observations, keeping all p-divisibility tests settled below the jump. -/
private theorem change_part (hp : p.Prime) (he : 0 < e) (hm : s+1 = p^e)
    (hu : ¬ Seen (design s) p e)
    (hn : (s+1).Prime ∨ s+1 ∣ n) (k : ℕ) (hk : (s+1).Prime ∨ e ≤ k) :
    ∃ j, D.observe (design s) j = D.observe (design s) n ∧ D.w (s+1) j = D.w (p^e) (p^k) := by
  obtain ⟨t,ht,hper⟩ := D.observe_periodic (design s).finite_toSet (design_pos _)
  obtain ⟨a,v,hv,hav⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show n+t ≠ 0 by omega) p hp.ne_one
  refine ⟨p^k * v,D.observe_eq_iff.mpr ?_,?_⟩
  · intro d hd
    obtain ⟨⟨q,i⟩,hi,rfl⟩ := mem_image.mp (show d ∈ design s from hd)
    obtain ⟨hq,hqs,hpow⟩ := mem_slots.mp hi
    change D.w (q^(2*i+1)) _ = D.w (q^(2*i+1)) _
    by_cases hqp : q = p
    · subst q
      have hc : ¬ (s+1).Prime := by
        intro h
        have hdvd : p ∣ s+1 := hm.symm ▸ dvd_pow_self p he.ne'
        exact Nat.ne_of_lt (by omega : p < s+1) ((Nat.prime_dvd_prime_iff_eq hp h).mp hdvd)
      have hl : 2*i+1 < e := by
        have hlt : 2*i < e := lt_of_not_ge fun h => by
          have := Nat.pow_le_pow_right hp.pos h
          omega
        have hne : 2*i+1 ≠ e := by
          intro heq
          apply hu
          left
          rw [← heq]
          exact hd
        omega
      have hdvd := pow_dvd_pow p (show 2*i+1+1 ≤ e by omega)
      rw [D.tail hp (by omega : 0 < 2*i+1)
        (dvd_mul_of_dvd_left (hdvd.trans (pow_dvd_pow p (hk.resolve_left hc))) v),
        D.tail (n:=n) hp (by omega : 0 < 2*i+1) (hdvd.trans (hm ▸ (hn.resolve_left hc)))]
    · have hcop := (Nat.coprime_primes hq hp).mpr hqp
      have eq := D.observe_eq_iff.mp (hper n) _ hd
      change D.w (q^(2*i+1)) (n+t) = D.w (q^(2*i+1)) n at eq
      rw [hav, D.stable (pow_pos hq.pos _) ((hcop.pow_left _).pow_right _)] at eq
      rwa [D.stable (pow_pos hq.pos _) ((hcop.pow_left _).pow_right _)]
  · rw [hm, mul_comm, D.stable (pow_pos hp.pos _) ((hp.coprime_iff_not_dvd.mpr hv).pow_left _)]

/-- Both bounds hold for every member of the fiber and both are attained. -/
def Extrema {α : Type*} (W : ℕ → α) (f : ℕ → ℝ) (n : ℕ) (a b : ℝ) : Prop :=
  (∀ j, W j = W n → a ≤ f j ∧ f j ≤ b) ∧
    (∃ j, W j = W n ∧ f j = a) ∧ ∃ j, W j = W n ∧ f j = b

theorem unread_range (ha : IsLeast (Missing (design s)) (s+1)) (n : ℕ) :
    Extrema (D.observe (design s)) (D.w (s+1)) n
      (if (s+1).Prime then 0 else if s+1 ∣ n then D.w (s+1) 0 else 0)
      (if (s+1).Prime ∨ s+1 ∣ n then D.w (s+1) (s+1) else 0) := by
  obtain ⟨p,e,hp,he,hm,hu⟩ := ha.1
  have hdiv (j : ℕ) := D.same_dvd (j:=j) (n:=n) hp he hm ha
  by_cases hn : (s+1).Prime ∨ s+1 ∣ n
  · rw [if_pos hn]
    have hchange := D.change_part hp he hm hu hn
    obtain ⟨u,hob,heq⟩ := hchange e (Or.inr le_rfl)
    refine ⟨?_,?_,u,hob,by rwa [← hm] at heq⟩
    · intro j hj
      by_cases hd : s+1 ∣ j
      · have h := D.prime_range hp he (show p^e ∣ j from hm ▸ hd)
        have hb := (D.bounds hp he).1
        rw [← hm] at h hb
        refine ⟨?_,h.2⟩
        split
        · exact hb.le.trans h.1
        next hnp => rw [if_pos (hn.resolve_left hnp)]; exact h.1
      · have hpr : (s+1).Prime := by
          by_contra h
          exact hd ((hdiv j h hj).mpr (hn.resolve_left h))
        rw [if_pos hpr,D.zero hd]
        exact ⟨le_rfl,(D.diag (Nat.succ_pos s)).le⟩
    · by_cases hpr : (s+1).Prime
      · obtain ⟨u,ho,hw⟩ := hchange 0 (Or.inl hpr)
        refine ⟨u,ho,?_⟩
        rw [if_pos hpr,hw,pow_zero,D.zero (show ¬p^e ∣ 1 from
          fun h => (Nat.one_lt_pow he.ne' hp.one_lt).ne' (Nat.dvd_one.mp h))]
      · obtain ⟨u,ho,hw⟩ := hchange (e+1) (Or.inr (Nat.le_succ e))
        refine ⟨u,ho,?_⟩
        rw [if_neg hpr,if_pos (hn.resolve_left hpr),hw,D.tail hp he (dvd_refl _),← hm]
  · obtain ⟨hpr,hd⟩ := not_or.mp hn
    rw [if_neg hpr,if_neg hd,if_neg hn]
    exact ⟨fun j hj => by rw [D.zero (mt (hdiv j hpr hj).mp hd)]; exact ⟨le_rfl,le_rfl⟩,
      ⟨n,rfl,D.zero hd⟩,⟨n,rfl,D.zero hd⟩⟩
end
end Minimax.Dictionary

namespace Minimax.Dictionary.Extrema

variable {α : Type*} {W : ℕ → α} {f g : ℕ → ℝ} {n : ℕ} {a b c d : ℝ}

theorem affine (h : Extrema W f n a b) (hd : 0 ≤ d)
    (hg : ∀ j, W j = W n → g j = c + d * f j) :
    Extrema W g n (c + d*a) (c + d*b) := by
  obtain ⟨hbd,⟨i,hi,hfi⟩,j,hj,hfj⟩ := h
  refine ⟨fun k hk => ?_,⟨i,hi,by rw [hg _ hi,hfi]⟩,j,hj,by rw [hg _ hj,hfj]⟩
  rw [hg _ hk]
  exact ⟨add_le_add_left (mul_le_mul_of_nonneg_left (hbd k hk).1 hd) _,
    add_le_add_left (mul_le_mul_of_nonneg_left (hbd k hk).2 hd) _⟩

theorem bounds_iff (h : Extrema W f n a b) (v r : ℝ) :
    (∀ j, W j = W n → |v - f j| ≤ 2*r) ↔ v - a ≤ 2*r ∧ b - v ≤ 2*r := by
  obtain ⟨hbd,⟨i,hi,hfi⟩,j,hj,hfj⟩ := h
  constructor
  · intro H
    have h₁ := H i hi
    have h₂ := H j hj
    rw [hfi,abs_le] at h₁
    rw [hfj,abs_le] at h₂
    exact ⟨h₁.2,by linarith [h₂.1]⟩
  · rintro ⟨hl,hu⟩ k hk
    obtain ⟨h₁,h₂⟩ := hbd k hk
    rw [abs_le]
    constructor <;> linarith

theorem unique {j : ℕ} {a' b' : ℝ} (h : Extrema W f n a b) (k : Extrema W f j a' b')
    (hj : W n = W j) : a = a' ∧ b = b' := by
  obtain ⟨h₁,⟨l,hl,el⟩,u,hu,eu⟩ := h
  obtain ⟨h₂,⟨l',hl',el'⟩,u',hu',eu'⟩ := k
  subst a a' b b'
  exact ⟨le_antisymm (h₁ _ (hl'.trans hj.symm)).1 (h₂ _ (hl.trans hj)).1,
    le_antisymm (h₂ _ (hu.trans hj)).2 (h₁ _ (hu'.trans hj.symm)).2⟩

end Minimax.Dictionary.Extrema

namespace Minimax.Triangular
noncomputable section
open Design
variable {s : ℕ} {c : ℕ → ℕ → ℝ} {a : ℕ → ℝ}

theorem unread (h : Triangular Arithmetic.dict c a) (hc : cost s < cost (s+1))
    (ha : 0 < a s) (n : ℕ) :
    Dictionary.Extrema (Arithmetic.dict.observe (design s)) (c s) n
      (c s n - a s * Arithmetic.w (s+1) n +
        a s * (if (s+1).Prime then 0 else if s+1 ∣ n then 1 / ((s+1 : ℕ) : ℝ) else 0))
      (c s n - a s * Arithmetic.w (s+1) n +
        a s * (if (s+1).Prime ∨ s+1 ∣ n then 1 / ((s+1).totient : ℝ) else 0)) := by
  have hm := at_cut (Nat.succ_pos s) hc _ (card_design s).le (design_covers s)
  have hzero : Arithmetic.dict.w (s+1) 0 = 1 / ((s+1 : ℕ) : ℝ) := by
    change Arithmetic.w (s+1) 0 = _
    simp [Arithmetic.w]
  have hdiag : Arithmetic.dict.w (s+1) (s+1) = 1 / ((s+1).totient : ℝ) :=
    Arithmetic.w_diag (Nat.succ_pos s)
  rw [← hzero,← hdiag]
  apply (Arithmetic.dict.unread_range hm n).affine ha.le
  intro j hj
  have eq := h.step s j n (fun g hg hl => Arithmetic.dict.info_before hm hg (by omega) hj)
  change c s j = c s n - a s * Arithmetic.dict.w (s+1) n + a s * Arithmetic.dict.w (s+1) j
  linarith only [eq]
end
end Minimax.Triangular

namespace A002956.Joint
open Minimax Minimax.A002956Result
noncomputable section

/-- All contributions already determined by the lower rows. -/
def baseC (s n : ℕ) := Power.C Minimax.A002956Result.rows s n -
  diag s * Arithmetic.w (s+1) n

def lowerC (s n : ℕ) := baseC s n +
  diag s * (if (s+1).Prime then 0 else if s+1 ∣ n then 1 / ((s+1 : ℕ) : ℝ) else 0)

def upperC (s n : ℕ) := baseC s n +
  diag s * (if (s+1).Prime ∨ s+1 ∣ n then 1 / ((s+1).totient : ℝ) else 0)

theorem unread_endpoints {s : ℕ} (hc : Design.cost s < Design.cost (s+1)) (n : ℕ) :
    Dictionary.Extrema (Arithmetic.dict.observe (Design.design s))
      (Power.C Minimax.A002956Result.rows s) n (lowerC s n) (upperC s n) :=
  triangular.unread hc (diag_pos s) n

theorem unread_iff {s n : ℕ} (hc : Design.cost s < Design.cost (s+1)) (v r : ℝ) :
    (∀ j, Arithmetic.dict.observe (Design.design s) j = Arithmetic.dict.observe (Design.design s) n →
      |v - Power.C Minimax.A002956Result.rows s j| ≤ 2*r) ↔
      v - lowerC s n ≤ 2*r ∧ upperC s n - v ≤ 2*r :=
  (unread_endpoints hc n).bounds_iff v r

theorem lowerC_same {s n j : ℕ} (hc : Design.cost s < Design.cost (s+1))
    (h : Arithmetic.dict.observe (Design.design s) n = Arithmetic.dict.observe (Design.design s) j) :
    lowerC s n = lowerC s j :=
  ((unread_endpoints hc n).unique (unread_endpoints hc j) h).1

theorem upperC_same {s n j : ℕ} (hc : Design.cost s < Design.cost (s+1))
    (h : Arithmetic.dict.observe (Design.design s) n = Arithmetic.dict.observe (Design.design s) j) :
    upperC s n = upperC s j :=
  ((unread_endpoints hc n).unique (unread_endpoints hc j) h).2

theorem unread_width (s n : ℕ) :
    upperC s n - lowerC s n =
      if (s+1).Prime ∨ s+1 ∣ n then 2 * sharp (s+1) else 0 := by
  rw [upperC,lowerC,sharp,Nat.add_sub_cancel]
  by_cases hp : (s+1).Prime
  · simp only [hp,true_or,if_true]
    ring
  by_cases hd : s+1 ∣ n
  · simp only [hp,hd,false_or,if_false,if_true]
    ring
  simp [hp,hd]

end
end A002956.Joint
