import Multipliers

/-! # Contractive deletion is the zero-one case of divisor mixtures.

For a unital zero-one symbol any point of positive mass in a local
mixture simultaneously realizes every divisibility test in that box. -/

namespace Minimax.Dictionary
open Finset
open scoped Classical
noncomputable section

variable (D : Dictionary) {S : Finset ℕ}

def Selects (S : Finset ℕ) (P : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)) : Prop :=
  ∀ d, 0 < d → P (D.w d) = if d ∈ S then D.w d else 0

def Contractive (P : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)) : Prop :=
  ∀ (f : ℕ → ℝ) (C : ℝ), (∀ n, |f n| ≤ C) → ∀ n, |P f n| ≤ C

theorem principal_of_closed (h0 : 0 ∉ S) (h1 : 1 ∈ S)
    (down : ∀ a ∈ S, ∀ d, d ∣ a → d ∈ S)
    (prod : ∀ a ∈ S, ∀ b ∈ S, Nat.Coprime a b → a*b ∈ S) :
    ∃ m : ℕ, 0 < m ∧ S = m.divisors := by
  have hne : S.Nonempty := ⟨1,h1⟩
  let m := S.max' hne
  have hm : m ∈ S := S.max'_mem hne
  have hm' : 0 < m := Nat.pos_of_ne_zero fun h => h0 (h ▸ hm)
  refine ⟨m, hm', ?_⟩
  ext a
  rw [Nat.mem_divisors, and_iff_left hm'.ne']
  refine ⟨fun ha => ?_,down m hm a⟩
  induction a using Nat.recOnPosPrimePosCoprime with
  | h0 => exact (h0 ha).elim
  | h1 => exact one_dvd _
  | hp p e hp he =>
    obtain ⟨k,b,hpb,hb⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm'.ne' p hp.ne_one
    have hb' : b ∣ m := by rw [hb]; exact dvd_mul_left _ _
    have hb0 := Nat.pos_of_dvd_of_pos hb' hm'
    have hq := prod _ ha b (down m hm b hb') ((hp.coprime_iff_not_dvd.mpr hpb).pow_left e)
    have hle : p^e*b ≤ m := S.le_max' _ hq
    rw [hb] at hle ⊢
    have hpow := Nat.le_of_mul_le_mul_right hle hb0
    exact dvd_mul_of_dvd_left (pow_dvd_pow p ((pow_le_pow_iff_right₀ hp.one_lt).mp hpow)) _
  | h a b _ _ hc ih jh =>
    exact hc.mul_dvd_of_dvd_of_dvd (ih (down _ ha a (dvd_mul_right _ _)))
      (jh (down _ ha b (dvd_mul_left _ _)))

/-- Every finite sum obeys the same uniform bound after deleting rows outside S. -/
def ContractiveDeletion (S : Set ℕ) : Prop :=
  ∀ (t : Finset ℕ), 0 ∉ t → ∀ (v : ℕ → ℝ) (C : ℝ),
    (∀ n, |∑ d ∈ t, v d * D.w d n| ≤ C) →
    ∀ n, |∑ d ∈ t.filter (· ∈ S), v d * D.w d n| ≤ C

/-- A potentially infinite divisor box, expressed without supernatural numbers. -/
def DivisorClosed (S : Set ℕ) : Prop :=
  (∀ a ∈ S, ∀ d, d ∣ a → d ∈ S) ∧
  (∀ a ∈ S, ∀ b ∈ S, Nat.Coprime a b → a*b ∈ S)


section
variable {S : Set ℕ}

private theorem local_mask (h1 : 1 ∈ S) (h : Mixture (fun d => if d ∈ S then 1 else 0))
    (m : ℕ) (hm : 0 < m) : ∃ r : ℕ, ∀ d : ℕ, d ∣ m → (d ∈ S ↔ d ∣ r) := by
  obtain ⟨μ,hμ,hv⟩ := h m hm
  have hone : ∑ j ∈ m.divisors, μ j = 1 := by simpa [h1] using hv 1 (one_dvd _)
  obtain ⟨r,hr,hp⟩ := exists_ne_zero_of_sum_ne_zero (hone.trans_ne one_ne_zero)
  refine ⟨r,fun d hd => ?_⟩
  have hs := hv d hd
  dsimp only at hs
  split_ifs at hs with he
  · have hh := (sum_eq_sum_iff_of_le (s := m.divisors)
      (f := fun j => if d ∣ j then μ j else 0) (g := μ) (fun j hj => by
        dsimp only; split <;> simp [hμ j (Nat.mem_divisors.mp hj).1])).mp (hs.trans hone.symm) r hr
    exact iff_of_true he (by_contra fun hn => hp (by rw [if_neg hn] at hh; exact hh.symm))
  · have hh := (sum_eq_zero_iff_of_nonneg (s := m.divisors)
      (f := fun j => if d ∣ j then μ j else 0) (fun j hj => by
        dsimp only; split <;> simp [hμ j (Nat.mem_divisors.mp hj).1])).mp hs r hr
    exact iff_of_false he fun h' => hp (by rwa [if_pos h'] at hh)

theorem contractive_deletion_iff
    (h0 : 0 ∉ S) (h1 : 1 ∈ S) :
    D.ContractiveDeletion S ↔ DivisorClosed S := by
  let u := fun d => if d ∈ S then (1:ℝ) else 0
  have h : D.ContractiveDeletion S ↔ Mixture u := by
    rw [← D.contractive_multiplier_iff (u := u) (by simp [u,h1])]
    simp only [ContractiveDeletion, ContractiveMultiplier, u, sum_filter, ite_mul, one_mul, zero_mul]
  rw [h]
  constructor
  · intro hi
    have rep := local_mask h1 hi
    have pos (a : ℕ) (ha : a ∈ S) : 0 < a := Nat.pos_of_ne_zero fun h => h0 (h ▸ ha)
    constructor
    · intro a ha d hd
      obtain ⟨r,hr⟩ := rep a (pos a ha)
      exact (hr d hd).mpr (dvd_trans hd ((hr a dvd_rfl).mp ha))
    · intro a ha b hb hab
      obtain ⟨r,hr⟩ := rep (a*b) (Nat.mul_pos (pos a ha) (pos b hb))
      exact (hr _ dvd_rfl).mpr (hab.mul_dvd_of_dvd_of_dvd
        ((hr a (dvd_mul_right _ _)).mp ha) ((hr b (dvd_mul_left _ _)).mp hb))
  · rintro ⟨down,prod⟩ m hm
    let t := m.divisors.filter (· ∈ S)
    have mem (d : ℕ) : d ∈ t ↔ d ∣ m ∧ d ∈ S := by simp [t,Nat.mem_divisors,hm.ne']
    obtain ⟨r,hr,he⟩ := principal_of_closed (S := t) (by simp [t,h0])
      ((mem _).mpr ⟨one_dvd _,h1⟩) (fun a ha d hd => (mem d).mpr
        ⟨dvd_trans hd ((mem a).mp ha).1,down a ((mem a).mp ha).2 d hd⟩)
      (fun a ha b hb hc => (mem _).mpr ⟨hc.mul_dvd_of_dvd_of_dvd
        ((mem _).mp ha).1 ((mem _).mp hb).1,prod _ ((mem _).mp ha).2 _ ((mem _).mp hb).2 hc⟩)
    have hrm : r ∈ m.divisors := (mem_filter.mp
      (show r ∈ t by rw [he]; exact Nat.mem_divisors_self _ hr.ne')).1
    refine ⟨fun j => if j = r then 1 else 0,fun j _ => by dsimp only; split <;> norm_num,fun d hd => ?_⟩
    have hh := mem d
    rw [he,Nat.mem_divisors,and_iff_left hr.ne',and_iff_right hd] at hh
    rw [sum_eq_single_of_mem _ hrm (fun j _ hj => by simp [hj])]
    simp [u,hh]

end

theorem contractive_selector_iff
    (h0 : 0 ∉ S) (h1 : 1 ∈ S) :
    (∃ P, D.Selects S P ∧ Contractive P) ↔ ∃ m : ℕ, 0 < m ∧ S = m.divisors := by
  constructor
  · rintro ⟨P,hs,hc⟩
    have h : D.ContractiveDeletion S := by
      intro t ht v C hv n
      have hh := hc (∑ d ∈ t, v d • D.w d) C (by simpa [Finset.sum_apply] using hv) n
      rw [map_sum,Finset.sum_apply] at hh
      rw [sum_filter]
      convert hh using 2
      apply sum_congr rfl
      intro d hd
      have hp : 0 < d := Nat.pos_of_ne_zero fun e => ht (e ▸ hd)
      simp [map_smul,hs d hp,ite_apply]
    obtain ⟨down,prod⟩ := (D.contractive_deletion_iff h0 h1).mp h
    exact principal_of_closed h0 h1 down prod
  · rintro ⟨m,hm,rfl⟩
    exact ⟨D.project m,fun d _ => by simp [D.project_row hm,Nat.mem_divisors,hm.ne'],
      fun f C h n => D.project_bound hm n f C fun d _ => h d⟩

end
end Minimax.Dictionary
