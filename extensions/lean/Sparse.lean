import ArithmeticInfo
import Budget
import Mathlib.Tactic.Choose

/-! # Sparse prime-power recovery as a packing problem

A vertex (p,e) denotes the divisibility test p^e ∣ n. The reading p^e covers
that vertex and its successor. The first uncovered vertex rule constructs
both an optimal list of readings and a matching lower-bound certificate.
-/

namespace Minimax.Sparse
open Finset Dictionary

abbrev Levels := Finset (ℕ × ℕ)
def Valid (T : Levels) := ∀ p e, (p,e) ∈ T → p.Prime ∧ 0 < e
def Packed (T : Levels) := ∀ p e, (p,e) ∈ T → (p,e+1) ∉ T

def Tests (D : Dictionary) (T : Levels) (S : Set ℕ) :=
  ∀ p e, (p,e) ∈ T → ∀ x y, D.observe S x = D.observe S y → (p^e ∣ x ↔ p^e ∣ y)

def Rows (D : Dictionary) (T : Levels) (S : Set ℕ) :=
  ∀ p e, (p,e) ∈ T → ∀ x y, D.observe S x = D.observe S y → D.w (p^e) x = D.w (p^e) y

def levels (R : Levels) : Levels := R ∪ R.image (fun z => (z.1,z.2+1))

variable {T P R : Levels} {D : Dictionary} {S : Set ℕ} {p e : ℕ}

theorem known_iff (D : Dictionary) (hp : p.Prime) (he : 0 < e) :
    Known S p e ↔ ∀ x y, D.observe S x = D.observe S y → (p^e ∣ x ↔ p^e ∣ y) := by
  refine ⟨fun h _ _ => D.known_dvd hp he h, fun h => ?_⟩
  by_contra hn
  have hd := (h _ _ (D.crossing hp he hn)).mp (dvd_refl _)
  have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd
  omega

theorem rows_iff (hR : Valid R) : Rows D R S ↔ Tests D (levels R) S := by
  constructor
  · intro h p e hpe x y heq
    rcases mem_union.mp hpe with h₁|h₂
    · exact ((D.prime_eq_iff (hR p e h₁).1 (hR p e h₁).2 x y).mp (h p e h₁ x y heq)).1
    obtain ⟨⟨q,j⟩,hj,eq⟩ := mem_image.mp h₂
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ((D.prime_eq_iff (hR q j hj).1 (hR q j hj).2 x y).mp (h q j hj x y heq)).2
  · intro h p e hpe x y heq
    refine (D.prime_eq_iff (hR p e hpe).1 (hR p e hpe).2 x y).mpr
      ⟨h p e (mem_union_left _ hpe) x y heq,h p (e+1) ?_ x y heq⟩
    exact mem_union_right _ (mem_image.mpr ⟨(p,e),hpe,rfl⟩)

/-- Run left to right on each prime chain, choosing a marked level
exactly when the preceding level was not chosen. -/
def takeLevel (T : Levels) (p : ℕ) : ℕ → Bool
  | 0 => false
  | j+1 => decide ((p,j+1) ∈ T) && !takeLevel T p j

def greedy (T : Levels) : Levels := T.filter fun z => takeLevel T z.1 z.2
def queries (T : Levels) : Finset ℕ := (greedy T).image fun z => z.1^z.2

theorem greedy_sub (T : Levels) : greedy T ⊆ T := filter_subset _ _

theorem step : (p,e+1) ∈ greedy T ↔ (p,e+1) ∈ T ∧ (p,e) ∉ greedy T := by
  have h : (p,e) ∈ greedy T ↔ takeLevel T p e = true := by
    cases e <;> simp [greedy,takeLevel,and_self_left]
  rw [h]
  simp [greedy,takeLevel,and_self_left]

theorem packed (T : Levels) : Packed (greedy T) :=
  fun _ _ h he => (step.mp he).2 h

theorem sufficient (D : Dictionary) (ht : Valid T) : Tests D T (queries T) := by
  intro p e h
  obtain ⟨hp,he⟩ := ht p e h
  apply (known_iff D hp he).mp
  obtain _|j := e
  · omega
  by_cases hj : (p,j) ∈ greedy T
  · exact Or.inr ⟨Nat.succ_lt_succ (ht p j (greedy_sub T hj)).2,mem_image.mpr ⟨(p,j),hj,rfl⟩⟩
  exact Or.inl (mem_image.mpr ⟨(p,j+1),step.mpr ⟨h,hj⟩,rfl⟩)

/-- Any separated subset certifies a lower bound against arbitrary readings. -/
theorem lower (ht : Valid T) (hP : P ⊆ T) (hp : Packed P)
    {V : Finset ℕ} (hv : Tests D T V) : P.card ≤ V.card := by
  have spec : ∀ p e, (p,e) ∈ P → ∃ i, p^(i+1) ∈ V ∧ (e=i+1 ∨ e=i+2) := by
    intro p e h
    obtain ⟨hp',he⟩ := ht p e (hP h)
    rcases (known_iff D hp' he).mpr (hv p e (hP h)) with hh|⟨hj,hh⟩
    · exact ⟨e-1,by rwa [Nat.sub_add_cancel he],Or.inl (by omega)⟩
    · exact ⟨e-2,by rwa [show e-2+1=e-1 by omega],Or.inr (by omega)⟩
  choose! i hi he using spec
  refine card_le_card_of_injOn (fun z => z.1^(i z.1 z.2+1)) (fun z hz => hi z.1 z.2 hz) ?_
  rintro ⟨p,e⟩ h ⟨q,j⟩ h' eq
  obtain ⟨rfl,hh⟩ := Nat.Prime.pow_inj (ht p e (hP h)).1 (ht q j (hP h')).1 eq
  change i p e = i p j at hh
  have hf := he p e h
  have hg := he p j h'
  have h₁ : j ≠ e+1 := fun e => hp p _ h (e ▸ h')
  have h₂ : e ≠ j+1 := fun e => hp p _ h' (e ▸ h)
  exact Prod.ext rfl (show e = j by omega)

theorem minmax (D : Dictionary) (ht : Valid T) :
    Tests D T (queries T) ∧ (queries T).card = (greedy T).card ∧
    IsLeast {k | ∃ V : Finset ℕ, 0 ∉ V ∧ Tests D T V ∧ V.card = k} (greedy T).card ∧
    IsGreatest {k | ∃ P ⊆ T, Packed P ∧ P.card = k} (greedy T).card := by
  have hu := sufficient D ht
  have hc := le_antisymm card_image_le (lower ht (greedy_sub T) (packed T) hu)
  have hz : 0 ∉ queries T := by
    intro h
    obtain ⟨⟨p,e⟩,hp,hq⟩ := mem_image.mp h
    exact pow_ne_zero e (ht p e (greedy_sub T hp)).1.ne_zero hq
  refine ⟨hu,hc,⟨⟨_,hz,hu,hc⟩,?_⟩,⟨⟨_,greedy_sub T,packed T,rfl⟩,?_⟩⟩
  · rintro _ ⟨V,_,hv,rfl⟩
    exact lower ht (greedy_sub T) (packed T) hv
  · rintro _ ⟨P,hP,hp,rfl⟩
    exact (lower ht hP hp hu).trans hc.le

theorem rows_minmax (D : Dictionary) (hr : Valid R) :
    Rows D R (queries (levels R)) ∧
    IsLeast {k | ∃ V : Finset ℕ, 0 ∉ V ∧ Rows D R V ∧ V.card = k} (greedy (levels R)).card ∧
    IsGreatest {k | ∃ P ⊆ levels R, Packed P ∧ P.card = k} (greedy (levels R)).card := by
  have ht : Valid (levels R) := by
    intro p e h
    rcases mem_union.mp h with h|h
    · exact hr p e h
    obtain ⟨⟨q,j⟩,hj,eq⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨(hr q j hj).1,Nat.succ_pos _⟩
  simp only [rows_iff hr]
  exact ⟨(minmax D ht).1,(minmax D ht).2.2⟩

/-- A marked run beginning just after a gap contributes precisely the even offsets. -/
theorem run {a i : ℕ} (hgap : (p,a) ∉ greedy T)
    (h : ∀ j ≤ i, (p,a+j+1) ∈ T) : (p,a+i+1) ∈ greedy T ↔ i % 2 = 0 := by
  induction i with
  | zero => simp [step,h 0 le_rfl,hgap]
  | succ i ih =>
    rw [step, and_iff_right (h _ le_rfl), ← Nat.add_assoc, ih (fun j hj => h j (by omega))]
    omega

theorem run_card {a r : ℕ} (hgap : (p,a) ∉ greedy T)
    (h : ∀ j < r, (p,a+j+1) ∈ T) :
    ((range r).filter fun i => (p,a+i+1) ∈ greedy T).card = (r+1)/2 := by
  have eq : ((range r).filter fun i => (p,a+i+1) ∈ greedy T) =
      (range ((r+1)/2)).image (fun k => 2*k) := by
    ext i
    simp only [mem_filter,mem_image,mem_range]
    constructor
    · rintro ⟨hi,hg⟩
      have := (run (i:=i) hgap (fun j hj => h j (by omega))).mp hg
      exact ⟨i/2,by omega,by omega⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨by omega,(run hgap (fun j hj => h j (by omega))).mpr (by omega)⟩
  rw [eq,card_image_of_injective _ (fun _ _ he => by omega),card_range]

open Design in
/-- For a prefix of row targets, the greedy optimum is the nested odd-power design. -/
theorem queries_prefix {N : ℕ} (hr : ∀ p e, (p,e) ∈ R ↔ p.Prime ∧ 0 < e ∧ p^e ≤ N) :
    queries (levels R) = design N := by
  have hl (p e : ℕ) : (p,e+1) ∈ levels R ↔ p.Prime ∧ p ≤ N ∧ p^e ≤ N := by
    simp only [levels,mem_union,mem_image,Prod.exists,Prod.mk.injEq,Nat.succ.injEq,
      exists_eq_right_right,exists_eq_right,hr]
    constructor
    · rintro (⟨hp,he,hn⟩|⟨hp,he,hn⟩)
      · exact ⟨hp,(Nat.le_self_pow he.ne' p).trans hn,(Nat.pow_le_pow_right hp.pos (by omega)).trans hn⟩
      exact ⟨hp,(Nat.le_self_pow he.ne' p).trans hn,hn⟩
    · rintro ⟨hp,hpN,he⟩
      by_cases hz : e = 0
      · exact Or.inl ⟨hp,Nat.succ_pos _,by simpa [hz] using hpN⟩
      exact Or.inr ⟨hp,Nat.pos_of_ne_zero hz,he⟩
  have odd (p e : ℕ) (h : (p,e+1) ∈ levels R) : (p,e+1) ∈ greedy (levels R) ↔ e%2 = 0 := by
    obtain ⟨hp,hpN,heN⟩ := (hl p e).mp h
    have hrun (j : ℕ) (hj : j ≤ e) : (p,0+j+1) ∈ levels R := by
      exact (hl p _).mpr ⟨hp,hpN,(Nat.pow_le_pow_right hp.pos (by omega)).trans heN⟩
    simpa only [zero_add] using run (T := levels R) (p:=p) (a:=0)
      (by simp [greedy,takeLevel]) hrun
  apply Subset.antisymm
  · apply image_subset_iff.mpr
    rintro ⟨p,_|e⟩ hg
    · simp [greedy,takeLevel] at hg
    have h := greedy_sub _ hg
    have he := (odd p e h).mp hg
    rw [hl] at h
    refine mem_image.mpr ⟨(p,e/2),mem_slots.mpr ?_,?_⟩
    · rwa [show 2*(e/2) = e by omega]
    · simp only [ask, show 2*(e/2) = e by omega]
  · apply image_subset_iff.mpr
    rintro ⟨p,k⟩ hk
    have h := (hl p _).mpr (mem_slots.mp hk)
    exact mem_image.mpr ⟨(p,2*k+1),(odd p _ h).mpr (by omega),rfl⟩

end Minimax.Sparse
