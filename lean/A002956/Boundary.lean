import A002956.Fourier

namespace A002956.Fourier
open Finset
noncomputable section
variable {n d m : ℕ} [NeZero n]

def jump (B : Finset (ZMod n)) (x y : ZMod n) : ℕ :=
  if y∈B ∧ y+x∉B then 1 else 0

def delta (B : Finset (ZMod n)) (x : ZMod n) := ∑ y, jump B x y

theorem subadd (B : Finset (ZMod n)) (x z : ZMod n) :
    delta B (x+z) ≤ delta B x + delta B z := by
  have h : ∑ y, jump B z (y+x) = delta B z := Equiv.sum_comp (Equiv.addRight x) (jump B z)
  rw [← h,delta,delta,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  unfold jump
  rw [← add_assoc]
  by_cases h : y+x∈B <;> simp [h] <;> split_ifs <;> simp_all

theorem average (B : Finset (ZMod n)) :
    ∑ x, delta B x = B.card * (n-B.card) := by
  unfold delta
  rw [sum_comm]
  have h (y : ZMod n) : ∑ x, jump B x y = if y ∈ B then n-B.card else 0 := by
    by_cases hy : y∈B
    · rw [if_pos hy]
      simp only [jump,hy,true_and]
      rw [show (∑ x : ZMod n, if y+x∉B then 1 else 0 : ℕ) =
        ∑ x : ZMod n, if x∉B then 1 else 0 from
          Equiv.sum_comp (Equiv.addLeft y) (fun x => if x∉B then (1:ℕ) else 0)]
      rw [← sum_filter,show univ.filter (fun x => x∉B) = Bᶜ by ext; simp]
      simp [card_compl,ZMod.card]
    · simp [jump,hy]
  simp_rw [h]
  simp [← sum_filter]

theorem delta_sum {ι : Type} (B : Finset (ZMod n)) (s : Finset ι) (f : ι → ZMod n) :
    delta B (∑ i ∈ s, f i) ≤ ∑ i ∈ s, delta B (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [delta,jump]
  | @insert i s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (subadd _ _ _).trans (Nat.add_le_add_left ih _)

theorem delta_smul (B : Finset (ZMod n)) (x : ZMod n) (a : ℕ) :
    delta B (a • x) ≤ a * delta B x := by
  simpa using delta_sum B (range a) (fun _ => x)

def Narrow (Y : Finset (ZMod n)) (m d : ℕ) : Prop :=
  ∃ u : ZMod n, u≠0 ∧ ∀ y ∈ Y, ∃ w : ℤ, (w : ZMod n)=y*u ∧ (m:ℤ)*|w| ≤ (d:ℤ)*n

theorem big_jump (Y B : Finset (ZMod n)) (hm : 0<m) (hd : n<2^d)
    (h : ¬Narrow Y m d) (hb : 0<B.card) (hs : B.card<n) :
    ∃ x ∈ Y, B.card*(n-B.card) ≤ n*(d*d*m)*delta B x := by
  classical
  by_contra! no
  apply h
  apply compress Y hm hd
  intro D hD hc
  let L := D.sup (delta B)
  have small : n*(d*d*m)*L < B.card*(n-B.card) := by
    by_cases he : D.Nonempty
    · obtain ⟨i,hi,hi'⟩ := exists_mem_eq_sup D he (delta B)
      unfold L
      rw [hi']
      exact no i (hD hi)
    · simp [L,not_nonempty_iff_eq_empty.mp he,hb,tsub_pos_of_lt hs]
  have large : ∃ t, d*d*m*L < delta B t := by
    by_contra! he
    have hh := sum_le_sum (s:=univ) (fun t _ => he t)
    rw [average,sum_const,card_univ,ZMod.card,smul_eq_mul] at hh
    exact (not_lt_of_ge hh) (by convert small using 1; ring)
  obtain ⟨t,ht⟩ := large
  refine ⟨t,?_⟩
  intro v hv
  apply (not_le_of_gt ht)
  rw [← hv]
  apply (delta_sum B _ _).trans
  calc
    _ ≤ ∑ _l : Fin d, ∑ _j : ↥D, m*L := by
      apply sum_le_sum
      intro l _
      apply (delta_sum B _ _).trans
      apply sum_le_sum
      intro j _
      exact (delta_smul B _ _).trans (Nat.mul_le_mul (v l j).isLt.le (le_sup j.property))
    _ = d*(D.card*(m*L)) := by simp
    _ ≤ _ := by
      rw [← mul_assoc,← mul_assoc]
      gcongr

variable {ι : Type} [DecidableEq ι]
def sums (f : ι → ZMod n) (P : Finset ι) := P.powerset.image fun s => ∑ i ∈ s, f i

theorem extend (f : ι → ZMod n) (P : Finset ι) (j : ι) (hj : j∉P) :
    (sums f P).card + delta (sums f P) (f j) ≤ (sums f (insert j P)).card := by
  let B := sums f P
  let U := univ.filter (fun y => y ∈ B ∧ y+f j∉B)
  let F (y : ZMod n) := y+f j
  have hd : Disjoint B (U.image F) := by
    rw [disjoint_left]
    rintro z hz hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp hy).2.2 hz
  have hsub : B ∪ U.image F ⊆ sums f (insert j P) := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨s,mem_powerset.mpr ((mem_powerset.mp hs).trans (subset_insert _ _)),rfl⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨s,hs,rfl⟩ := mem_image.mp (mem_filter.mp hy).2.1
      have sp := mem_powerset.mp hs
      refine mem_image.mpr ⟨insert j s,mem_powerset.mpr (insert_subset_insert j sp),?_⟩
      rw [sum_insert (fun h => hj (sp h)),add_comm]
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd,card_image_of_injective _ (show Function.Injective F from
    fun _ _ e => add_right_cancel e)] at h
  have he : delta B (f j) = U.card := by simp [delta,jump,U,← sum_filter]
  exact (Nat.add_le_add_left he.le _).trans h

end
end A002956.Fourier
