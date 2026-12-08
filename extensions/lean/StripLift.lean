import PopularPairs

/-! # One quotient suffices for the strip

A positive vector w of height d wraps the cylinder into a finite group of
order dh. All points in the first d levels are distinct modulo w. A set of
representatives of bounded height fills a strip on adding successive copies
of w. The representative hypothesis is separate from this lifting step. -/

namespace A002956.PopularPairs
open Finset
variable {h : ℕ} [NeZero h]

abbrev Cylinder (h : ℕ) := ℤ × ZMod h
abbrev wrap (w : Cylinder h) := QuotientAddGroup.mk' (AddSubgroup.zmultiples w)

def box (h : ℕ) [NeZero h] (d : ℤ) : Finset (Cylinder h) :=
  Icc 1 d ×ˢ univ

theorem levels {w : Cylinder h} (hw : 0 < w.1) :
    Set.InjOn (wrap w) (box h w.1 : Set (Cylinder h)) := by
  intro x hx y hy he
  obtain ⟨x₁,x₂⟩ := mem_Icc.mp (mem_product.mp hx).1
  obtain ⟨y₁,y₂⟩ := mem_Icc.mp (mem_product.mp hy).1
  obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp
    ((QuotientAddGroup.eq_iff_sub_mem (N:=AddSubgroup.zmultiples w) (x:=x) (y:=y)).mp he)
  have hd : j * w.1 = x.1 - y.1 := by
    simpa using congrArg Prod.fst hj
  have hz : j = 0 := by
    rcases lt_trichotomy j 0 with hneg|hz|hpos
    · have hle : j ≤ -1 := by omega
      nlinarith
    · exact hz
    · have hge : 1 ≤ j := by omega
      nlinarith
  rw [hz, zero_smul] at hj
  exact sub_eq_zero.mp hj.symm

theorem wrap_card {w : Cylinder h} (hw : 0 < w.1) :
    Nat.card (Cylinder h ⧸ AddSubgroup.zmultiples w) = w.1.toNat * h := by
  let f := fun x : ↥(box h w.1) => wrap w x.val
  have hi : Function.Injective f :=
    fun x y he => Subtype.ext (levels hw x.property y.property he)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples w) y
    let j := (x.1-1) / w.1
    have hb : x - j • w ∈ box h w.1 := by
      have hmod : (x - j • w).1 = (x.1 - 1) % w.1 + 1 := by
        simp [j, Int.emod_def]
        ring
      apply mem_product.mpr
      refine ⟨mem_Icc.mpr ?_, mem_univ _⟩
      rw [hmod]
      have := Int.emod_nonneg (x.1-1) hw.ne'
      have := Int.emod_lt_of_pos (x.1-1) hw
      omega
    refine ⟨⟨_,hb⟩, Eq.symm ?_⟩
    apply (QuotientAddGroup.eq_iff_sub_mem (N:=AddSubgroup.zmultiples w) (x:=x)
      (y:=x-j • w)).mpr
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨j,by abel⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩), Nat.card_eq_fintype_card,
      Fintype.card_coe,box,card_product,Int.card_Icc,card_univ,ZMod.card]
  simp

/-- A large set of robust sums and a single period preserving all of them. -/
theorem popular_wrap {L : ℕ} {A : Finset (Cylinder h)} (hs : 4 ≤ A.card)
    (hbox : ∀ x ∈ A, 1 ≤ x.1 ∧ x.1 ≤ (L : ℤ)) :
    ∃ P : Finset (Cylinder h), ∃ w ∈ P,
      0 < w.1 ∧ w.1 ≤ 2 * L ∧ A.card ≤ 2 * P.card ∧
      Set.InjOn (wrap w) (P : Set (Cylinder h)) ∧
      (∀ z ∈ P, ∀ E : Finset (Cylinder h), 16 * h * L * E.card ≤ A.card * A.card →
        ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x ∉ E ∧ y ∉ E ∧ x + y = z) := by
  obtain ⟨P,hP,hr⟩ := cylinder hs hbox
  obtain ⟨w,hw,hmax⟩ := P.exists_max_image Prod.fst (card_pos.mp (by omega))
  have sides : ∀ z ∈ P, 1 ≤ z.1 ∧ z.1 ≤ 2 * L := by
    intro z hz
    obtain ⟨x,hx,y,hy,_,_,_,rfl⟩ := hr z hz ∅ (by simp)
    have := hbox x hx
    have := hbox y hy
    simp only [Prod.fst_add]
    omega
  have hw' : 0 < w.1 := (sides w hw).1
  refine ⟨P,w,hw,hw',(sides w hw).2,hP,(levels hw').mono ?_,hr⟩
  intro z hz
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨(sides z hz).1,hmax z hz⟩,mem_univ _⟩

omit [NeZero h] in
/-- First coordinates between M and kd−M can be filled from representatives
of magnitude ≤M using at most k extra pairs summing to w. -/
theorem lift_strip {w : Cylinder h} (hw : 0 < w.1)
    {R Γ : Set (Cylinder h)} {M : ℤ} {k : ℕ}
    (hrep : ∀ y ∈ Γ, ∃ x ∈ R, wrap w y = wrap w x ∧ |x.1| ≤ M)
    {y : Cylinder h} (hy : y ∈ Γ) (hl : M ≤ y.1) (hr : y.1 ≤ k * w.1 - M) :
    ∃ x ∈ R, ∃ i : ℕ, i ≤ k ∧ y = x + i • w := by
  obtain ⟨x,hx,he,hb⟩ := hrep y hy
  obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp
    ((QuotientAddGroup.eq_iff_sub_mem (N:=AddSubgroup.zmultiples w) (x:=y) (y:=x)).mp he)
  have hd : j * w.1 = y.1 - x.1 := by
    simpa using congrArg Prod.fst hj
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  have hlo : 0 ≤ j := nonneg_of_mul_nonneg_left (by omega) hw
  have hhi : j ≤ k := le_of_mul_le_mul_right (by omega) hw
  refine ⟨x,hx,j.toNat,by omega,?_⟩
  rw [← natCast_zsmul, Int.toNat_of_nonneg hlo, hj]
  abel

end A002956.PopularPairs
