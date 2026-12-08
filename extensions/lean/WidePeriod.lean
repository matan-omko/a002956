import WideRegular

/-! Recover the quotient from dense types with a macroscopic cap.
The image of every kernel element is a difference of bounded weights.
A nonzero subgroup cannot fit inside the resulting short arc. -/
namespace A002956.Wide
noncomputable section
open Records Finset CoreTypes
variable {n g q h C : ℕ} [NeZero n]

theorem pair_in_band {m : Counts n} (hd : q ∣ n) (hn : n=g*q)
    (hr : Regular g q h C m) (z : (proj hd).ker) :
    ∃ i j : Fin n, m i ≠ 0 ∧ m j ≠ 0 ∧ (j.val:ZMod n) - (i.val:ZMod n) = z.val := by
  classical
  letI : Fintype (proj hd).ker := Fintype.ofFinite _
  let F (p : ℕ × (proj hd).ker) := (p.1,p.2+z)
  have hi : Function.Injective F := by
    intro a b e
    have hh := congrArg Prod.fst e
    have hj := congrArg Prod.snd e
    exact Prod.ext hh (add_right_cancel hj)
  have hs := (missing_le hd hr.range m).trans_lt hr.dense
  let W := band hd h
  let B := missing hd h m
  have wc : W.card = (6*h)*g := by
    unfold W band
    rw [card_product,card_univ, colors hd hn (by have := hr.range; omega), Nat.card_Icc]
    simp
  have hgood : ∃ p ∈ W, p ∉ B ∧ F p ∉ B := by
    by_contra hh
    have sub : (W \ B).image F ⊆ B := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      by_contra hl
      exact hh ⟨x,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2,hl⟩
    have hb := card_le_card sub
    rw [card_image_of_injective _ hi] at hb
    have hdif := Finset.le_card_sdiff B W
    change B.card < h*g at hs
    rw [mul_assoc] at wc
    omega
  obtain ⟨p,hp,ha,hb⟩ := hgood
  have hf : F p ∈ W := mem_product.mpr ⟨(mem_product.mp hp).1,mem_univ _⟩
  refine ⟨idx hd p,idx hd (F p),fun e => ha (mem_filter.mpr ⟨hp,by omega⟩),
    fun e => hb (mem_filter.mpr ⟨hf,by omega⟩),?_⟩
  rw [idx_val,idx_val]
  simp only [F,AddSubgroup.coe_add]
  abel

theorem period_dvd {q' g' h' C' : ℕ} {a b : Atom n} {u v : (ZMod n)ˣ}
    (hd : q ∣ n) (hd' : q' ∣ n) (hn : n=g*q)
    (ha : Regular g q h C a.val) (hb : Regular g' q' h' C' b.val)
    (e : orient u a = orient v b) : q' ∣ q := by
  classical
  letI : Fintype (proj hd).ker := Fintype.ofFinite _
  let x : (proj hd).ker := ⟨(q:ZMod n),by
    change ZMod.castHom hd (ZMod q) (q:ZMod n) = 0
    rw [map_natCast,ZMod.natCast_self]⟩
  let z := v⁻¹*u
  let y := ZMod.unitsMap hd' z
  let f : ZMod n →+* ZMod q' := ZMod.castHom hd' _
  have occ (k : (proj hd).ker) :
      ∃ w : ℤ, |w| ≤ 2*(C':ℤ) ∧ (w:ZMod q') = y.val*f k.val := by
    obtain ⟨i,j,hi,hj,he⟩ := pair_in_band hd hn ha k
    have bound (i : Fin n) (hi : a.val i ≠ 0) : |rep q' (eunit z i).val| ≤ (C':ℤ) :=
      hb.cap _ (by rw [show b.val (eunit z i) = a.val i from transfer e i]; exact hi)
    refine ⟨rep q' (eunit z j).val - rep q' (eunit z i).val,
      (abs_sub _ _).trans (by linarith [bound j hj,bound i hi]),?_⟩
    rw [Int.cast_sub,rep_mod,rep_mod,eunit_mod hd',eunit_mod hd',← he,
      map_sub,map_natCast,map_natCast,mul_sub]
  choose w hw he using occ
  let p := Equiv.addRight x
  have step (k : (proj hd).ker) :
      w (p k) - w k ≡ w x [ZMOD (q':ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,he,he,he]
    change y.val * f (k.val + x.val) - _ = _
    rw [map_add,mul_add,add_sub_cancel_left]
  have hx : w x ≡ 0 [ZMOD (q':ℤ)] := by
    by_contra h
    obtain ⟨k,hk⟩ := Orientation.far_point p w step h
    have hh := hw k
    have := hb.cap_range
    omega
  rw [← ZMod.intCast_eq_intCast_iff,he,Int.cast_zero] at hx
  change y.val * f (q:ZMod n) = 0 at hx
  rw [map_natCast] at hx
  exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ q').mp
    (y.isUnit.mul_left_cancel (by rw [mul_zero]; exact hx))
end
end A002956.Wide
