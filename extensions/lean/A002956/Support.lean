import A002956.Closure

namespace A002956.Descent
open Records Finset Fourier Sparse
noncomputable section
variable {n g q m d : ℕ}

/-- Distinct nonzero weights cost two signs and one of g colors. -/
theorem nonkernel (a : Atom n) (hn : n=g*q) (hq : 0<q) (hm : 0<m) (sq : n≤m*m) (d : ℕ) :
    (outside q a).card ≤ outliers q m d a + 2*d*m := by
  let B := d*q/m
  let W := (Icc (-(B:ℤ)) (B:ℤ)).erase 0
  let far := (outside q a).filter (fun i => (d:ℤ)*q < (m:ℤ)*|rep q i.val|)
  have fbound : far.card ≤ outliers q m d a := by
    have e : far.card = ∑ i : Fin n, if i∈far then 1 else 0 := by simp [← sum_filter]
    rw [e,outliers]
    apply sum_le_sum
    intro i _
    split
    · next hi =>
      obtain ⟨hs,hh⟩ := mem_filter.mp hi
      rw [if_pos hh]
      exact Nat.pos_of_ne_zero (mem_filter.mp (mem_filter.mp hs).1).2
    · exact Nat.zero_le _
  let f (i : Fin n) : ℤ × Fin g :=
    (rep q i.val,⟨i.val/q,(Nat.div_lt_iff_lt_mul hq).mpr (i.isLt.trans_eq hn)⟩)
  have hi : Function.Injective f := by
    intro i j he
    have hs : rep q i.val=rep q j.val := congrArg Prod.fst he
    have ht : i.val/q=j.val/q := congrArg (fun z : ℤ × Fin g => z.2.val) he
    have heq : i.val%q=j.val%q := by
      rw [← ZMod.natCast_eq_natCast_iff',← rep_mod,← rep_mod,hs]
    apply Fin.ext
    rw [← Nat.mod_add_div i.val q,heq,ht,Nat.mod_add_div]
  have hsmall : (outside q a \ far).card ≤ (W ×ˢ (univ : Finset (Fin g))).card := by
    apply card_le_card_of_injOn f _ hi.injOn
    intro i hi'
    obtain ⟨hs,hf⟩ := mem_sdiff.mp hi'
    have hnz := (mem_filter.mp hs).2
    have hx : (m:ℤ)*|rep q i.val| ≤ (d:ℤ)*q :=
      le_of_not_gt (fun h => hf (mem_filter.mpr ⟨hs,h⟩))
    have ha : (rep q i.val).natAbs ≤ B := by
      apply (Nat.le_div_iff_mul_le hm).mpr
      rw [mul_comm]
      rw [← Int.natCast_natAbs] at hx
      exact_mod_cast hx
    have hz : |rep q i.val| ≤ (B:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast ha
    refine mem_product.mpr ⟨mem_erase.mpr ⟨?_,mem_Icc.mpr (abs_le.mp hz)⟩,mem_univ _⟩
    change rep q i.val≠0
    rw [rep_eq_centered]
    have := Nat.mod_lt i.val hq
    split <;> omega
  have hw : W.card=2*B := by
    have h0 : (0:ℤ) ∈ Icc (-(B:ℤ)) (B:ℤ) := mem_Icc.mpr ⟨neg_nonpos.mpr (by positivity),by positivity⟩
    unfold W
    rw [card_erase_of_mem h0,Int.card_Icc]
    generalize B = b
    omega
  rw [card_product,hw,card_univ,Fintype.card_fin] at hsmall
  have hb : B*g ≤ d*m := by
    apply Nat.le_of_mul_le_mul_right _ hm
    calc
      _ = (B*m)*g := by ring
      _ ≤ d*q*g := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = d*n := by rw [hn]; ring
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ sq
  have co : (outside q a).card ≤ far.card+(outside q a \ far).card := by
    rw [add_comm,card_sdiff_add_card_eq_card (filter_subset _ _)]
  apply co.trans
  exact Nat.add_le_add fbound (hsmall.trans (by nlinarith))

theorem inside (a : Atom n) (hn : n=g*q) (hg : 0<g) (hq : 0<q) :
    ∃ b : Atom g, (support a.val).card ≤ (outside q a).card + (support b.val).card := by
  obtain ⟨r,hr⟩ := kernel_code hn hg hq a
  have hl : pull hn hq a ≤ r.1.val := by
    rw [← hr]
    unfold decode
    split
    · exact le_rfl
    · exact fun _ => Nat.sub_le _ _
  refine ⟨r.1,?_⟩
  have sub : support a.val ⊆ outside q a ∪ (support r.1.val).image (emb hn hq) := by
    intro i hi
    by_cases hz : i.val%q=0
    · let j : Fin g := ⟨i.val/q,(Nat.div_lt_iff_lt_mul hq).mpr (i.isLt.trans_eq hn)⟩
      have hj : emb hn hq j=i := Fin.ext (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hz))
      refine mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,hj⟩)
      have hp : 0<pull hn hq a j := by
        rw [pull,hj]; exact Nat.pos_of_ne_zero (mem_filter.mp hi).2
      exact (hp.trans_le (hl j)).ne'
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hz⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

def supportLimit (d m : ℕ) := 1+d*(d*d*m*(2*d)+1+2*d*m)

/-- An unconditional substitute for a square-root support lemma with
polylogarithmic loss. Apply recursively inside the zero fiber. -/
theorem support_bound (hn : 0<n) (a : Atom n) (hd : n<2^d) (sq : n≤m*m) :
    (support a.val).card ≤ supportLimit d m := by
  induction d generalizing n with
  | zero => simp at hd; omega
  | succ d ih =>
    by_cases h1 : 1<n
    · letI : NeZero n := ⟨hn.ne'⟩
      have hm : 0<m := Nat.pos_of_ne_zero (by intro h; rw [h] at sq; omega)
      obtain ⟨q,hq,hdiv,u,hu⟩ := quotient_interval a h1 hm hd
      let g := n/q
      have hg : 0<g := Nat.div_pos (Nat.le_of_dvd hn hdiv) (by omega)
      have e : n=g*q := (Nat.div_mul_cancel hdiv).symm
      have hhalf : g*2 ≤ n := (Nat.mul_le_mul_left g hq).trans_eq e.symm
      rw [pow_succ] at hd
      obtain ⟨b,hb⟩ := inside (orient u a) e hg (by omega)
      have sm := ih hg b (by omega) (by omega)
      have hsmall := (nonkernel (orient u a) e (by omega) hm sq (d+1)).trans
        (Nat.add_le_add_right hu _)
      rw [Dense.support_orient] at hb
      apply hb.trans ((Nat.add_le_add hsmall sm).trans _)
      unfold supportLimit
      have hle : d*d*m*(2*d)+1+2*d*m ≤
          (d+1)*(d+1)*m*(2*(d+1))+1+2*(d+1)*m := by gcongr <;> omega
      rw [Nat.succ_mul d ((d+1)*(d+1)*m*(2*(d+1))+1+2*(d+1)*m)]
      have := Nat.mul_le_mul_left d hle
      omega
    · have h := card_le_univ (support a.val)
      rw [Fintype.card_fin] at h
      unfold supportLimit; omega

theorem count_bound (hn : 2≤n) (hd : n<2^d) (sq : n≤m*m) :
    A002956.a n ≤ n^(3*supportLimit d m) := by
  let f (a : Atom n) : {b : Atom n // (support b.val).card≤supportLimit d m} :=
    ⟨a,support_bound (by omega) a hd sq⟩
  exact (Nat.card_le_card_of_injective f (fun _ _ h => congrArg Subtype.val h)).trans (count_le hn _)

end
end A002956.Descent
