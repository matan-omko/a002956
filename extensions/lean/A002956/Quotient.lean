import A002956.Concentration

namespace A002956.Fourier
open Finset Records
noncomputable section
variable {n m d : ℕ} [NeZero n]

omit [NeZero n] in
theorem shortest {r w : ℤ} (hr : 2*|r| ≤ (n:ℤ)) (h : (r : ZMod n) = (w : ZMod n)) :
    |r| ≤ |w| := by
  by_cases he : w=r
  · exact he ▸ le_rfl
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have hh : (n:ℤ) ≤ |w-r| := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr he))
    (by rcases le_total 0 (w-r) with h1|h1
        · rwa [abs_of_nonneg h1]
        · rwa [abs_of_nonpos h1,dvd_neg])
  linarith [abs_sub w r]

theorem factor (u : ZMod n) (hu : u≠0) :
    ∃ q : ℕ, 1<q ∧ q∣n ∧ ∃ v : (ZMod n)ˣ, ∀ (i : Fin n) (w : ℤ),
      (w : ZMod n)=(i.val : ZMod n)*u → (m:ℤ)*|w| ≤ (d:ℤ)*n →
      (m:ℤ)*|rep q (eunit v i).val| ≤ (d:ℤ)*q := by
  let g := Nat.gcd u.val n
  let q := n/g
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ (NeZero.pos _)
  have gu : g∣u.val := Nat.gcd_dvd_left _ _
  have gn : g∣n := Nat.gcd_dvd_right _ _
  have hq : g*q=n := Nat.mul_div_cancel' gn
  have lt : g<n := (Nat.gcd_le_left n (Nat.pos_of_ne_zero
    (mt (ZMod.val_eq_zero u).mp hu))).trans_lt u.val_lt
  have qp : 1<q := by by_contra! h; nlinarith
  have qn : q∣n := Nat.div_dvd_of_dvd gn
  let vq : (ZMod q)ˣ := ZMod.unitOfCoprime (u.val/g) (Nat.coprime_div_gcd_div_gcd gp)
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective qn vq
  refine ⟨q,qp,qn,v,?_⟩
  intro i w hw hb
  let r := rep q (eunit v i).val
  have hcast : (r : ZMod q) = (((u.val/g:ℕ):ℤ)*(i.val:ℤ) : ℤ) := by
    rw [show (r:ZMod q) = ((eunit v i).val:ZMod q) from rep_mod _ _,eunit_mod qn,hv]
    rw [show vq.val = ((u.val/g:ℕ):ZMod q) from ZMod.coe_unitOfCoprime _ _,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  have div := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
  have lift : ((g:ℤ)*r : ℤ) ≡ (u.val:ℤ)*i.val [ZMOD (n:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hgq : (g:ℤ)*q=n := by exact_mod_cast hq
    have hgu : (g:ℤ)*((u.val/g:ℕ):ℤ)=u.val := by exact_mod_cast Nat.mul_div_cancel' gu
    rw [← hgq,← hgu,mul_assoc,← mul_sub]
    exact mul_dvd_mul_left _ div
  have hw' : (((g:ℤ)*r : ℤ) : ZMod n) = (w : ZMod n) := by
    rw [(ZMod.intCast_eq_intCast_iff _ _ _).mpr lift,hw]
    push_cast
    rw [ZMod.natCast_zmod_val,mul_comm]
  have hg : (0:ℤ)<g := by exact_mod_cast gp
  have hr : 2*|(g:ℤ)*r| ≤ (n:ℤ) := by
    rw [abs_mul,abs_of_pos hg,← hq,Nat.cast_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (centered (by omega) _) hg.le
  have h := shortest hr hw'
  rw [abs_mul,abs_of_pos hg] at h
  apply le_of_mul_le_mul_left _ hg
  have hgn : (g:ℤ)*q=n := by exact_mod_cast hq
  rw [mul_left_comm (g:ℤ) (m:ℤ),mul_left_comm (g:ℤ) (d:ℤ),hgn]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans hb

/-- Count outliers with multiplicity in the actual oriented multiplicity vector. -/
def outliers (q m d : ℕ) (b : Atom n) : ℕ :=
  ∑ i : Fin n, if (d:ℤ)*q < (m:ℤ)*|rep q i.val| then b.val i else 0

theorem quotient_interval (a : Atom n) (hn : 1<n) (hm : 0<m) (hd : n<2^d) :
    ∃ q : ℕ, 1<q ∧ q∣n ∧ ∃ v : (ZMod n)ˣ,
      outliers q m d (orient v a) ≤ d*d*m*(2*d)+1 := by
  obtain ⟨P,hP,u,hu,h⟩ := concentration a hn hm hd
  obtain ⟨q,hq,qn,v,hv⟩ := factor (m:=m) (d:=d) u hu
  refine ⟨q,hq,qn,v,?_⟩
  let bad (i : Fin n) := (d:ℤ)*q < (m:ℤ)*|rep q (eunit v i).val|
  let S := univ.filter (fun j : Occ a => bad j.1)
  have hs : S ⊆ P := by
    intro j hj
    by_contra hp
    obtain ⟨w,hw,hb⟩ := h _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ j,hp⟩))
    exact (not_lt_of_ge (hv j.1 w hw hb)) (mem_filter.mp hj).2
  have eq : outliers q m d (orient v a) = S.card := by
    unfold outliers
    rw [← Equiv.sum_comp (eunit v) (fun i : Fin n =>
      if (d:ℤ)*q < (m:ℤ)*|rep q i.val| then (orient v a).val i else 0)]
    have hh : S.card = ∑ j : Occ a, if bad j.1 then 1 else 0 := by
      simp [S,← sum_filter]
    rw [hh,Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    simp [orient,bad]
  exact eq.le.trans ((card_le_card hs).trans hP)

end
end A002956.Fourier
