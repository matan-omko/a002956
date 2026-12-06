import A002956.BadRecords
import A002956.Localization

namespace A002956.CoreTypes
open Records LiftedParts Finset
noncomputable section
variable {n g q h : ℕ} [NeZero n]

def proj (hd : q∣n) := (ZMod.castHom hd (ZMod q)).toAddMonoidHom

omit [NeZero n] in
theorem colors (hd : q∣n) (hn : n=g*q) (hq : 0<q) [Fintype (proj hd).ker] :
    Fintype.card (proj hd).ker = g := by
  letI : NeZero q := ⟨hq.ne'⟩
  have onto : Function.Surjective (proj hd) := by
    intro y
    refine ⟨(y.val:ZMod n),?_⟩
    change ZMod.castHom hd (ZMod q) _ = _
    rw [map_natCast,ZMod.natCast_zmod_val]
  have hh := (proj hd).ker.index_mul_card
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr onto,AddSubgroup.card_top,
      Nat.card_zmod,Nat.card_zmod,Nat.card_eq_fintype_card] at hh
  exact Nat.eq_of_mul_eq_mul_left hq (hh.trans (hn.trans (mul_comm g q)))

def idx (hd : q∣n) (z : ℕ × (proj hd).ker) : Fin n :=
  (ZMod.finEquiv n).symm ((z.1:ZMod n)+z.2.val)

theorem idx_val (hd : q∣n) (z : ℕ × (proj hd).ker) :
    ((idx hd z).val:ZMod n) = (z.1:ZMod n)+z.2.val := by
  rw [nat_eq_finEquiv]
  exact (ZMod.finEquiv n).apply_symm_apply _

theorem idx_mod (hd : q∣n) (z : ℕ × (proj hd).ker) (hz : z.1<q) :
    (idx hd z).val%q = z.1 := by
  have hh := congrArg (proj hd) (idx_val hd z)
  rw [map_add,AddMonoidHom.mem_ker.mp z.2.property,add_zero] at hh
  change ZMod.castHom hd (ZMod q) _ = ZMod.castHom hd (ZMod q) _ at hh
  rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff'] at hh
  exact hh.trans (Nat.mod_eq_of_lt hz)

def band (hd : q∣n) [Fintype (proj hd).ker] (h : ℕ) :=
  Icc 1 (6*h) ×ˢ (univ : Finset (proj hd).ker)

theorem idx_inj (hd : q∣n) [Fintype (proj hd).ker] (hq : 12*h<q) :
    Set.InjOn (idx hd) (band hd h : Set _) := by
  intro x hx y hy e
  have ex := (mem_Icc.mp (mem_product.mp hx).1).2
  have ey := (mem_Icc.mp (mem_product.mp hy).1).2
  have he : x.1=y.1 := by
    rw [← idx_mod hd x (by omega),e,idx_mod hd y (by omega)]
  have hh := idx_val hd x
  rw [e,idx_val,he] at hh
  exact Prod.ext he (Subtype.ext (add_left_cancel hh.symm))

theorem idx_wt (hd : q∣n) [Fintype (proj hd).ker] (hq : 12*h<q)
    (z : ℕ × (proj hd).ker) (hz : z∈band hd h) :
    rep q (idx hd z).val=z.1 ∧ size q (idx hd z)=z.1 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_product.mp hz).1
  rw [rep_eq_centered,size,idx_mod hd z (by omega)]
  simp [show ¬q<2*z.1 by omega,show z.1≠0 by omega]

def gaps (q h : ℕ) (v : Counts n) :=
  (smallTypes n q (6*h)).filter (fun i => v i<2)

open scoped Classical in
def missing (hd : q∣n) [Fintype (proj hd).ker] (h : ℕ) (v : Counts n) :=
  (band hd h).filter (fun z => v (idx hd z)<2)

theorem missing_le (hd : q∣n) [Fintype (proj hd).ker] (hq : 12*h<q) (v : Counts n) :
    (missing hd h v).card ≤ (gaps q h v).card := by
  apply card_le_card_of_injOn (idx hd)
  · intro z hz
    obtain ⟨hm,hl⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hl⟩
    rw [(idx_wt hd hq z hm).2]
    exact (mem_Icc.mp (mem_product.mp hm).1).2
  · exact (idx_inj hd hq).mono (coe_subset.mpr (filter_subset _ _))

theorem reserve {C : Type} [Fintype C] [DecidableEq C] (h : ℕ) (hp : 2≤h)
    (bad : Finset (ℕ × C)) (few : bad.card < (h-1)*Fintype.card C) :
    (h:ℤ)*h*Fintype.card C ≤
      ∑ z ∈ (Icc 1 (6*h) ×ˢ (univ : Finset C)) \ bad, (z.1:ℤ) := by
  let U := Icc h (6*h) ×ˢ (univ : Finset C)
  let G := Icc 1 (6*h) ×ˢ (univ : Finset C)
  have sub : U ⊆ G := by
    intro z hz
    have hh := mem_Icc.mp (mem_product.mp hz).1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,hh.2⟩,mem_univ _⟩
  have hc : h*Fintype.card C ≤ (U \ bad).card := by
    have hh := le_card_sdiff bad U
    unfold U at *
    rw [card_product,Nat.card_Icc,card_univ] at hh
    have h1 := Nat.mul_le_mul_right (Fintype.card C) (show h+(h-1)≤6*h+1-h by omega)
    rw [add_mul] at h1
    omega
  calc
    _ ≤ ∑ _z ∈ U \ bad, (h:ℤ) := by
      rw [sum_const,nsmul_eq_mul,mul_comm ((U \ bad).card:ℤ) (h:ℤ),mul_assoc]
      gcongr; exact_mod_cast hc
    _ ≤ ∑ z ∈ U \ bad, (z.1:ℤ) := by
      apply sum_le_sum
      intro z hz
      exact_mod_cast (mem_Icc.mp (mem_product.mp (mem_sdiff.mp hz).1).1).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff sub Subset.rfl)
      (fun _ _ _ => by positivity)

end
end A002956.CoreTypes
