import A002956.Near
import A002956.Enumeration

namespace A002956.Descent
open Records Finset Near Fourier
noncomputable section
variable {n q g m d S : ℕ}

theorem complete {g : ℕ} (hg : 0<g) (v : Counts g) (h : ZeroFree v) :
    ∃ i : Fin g, IsAtom (v+oneCopy i) := by
  letI : NeZero g := ⟨hg.ne'⟩
  let i := (ZMod.finEquiv g).symm (-(weight v:ZMod g))
  have hi : (i.val:ZMod g) = -(weight v:ZMod g) := by
    rw [nat_eq_finEquiv]
    exact (ZMod.finEquiv g).apply_symm_apply _
  refine ⟨i,closing_atom h i ?_⟩
  rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,weight_add,weight_oneCopy,Nat.cast_add,hi,add_neg_cancel]

def emb (hn : n=g*q) (hq : 0<q) (j : Fin g) : Fin n :=
  ⟨j.val*q,(Nat.mul_lt_mul_of_pos_right j.isLt hq).trans_eq hn.symm⟩

theorem emb_inj (hn : n=g*q) (hq : 0<q) : Function.Injective (emb hn hq) :=
  fun _ _ he => Fin.ext (Nat.eq_of_mul_eq_mul_right hq (congrArg Fin.val he))

def expand (hn : n=g*q) (hq : 0<q) (v : Counts g) : Counts n :=
  Function.extend (emb hn hq) v (fun _ => 0)

theorem expanded (hn : n=g*q) (hq : 0<q) (v : Counts g) (j : Fin g) :
    expand hn hq v (emb hn hq j) = v j := (emb_inj hn hq).extend_apply _ _ _

theorem expanded_weight (hn : n=g*q) (hq : 0<q) (v : Counts g) :
    weight (expand hn hq v) = weight v*q := by
  have h : (∑ i ∈ univ.image (emb hn hq), i.val*expand hn hq v i) = weight (expand hn hq v) := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have e : ¬∃ j, emb hn hq j=i := by simpa using hi
    rw [expand,Function.extend_apply' _ _ _ e,mul_zero]
  rw [← h,sum_image (emb_inj hn hq).injOn,weight,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [expanded]
  exact mul_right_comm _ _ _

def pull (hn : n=g*q) (hq : 0<q) (a : Atom n) : Counts g := fun j => a.val (emb hn hq j)

theorem expand_le (hn : n=g*q) (hq : 0<q) (a : Atom n) {w : Counts g}
    (hw : w ≤ pull hn hq a) : expand hn hq w ≤ a.val := by
  intro i
  by_cases hi : ∃ j, emb hn hq j=i
  · obtain ⟨j,rfl⟩ := hi
    rw [expanded]; exact hw j
  · rw [expand,Function.extend_apply' _ _ _ hi]; exact Nat.zero_le _

theorem kernel_dichotomy (hn : n=g*q) (hq : 0<q) (a : Atom n) :
    IsAtom (pull hn hq a) ∨ ZeroFree (pull hn hq a) := by
  let v := pull hn hq a
  have full (w : Counts g) (hw : w≤v) (hd : g∣weight w) (hz : w≠0) :
      w=v := by
    have ne : expand hn hq w ≠ 0 := by
      intro h
      apply hz
      funext i
      rw [← expanded hn hq w i,h]; rfl
    have div : n ∣ weight (expand hn hq w) := by
      rw [expanded_weight]
      exact hn.symm ▸ Nat.mul_dvd_mul_right hd q
    have e := a.property.2.2 _ (expand_le hn hq a hw) ne div
    funext i
    rw [← expanded hn hq w i,e]; rfl
  by_cases h : ZeroFree v
  · exact .inr h
  left
  unfold ZeroFree at h
  push_neg at h
  obtain ⟨w,hw,hd,hz⟩ := h
  have eq := full w hw hd hz
  rw [eq] at hz hd
  exact ⟨hz,hd,fun x hx hx0 hxw => full x hx hxw hx0⟩

def decode (r : Atom g × Option (Fin g)) : Counts g :=
  match r.2 with
  | none => r.1.val
  | some i => r.1.val-oneCopy i

theorem kernel_code (hn : n=g*q) (hg : 0<g) (hq : 0<q) (a : Atom n) :
    ∃ r : Atom g × Option (Fin g), decode r = pull hn hq a := by
  obtain h|h := kernel_dichotomy hn hq a
  · exact ⟨(⟨_,h⟩,none),rfl⟩
  · obtain ⟨i,hi⟩ := complete hg _ h
    refine ⟨(⟨_,hi⟩,some i),?_⟩
    funext j
    exact Nat.add_sub_cancel _ _

def outside (q : ℕ) (a : Atom n) := (Sparse.support a.val).filter (fun i => i.val%q ≠ 0)

theorem outside_le (a : Atom n) (hq : 0<q) (short : d*q<m) :
    (outside q a).card ≤ outliers q m d a := by
  have hh : (outside q a).card = ∑ i : Fin n, if i∈outside q a then 1 else 0 := by
    simp [← sum_filter]
  rw [hh,outliers]
  apply sum_le_sum
  intro i _
  split
  · next hi =>
    obtain ⟨hs,hm⟩ := mem_filter.mp hi
    have hn := (mem_filter.mp hs).2
    have hne : rep q i.val ≠ 0 := by
      rw [rep_eq_centered]
      have := Nat.mod_lt i.val hq
      split <;> omega
    have big : (d:ℤ)*q < (m:ℤ)*|rep q i.val| := by
      have hp : 1≤|rep q i.val| := by have := abs_pos.mpr hne; omega
      exact lt_of_lt_of_le (by exact_mod_cast short : (d:ℤ)*q < m)
        (le_mul_of_one_le_right (by positivity) hp)
    rw [if_pos big]; exact Nat.pos_of_ne_zero hn
  · exact Nat.zero_le _

theorem scrap (hn : n=g*q) (hq : 0<q) (a : Atom n) (ho : (outside q a).card≤S) :
    ∃ z : Scrap n S, a.val = expand hn hq (pull hn hq a)+z.val.val := by
  let u := expand hn hq (pull hn hq a)
  let w := a.val-u
  have sub : Sparse.support w ⊆ outside q a := by
    intro i hi
    have hw : a.val i - u i ≠ 0 := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,?_⟩
    intro hz
    let j : Fin g := ⟨i.val/q,(Nat.div_lt_iff_lt_mul hq).mpr (i.isLt.trans_eq hn)⟩
    have hj : emb hn hq j=i := Fin.ext (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hz))
    have hu : u i=a.val i := by
      rw [← hj]; exact expanded hn hq _ _
    omega
  have hw : ∀ i, w i ≤ n := fun i => (Nat.sub_le _ _).trans (atom_entry_le a.property i)
  refine ⟨⟨⟨w,hw⟩,(card_le_card sub).trans ho⟩,?_⟩
  funext i
  exact (Nat.add_sub_of_le (expand_le hn hq a le_rfl i)).symm

theorem hard_small [NeZero n] (hn : n=g*q) (hn' : 1<n) (hg : 0<g) (hq : 0<q)
    (short : d*q<m) (S : ℕ) :
    Nat.card (Hard n S m d q) ≤ a g * (g+1) * n^(3*(d*d*m*(2*d)+1)) := by
  let L := d*d*m*(2*d)+1
  let D := (Atom g × Option (Fin g)) × Scrap n L
  let f (z : D) := expand hn hq (decode z.1) + z.2.val.val
  have has (b : Hard n S m d q) : ∃ z : D, f z=b.val.val := by
    obtain ⟨r,hr⟩ := kernel_code hn hg hq b.val
    obtain ⟨z,hz⟩ := scrap hn hq b.val ((outside_le b.val hq short).trans b.property.2.2.1)
    exact ⟨(r,z),by change expand hn hq (decode r)+z.val.val=_; rw [hr,hz.symm]⟩
  choose enc he using has
  have inj : Function.Injective enc := fun a b e =>
    Subtype.ext (Subtype.ext ((he a).symm.trans ((congrArg f e).trans (he b))))
  apply (Nat.card_le_card_of_injective enc inj).trans
  rw [Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card (α:=Option (Fin g)),
    Fintype.card_option,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (scrap_le hn' L)

end
end A002956.Descent
