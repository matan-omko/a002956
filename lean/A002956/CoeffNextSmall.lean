import A002956.CoeffNextHist

namespace A002956.KernelCount
open Finset
open scoped Classical
noncomputable section
variable {g : ℕ}

private def sums (v : Counts g) :=
  univ.filter (fun t : Fin g => ∃ w ≤ v, weight w % g = t.val)

private def residue (hg : 0<g) (v : Counts g) : Fin g := ⟨weight v%g,Nat.mod_lt _ hg⟩

private theorem sums_mem (hg : 0<g) {w v : Counts g} (h : w ≤ v) :
    residue hg w ∈ sums v := mem_filter.mpr ⟨mem_univ _,w,h,rfl⟩

private theorem zero_le_counts (v : Counts g) : 0 ≤ v := fun _ => Nat.zero_le _

private theorem proper_ne (hg : 0<g) {u v : Counts g} (hv : ZeroFree v) (hu : u≤v)
    (he : residue hg u = residue hg v) : u=v := by
  have ha : (v-u)+u=v := funext fun i => Nat.sub_add_cancel (hu i)
  have hh : weight (v-u) + weight u ≡ 0 + weight u [MOD g] := by
    rw [← weight_add,ha,zero_add]
    exact congrArg Fin.val he.symm
  have h0 := hv (v-u) (fun i => Nat.sub_le _ _)
    (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' (weight u) hh))
  rwa [h0,zero_add] at ha

private theorem below {u v : Counts g} (hv : ZeroFree v) (hu : u≤v) : ZeroFree u :=
  fun w hw => hv w (hw.trans hu)

private theorem one_ne (i : Fin g) : oneCopy i ≠ 0 := by
  intro he
  have := congrFun he i
  simp [oneCopy] at this

private theorem has_one {v : Counts g} (hn : v≠0) : ∃ i : Fin g, oneCopy i ≤ v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  refine ⟨i,fun j => ?_⟩
  by_cases h : j=i
  · subst j
    simp [oneCopy] at hi ⊢
    omega
  · simp [oneCopy,Pi.single_eq_of_ne h]

private theorem reach_pos {v : Counts g} (hs : 2≤reach v) :
    v ≠ 0 := by
  intro h
  subst v
  have ha : (sums (0:Counts g)).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro i j hi hj
    obtain ⟨w,hw,he⟩ := (mem_filter.mp hi).2
    obtain ⟨t,ht,hf⟩ := (mem_filter.mp hj).2
    rw [le_antisymm hw (zero_le_counts w)] at he
    rw [le_antisymm ht (zero_le_counts t)] at hf
    exact Fin.ext (he.symm.trans hf)
  exact (show ¬ 2≤1 by decide) (hs.trans ha)

private def inside (hg : 0<g) (v : Counts g) :=
  ((sums v).erase (residue hg 0)).erase (residue hg v)

private theorem inside_card (hg : 0<g) {v : Counts g} (hv : ZeroFree v) (hn : v≠0) :
    (inside hg v).card = reach v - 2 := by
  have hn' : residue hg v ≠ residue hg 0 :=
    fun e => hn (proper_ne hg hv (zero_le_counts v) e.symm).symm
  have hv' : residue hg v ∈ (sums v).erase (residue hg 0) :=
    mem_erase.mpr ⟨hn',sums_mem hg le_rfl⟩
  rw [inside,card_erase_of_mem hv',card_erase_of_mem (sums_mem hg (zero_le_counts v)),
    Nat.sub_sub]
  rfl

private theorem interior (hg : 0<g) {v w : Counts g} (hv : ZeroFree v) (hw : w≤v)
    (hn : w≠0) (he : w≠v) : residue hg w ∈ inside hg v := by
  exact mem_erase.mpr ⟨fun e => he (proper_ne hg hv hw e),mem_erase.mpr
    ⟨fun e => hn (proper_ne hg (below hv hw) (zero_le_counts w) e.symm).symm,sums_mem hg hw⟩⟩

private theorem reach_two (hg : 0<g) {v : Counts g} (hv : ZeroFree v) (hs : reach v=2) :
    ∃ i : Fin g, v = oneCopy i := by
  have hn := reach_pos hs.ge
  obtain ⟨i,hi⟩ := has_one hn
  refine ⟨i,?_⟩
  by_contra h
  have hu := card_pos.mpr (show (inside hg v).Nonempty from
    ⟨_,interior hg hv hi (one_ne i) (Ne.symm h)⟩)
  rw [inside_card hg hv hn,hs] at hu
  omega

private theorem reach_three (hg : 0<g) {v : Counts g} (hv : ZeroFree v) (hs : reach v=3) :
    ∃ i : Fin g, v = oneCopy i + oneCopy i := by
  have hn : v≠0 := reach_pos (by omega)
  obtain ⟨i,hi⟩ := has_one hn
  let w := v-oneCopy i
  have hw : w+oneCopy i=v := funext fun x => Nat.sub_add_cancel (hi x)
  have hle : w≤v := fun x => Nat.sub_le _ _
  have hwv : w≠v := by
    intro e
    rw [e] at hw
    exact one_ne i (add_left_cancel (hw.trans (add_zero v).symm))
  have hnv : oneCopy i ≠ v := by
    intro e
    have lo : (inside hg v).card = 1 := by rw [inside_card hg hv hn,hs]
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (inside hg v).card)
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    obtain ⟨hne',hx⟩ := mem_erase.mp hx
    obtain ⟨u,hu,he⟩ := (mem_filter.mp hx).2
    have he' : x=residue hg u := Fin.ext he.symm
    rw [← e,← zero_add (oneCopy i)] at hu
    rcases sub_insert hu with h | ⟨t,ht,ht'⟩
    · exact hne' (he'.trans (congrArg _ (le_antisymm h (zero_le_counts u))))
    · rw [le_antisymm ht (zero_le_counts t),zero_add,e] at ht'
      exact hne (he'.trans (congrArg _ ht'))
  have h0 : w ≠ 0 := by
    intro h
    rw [h,zero_add] at hw
    exact hnv hw
  have he : (inside hg v).card ≤ 1 := by rw [inside_card hg hv hn,hs]
  obtain ⟨k,hk⟩ := has_one h0
  have hk' : residue hg (oneCopy k) ∈ inside hg v :=
    interior hg hv (hk.trans hle) (one_ne k)
      (fun e => hwv (le_antisymm hle (e ▸ hk)))
  have hwk : oneCopy k = w :=
    proper_ne hg (below hv hle) hk (card_le_one_iff.mp he hk' (interior hg hv hle h0 hwv))
  have hki := card_le_one_iff.mp he hk' (interior hg hv hi (one_ne i) hnv)
  have hki' : k=i := by
    have hh := congrArg Fin.val hki
    apply Fin.ext
    simpa [residue,weight_oneCopy,Nat.mod_eq_of_lt k.isLt,Nat.mod_eq_of_lt i.isLt] using hh
  exact ⟨i,by rw [← hw,← hwk,hki']⟩

private theorem parts_one (i : Fin g) {v : Counts g} (h : v≤oneCopy i) :
    v=0 ∨ v=oneCopy i := by
  rw [← zero_add (oneCopy i)] at h
  rcases sub_insert h with ha | ⟨u,hu,he⟩
  · exact .inl (le_antisymm ha (zero_le_counts _))
  · rw [le_antisymm hu (zero_le_counts u),zero_add] at he
    exact .inr he

private theorem parts_two (i : Fin g) {v : Counts g} (h : v≤oneCopy i+oneCopy i) :
    v=0 ∨ v=oneCopy i ∨ v=oneCopy i+oneCopy i := by
  rcases sub_insert h with ha | ⟨u,hu,he⟩
  · exact (parts_one i ha).imp_right Or.inl
  · rcases parts_one i hu with rfl|rfl
    · exact .inr (.inl (by simpa using he))
    · exact .inr (.inr he)

private theorem single_free (i : Fin g) : ZeroFree (oneCopy i) ↔ i.val ≠ 0 := by
  constructor
  · intro h e
    exact one_ne _ (h _ le_rfl (by rw [weight_oneCopy,e]; simp))
  · intro h w hw hd
    rcases parts_one i hw with he|rfl
    · exact he
    rw [weight_oneCopy] at hd
    exact False.elim (h (Nat.eq_zero_of_dvd_of_lt hd i.isLt))

private theorem double_free (i : Fin g) : ZeroFree (oneCopy i + oneCopy i) ↔
    i.val ≠ 0 ∧ i.val+i.val ≠ g := by
  constructor
  · intro h
    refine ⟨(single_free i).mp (below h le_self_add),fun e => ?_⟩
    have hh := h _ le_rfl (by rw [weight_add,weight_oneCopy,e])
    have := congrFun hh i
    simp [oneCopy] at this
  · rintro ⟨h,h'⟩ w hw hd
    rcases parts_two i hw with he|rfl|rfl
    · exact he
    · exact (single_free i).mpr h _ le_rfl hd
    rw [weight_add,weight_oneCopy] at hd
    by_cases hu : i.val+i.val < g
    · have := Nat.eq_zero_of_dvd_of_lt hd hu
      omega
    · have hh := Nat.dvd_sub hd (dvd_refl g)
      have := Nat.eq_zero_of_dvd_of_lt hh (by omega)
      omega

private theorem single_card (hg : 0<g) (i : Fin g) (h : ZeroFree (oneCopy i)) :
    reach (oneCopy i) = 2 := by
  have he : sums (oneCopy i) = {residue hg 0,residue hg (oneCopy i)} := by
    ext t
    constructor
    · intro ht
      obtain ⟨u,hu,he⟩ := (mem_filter.mp ht).2
      rw [show t = residue hg u from Fin.ext he.symm]
      rcases parts_one i hu with rfl|rfl <;> simp
    · intro ht
      rcases mem_insert.mp ht with rfl|ht
      · exact sums_mem hg (zero_le_counts _)
      rw [mem_singleton.mp ht]
      exact sums_mem hg le_rfl
  change (sums (oneCopy i)).card=2
  rw [he,card_pair (fun e => one_ne i (proper_ne hg h (zero_le_counts _) e).symm)]

private theorem double_card (hg : 0<g) (i : Fin g) (h : ZeroFree (oneCopy i+oneCopy i)) :
    reach (oneCopy i+oneCopy i)=3 := by
  let v := oneCopy i+oneCopy i
  have hn : v ≠ 0 := by
    intro e
    have := congrFun e i
    simp [v,oneCopy] at this
  have hi : oneCopy i ≠ v := fun e => one_ne i
    (add_left_cancel (e.symm.trans (add_zero (oneCopy i)).symm))
  have he : inside hg v = {residue hg (oneCopy i)} := by
    ext t
    constructor
    · intro ht
      obtain ⟨hnv,ht⟩ := mem_erase.mp ht
      obtain ⟨hn0,ht⟩ := mem_erase.mp ht
      obtain ⟨u,hu,he⟩ := (mem_filter.mp ht).2
      have hx : t = residue hg u := Fin.ext he.symm
      rcases parts_two i hu with rfl|rfl|rfl
      · exact False.elim (hn0 hx)
      · exact mem_singleton.mpr hx
      · exact False.elim (hnv hx)
    · intro ht
      rw [mem_singleton.mp ht]
      exact interior hg h le_self_add (one_ne i) hi
  have ha := inside_card hg h hn
  rw [he,card_singleton] at ha
  change 1=reach v-2 at ha
  change reach v=3
  omega

private theorem hist_count (g k : ℕ) (f : Fin g → Counts g)
    (hf : Function.Injective f)
    (h : ∀ v : Counts g, ZeroFree v → reach v=k → ∃ i, v=f i)
    (hr : ∀ i : Fin g, ZeroFree (f i) → reach (f i)=k) :
    hist g k = (univ.filter fun i : Fin g => ZeroFree (f i)).card := by
  let s := univ.filter fun i : Fin g => ZeroFree (f i)
  let u (i : s) : {v : {v : Counts g // ZeroFree v} // reach v.val = k} :=
    ⟨⟨f i.val,(mem_filter.mp i.property).2⟩,hr _ (mem_filter.mp i.property).2⟩
  have hu : Function.Bijective u := by
    constructor
    · exact fun _ _ he => Subtype.ext (hf (congrArg (fun v => v.val.val) he))
    · intro v
      obtain ⟨i,hi⟩ := h _ v.val.property v.property
      exact ⟨⟨i,mem_filter.mpr ⟨mem_univ _,hi ▸ v.val.property⟩⟩,Subtype.ext (Subtype.ext hi.symm)⟩
  rw [hist,← Nat.card_congr (Equiv.ofBijective _ hu),Nat.card_eq_fintype_card,Fintype.card_coe]

theorem hist_two (hg : 0<g) : hist g 2 = g-1 := by
  rw [hist_count g 2 oneCopy ?_ (fun _ => reach_two hg) (single_card hg)]
  · let z : Fin g := ⟨0,hg⟩
    have he : (univ.filter fun i : Fin g => ZeroFree (oneCopy i)) = univ.erase z := by
      ext i
      simp [single_free,z,← Fin.val_inj]
    rw [he,card_erase_of_mem (mem_univ _),card_fin]
  intro i j he
  apply Fin.ext
  simpa [weight_oneCopy] using congrArg weight he

theorem hist_three (hg : 0<g) : hist g 3 = (g-1) - (if 2∣g then 1 else 0) := by
  rw [hist_count g 3 (fun i => oneCopy i+oneCopy i) ?_ (fun _ => reach_three hg) (double_card hg)]
  · let z : Fin g := ⟨0,hg⟩
    let k : Fin g := ⟨g/2,by omega⟩
    have he : (univ.filter fun i : Fin g => ZeroFree (oneCopy i+oneCopy i)) =
        if 2∣g then (univ.erase z).erase k else univ.erase z := by
      ext i
      split <;> simp only [mem_filter,mem_univ,true_and,double_free,mem_erase,
        and_true,Ne,← Fin.val_inj,z,k] <;> omega
    rw [he]
    split
    · have hk : k ∈ univ.erase z := mem_erase.mpr ⟨by
        intro e
        have := congrArg Fin.val e
        dsimp [k,z] at this
        omega,mem_univ _⟩
      rw [card_erase_of_mem hk,card_erase_of_mem (mem_univ _),card_fin]
    · rw [card_erase_of_mem (mem_univ _),card_fin,Nat.sub_zero]
  intro i j he
  apply Fin.ext
  have hh := congrArg weight he
  simp only [weight_add,weight_oneCopy] at hh
  omega

end
end A002956.KernelCount

namespace A002956.Deep
open Finset KernelCount

theorem quadratic_coeff {g : ℕ} (hg : 3≤g) : coeff g 2 = (g:ℚ)-1 := by
  have hp : 0<g := by omega
  rw [coeff_hist (by decide) (by omega)]
  simp [sum_range_succ,hist_zero hp,hist_two hp,newtonCoeff,Nat.cast_sub (show 1≤g by omega)]

theorem cubic_coeff {g : ℕ} (hg : 5≤g) : coeff g 3 = if 2∣g then -1 else 0 := by
  have hp : 0<g := by omega
  rw [coeff_hist (by decide) (by omega)]
  simp only [sum_range_succ,sum_range_zero,hist_zero hp,hist_two hp,hist_three hp]
  split <;> norm_num [newtonCoeff,Nat.cast_sub (show 1≤g by omega),
    Nat.cast_sub (show 1≤g-1 by omega)]

end A002956.Deep
