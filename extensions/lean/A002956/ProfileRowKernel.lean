import A002956.ProfileRowZero

namespace A002956.ProfileRow
open Filter Balance LiftedParts Finset
noncomputable section
variable {g q : ℕ}

theorem kernel_cap (hg : 0<g) {k : Counts g} (hk : ZeroFree k) (j : Fin g) : k j<g := by
  by_contra! hj
  have h : (Pi.single j g : Counts g)≤k := by
    intro i
    by_cases hi : i=j
    · subst i; simpa
    · simp [Pi.single_eq_of_ne hi]
  have hz := hk _ h (by rw [weight_single]; exact dvd_mul_left _ _)
  have hh := congrFun hz j
  simp [hg.ne'] at hh

theorem kernel_finite (hg : 0<g) : Finite {v : Counts g // ZeroFree v} := by
  let f (v : {v : Counts g // ZeroFree v}) (i : Fin g) : Fin g :=
    ⟨v.val i,kernel_cap hg v.property i⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (funext fun i =>
    congrArg Fin.val (congrFun h i)))

theorem subset_kernel (hq : 0<q) (w : Counts (g*q))
    (hs : ∀ i, w i≠0 → rep q i.val=0) :
    Descent.expand (n:=g*q) rfl hq (readsKernel hq w)=w := by
  funext i
  by_cases he : ∃ j : Fin g, Descent.emb (n:=g*q) rfl hq j=i
  · obtain ⟨j,rfl⟩ := he
    rw [Descent.expanded]
    rfl
  · rw [Descent.expand,Function.extend_apply' _ _ _ he]
    exact Eq.symm (Classical.byContradiction (fun hn => he ⟨divIndex hq i,kern_div hq i (hs i hn)⟩))

theorem kernel_zero (hq : 0<q) {w v : Counts (g*q)} (h : ZeroFree (readsKernel hq v))
    (hw : w≤v) (hd : g*q ∣ weight w) (hs : ∀ i, w i≠0 → rep q i.val=0) : w=0 := by
  have he := subset_kernel hq w hs
  have hdiv : g ∣ weight (readsKernel hq w) := by
    rw [← he,Descent.expanded_weight] at hd
    exact (Nat.mul_dvd_mul_iff_right hq).mp hd
  have hz := h _ (show readsKernel hq w≤readsKernel hq v from fun i => hw _) hdiv
  rw [hz] at he
  rw [← he]
  funext i
  by_cases hi : ∃ j : Fin g, Descent.emb (n:=g*q) rfl hq j=i
  · obtain ⟨j,rfl⟩ := hi
    rw [Descent.expanded]; rfl
  · rw [Descent.expand,Function.extend_apply' _ _ _ hi]; rfl

def combine (hq : 0<q) (k : Counts g) (p : Counts (g*q)) : Counts (g*q) :=
  fun i => if rep q i.val=0 then k (divIndex hq i) else if 0<rep q i.val then p i else 0

theorem extract (hq : 0<q) (k : Counts g) (p : Counts (g*q)) :
    readsKernel hq (combine hq k p)=k := by
  funext j
  simp [readsKernel,combine,kern_rep,div_kern]

theorem zero_checks (hg : 0<g) (hq : 0<q) {k : Counts g} (hk : ZeroFree k)
    (p : Packets.Level (@size (g*q) q) q) : Checks g 0 q (combine hq k p.val) p.val := by
  let v := combine hq k p.val
  have neg (i : Fin (g*q)) (hi : rep q i.val<0) : v i=0 := by
    simp [v,combine,hi.ne,not_lt.mpr hi.le]
  refine ⟨p.property,?_,?_,?_,?_⟩
  · rw [Nat.cast_zero]
    apply sum_eq_zero
    intro i _
    by_cases hi : rep q i.val<0
    · have he : combine hq k p.val i=0 := neg i hi
      simp [he]
    · rw [max_eq_left (by omega),zero_mul]
  · intro w hw hw0 hd hs
    apply hw0
    apply kernel_zero hq (show ZeroFree (readsKernel hq v) by unfold v; rw [extract]; exact hk) hw hd
    have pos (i : Fin (g*q)) (hi : w i≠0) : 0≤rep q i.val := by
      by_contra hh
      have hn : v i=0 := neg i (lt_of_not_ge hh)
      exact hi (le_antisymm ((hw i).trans_eq hn) (Nat.zero_le _))
    intro i hi
    have hz : rep q i.val*(w i:ℤ)≤0 := by
      apply le_trans _ (le_of_eq hs)
      apply single_le_sum (s:=univ) (f:=fun j : Fin (g*q) => rep q j.val*(w j:ℤ)) _ (mem_univ _)
      intro j _
      by_cases hj : w j=0
      · simp [hj]
      · exact mul_nonneg (pos j hj) (by positivity)
    exact le_antisymm (nonpos_of_mul_nonpos_left hz (by positivity)) (pos i hi)
  · intro _ i hi
    rw [stretch_zero]
    simp only [combine,if_neg hi.ne',if_pos hi]
  · intro _
    let l : Ledger g 0 := fun a => ⟨k a.2,by have := kernel_cap hg hk a.2; omega⟩
    refine ⟨l,?_⟩
    intro i hi
    constructor
    · intro hl
      have e : rep q i.val=0 := by omega
      simp only [combine,if_pos e]
      rfl
    · intro hn
      exact neg i (by omega)

theorem zero_count (hg : 0<g) (hq : 0<q) :
    count g 0 q = Nat.card {v : Counts g // ZeroFree v} * partitions g q := by
  have hs : Function.Surjective (splitZero (g:=g) hq) := by
    rintro ⟨k,p⟩
    refine ⟨⟨(combine hq k.val p.val,p.val),zero_checks hg hq k.property p⟩,
      Prod.ext (Subtype.ext (extract hq k.val p.val)) rfl⟩
  letI := kernel_finite hg
  letI : Finite (Packets.Level (@size (g*q) q) q) :=
    Packets.finite_level (fun i => (size_bounds hq i).1) q
  rw [count,Nat.card_congr (Equiv.ofBijective _ ⟨zero_unique hq,hs⟩),Nat.card_prod,level_card g hq]

theorem eight (h : Nat.card {v : Counts 8 // ZeroFree v}=146) : Identity 8 := by
  filter_upwards [eventually_ge_atTop (44:ℕ)] with q hq
  rw [show maxDefect 8=0 by decide,sum_range_one,zero_count (by decide) (by omega),h]
  norm_num [Newton.applyShifts,shiftNumerators,partitionPart,Nat.sub_add_cancel hq]
  congr 1; omega

theorem nine (h : Nat.card {v : Counts 9 // ZeroFree v}=285) : Identity 9 := by
  filter_upwards [eventually_ge_atTop (44:ℕ)] with q hq
  rw [show maxDefect 9=0 by decide,sum_range_one,zero_count (by decide) (by omega),h]
  norm_num [Newton.applyShifts,shiftNumerators,partitionPart,Nat.sub_add_cancel hq]
  congr 1; omega

end
end A002956.ProfileRow
