import A002956.ProfileRowExact

namespace A002956.ProfileRow
open Filter Balance LiftedParts Finset
noncomputable section
variable {g q : ℕ}

def posIndex (g : ℕ) (hq : 0<q) : Fin (g*q) ≃ Fin q × Fin g :=
  let f (i : Fin (g*q)) : Fin q × Fin g :=
    (⟨i.val%q,Nat.mod_lt _ hq⟩,⟨i.val/q,(Nat.div_lt_iff_lt_mul hq).mpr i.isLt⟩)
  have hi : Function.Injective f := by
    intro i j h
    have hm : i.val%q=j.val%q := congrArg (fun z => z.1.val) h
    have hd : i.val/q=j.val/q := congrArg (fun z => z.2.val) h
    apply Fin.ext
    rw [← Nat.mod_add_div i.val q,hm,hd,Nat.mod_add_div]
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,by simp [Nat.mul_comm]⟩)

theorem level_card (g : ℕ) (hq : 0<q) :
    Nat.card (Packets.Level (@size (g*q) q) q) = partitions g q := by
  apply le_antisymm (level_le_partitions hq rfl le_rfl)
  let e := posIndex g hq
  let c (p : Colored g q) (i : Fin (g*q)) := (p (e i)).val
  have em (p : Colored g q) : Packets.mass (size q) (c p)=partWeight p := by
    rw [partWeight,← Equiv.sum_comp e (fun i => partSize i.1*(p i).val)]
    rfl
  let f (p : {p : Colored g q // partWeight p=q}) : Packets.Level (@size (g*q) q) q :=
    ⟨c p.val,(em _).trans p.property⟩
  letI : Finite (Packets.Level (@size (g*q) q) q) := Packets.finite_level (fun i => (size_bounds hq i).1) q
  apply Nat.card_le_card_of_injective f
  intro p r h
  apply Subtype.ext
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact Fin.ext (congrFun (congrArg Subtype.val h) j)

theorem stretch_zero (hq : 0<q) (i : Fin (g*q)) : stretch hq 0 i=i := by
  apply Fin.ext
  dsimp [stretch]
  rw [mul_comm,add_comm,Nat.mod_add_div]

theorem kern_rep (hq : 0<q) (j : Fin g) : rep q (kern hq j).val = 0 := by
  rw [rep_eq_centered,kern_mod]; simp

def divIndex (hq : 0<q) (i : Fin (g*q)) : Fin g :=
  ⟨i.val/q,(Nat.div_lt_iff_lt_mul hq).mpr i.isLt⟩

theorem div_kern (hq : 0<q) (j : Fin g) : divIndex hq (kern hq j)=j := by
  apply Fin.ext
  exact Nat.mul_div_cancel _ hq

theorem kern_div (hq : 0<q) (i : Fin (g*q)) (hi : rep q i.val=0) :
    kern hq (divIndex hq i)=i := by
  have hr : i.val%q=0 := by
    have hm := Nat.mod_lt i.val hq
    rw [rep_eq_centered] at hi
    split at hi <;> omega
  apply Fin.ext
  change i.val/q*q=i.val
  exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hr)

def readsKernel (hq : 0<q) (v : Counts (g*q)) : Counts g := fun j => v (kern hq j)

theorem safe_kernel {b : ℕ} (hq : 0<q) (x : Full g b q) : ZeroFree (readsKernel hq x.val.1) := by
  intro w hw hd
  let r := Descent.expand (n:=g*q) rfl hq w
  have lo : r≤x.val.1 := by
    intro i
    by_cases hi : ∃ j : Fin g, Descent.emb (n:=g*q) rfl hq j=i
    · obtain ⟨j,rfl⟩ := hi
      unfold r
      rw [Descent.expanded]
      exact hw j
    · unfold r
      rw [Descent.expand,Function.extend_apply' _ _ _ hi]
      exact Nat.zero_le _
  have dv : g*q∣weight r := by
    unfold r
    rw [Descent.expanded_weight]
    exact Nat.mul_dvd_mul_right hd q
  have hs : signedTotal q r=0 := by
    apply sum_eq_zero
    intro i _
    by_cases hi : ∃ j : Fin g, Descent.emb (n:=g*q) rfl hq j=i
    · obtain ⟨j,rfl⟩ := hi
      exact mul_eq_zero_of_left (kern_rep hq j) _
    · unfold r
      rw [Descent.expand,Function.extend_apply' _ _ _ hi]
      simp
  have hz : r=0 := Classical.byContradiction (fun he => x.property.safe _ lo he dv hs)
  funext j
  exact (Descent.expanded (n:=g*q) rfl hq w j).symm.trans (congrFun hz _)

theorem zero_neg (x : Full g 0 q) (i : Fin (g*q)) (hi : rep q i.val<0) :
    x.val.1 i=0 := by
  have h := (single_le_sum (s:=univ) (f:=fun j : Fin (g*q) =>
    max 0 (-rep q j.val)*(x.val.1 j:ℤ)) (fun _ _ => mul_nonneg (le_max_left _ _) (by positivity))
    (mem_univ i)).trans_eq x.property.neg
  by_contra hh
  have hm : 0 < max 0 (-rep q i.val) := lt_of_lt_of_le (by omega) (le_max_right _ _)
  have : (0:ℤ)<x.val.1 i := by omega
  exact (not_le.mpr (mul_pos hm this)) (by simpa using h)

def splitZero (hq : 0<q) (x : Full g 0 q) :
    {v : Counts g // ZeroFree v} × Packets.Level (@size (g*q) q) q :=
  (⟨readsKernel hq x.val.1,safe_kernel hq x⟩,⟨x.val.2,x.property.mass⟩)

theorem zero_unique (hq : 0<q) : Function.Injective (splitZero (g:=g) hq) := by
  intro x y he
  have hp : x.val.2=y.val.2 := congrArg (fun z => z.2.val) he
  have hl : readsKernel hq x.val.1=readsKernel hq y.val.1 := congrArg (fun z => z.1.val) he
  apply Subtype.ext
  refine Prod.ext ?_ hp
  funext i
  rcases lt_trichotomy (rep q i.val) 0 with ha|ha|ha
  · rw [zero_neg x i ha,zero_neg y i ha]
  · have h := congrFun hl (divIndex hq i)
    simpa only [readsKernel,kern_div hq i ha] using h
  · rw [← x.property.matchPos hq i ha,hp,y.property.matchPos hq i ha]

end
end A002956.ProfileRow
