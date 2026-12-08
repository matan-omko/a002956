import CapPairs

namespace A002956.Correction
noncomputable section
open Finset PositiveStencil Shear ProfileRow
open scoped Classical
variable {g m n j : ℕ}

private theorem free_kernel {g b : ℕ} {s : ℕ → ZMod g → Prop} (hs : s 0 0)
    {v : Balance.Ledger g b} (hv : Admissible s v) :
    ZeroFree (fun i => (v (0,i)).val) := by
  intro w hw hd
  let u : Balance.Ledger g b := fun i => Fin.cases (motive:=fun _ => Fin (g+b+1))
    ⟨w i.2,lt_of_le_of_lt (hw i.2) (v (0,i.2)).isLt⟩ (fun _ => 0) i.1
  have hu : u ≤ v := by
    rintro ⟨j,i⟩
    cases j using Fin.cases
    · exact hw i
    · exact Nat.zero_le _
  have hm : tagMass u = 0 := by
    simp [tagMass,Fintype.sum_prod_type,Fin.sum_univ_succ,u]
  have hc : tagColor u = 0 := by
    have h := (ZMod.natCast_zmod_eq_zero_iff_dvd _ g).mpr hd
    simpa [tagColor,Fintype.sum_prod_type,Fin.sum_univ_succ,u,slotColor,A002956.weight,
      Nat.cast_sum,mul_comm] using h
  have hz : u = 0 := by
    by_contra hn
    exact hv.2 u hu hn (by rw [hm,hc,neg_zero]; exact hs)
  exact funext fun i => congrArg Fin.val (congrFun hz (0,i))

private theorem single_color (v : Fin g → ℕ) (h : ∑ i, v i = 1) :
    ∃ a : Fin g, ∀ i, v i = if i = a then 1 else 0 := by
  obtain ⟨a,ha,hva⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, v i ≠ 0 by omega)
  have hh := single_le_sum (f:=v) (fun i _ => Nat.zero_le _) ha
  refine ⟨a,fun i => ?_⟩
  split
  · subst i; omega
  · rename_i hi
    have hv := single_le_sum (f:=v) (fun k _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hi,mem_univ i⟩ : i ∈ univ.erase a)
    have := sum_erase_add _ v ha
    omega

theorem one_ledger (hg : 0 < g) (x : Pos g 1) :
    Fintype.card {v : Balance.Ledger g 1 // Admissible (reach x) v} ≤
      Nat.card {v : Counts g // ZeroFree v} * g := by
  let V := {v : Balance.Ledger g 1 // Admissible (reach x) v}
  have hz : reach x 0 0 := ⟨Nat.zero_le _,0,by simp,by simp,by simp⟩
  have hc (v : V) : ∃ a : Fin g, ∀ i, (v.val (1,i)).val = if i = a then 1 else 0 := by
    apply single_color
    simpa [tagMass, Fintype.sum_prod_type,Fin.sum_univ_two] using v.property.1
  choose c he using hc
  haveI : Finite {v : Counts g // ZeroFree v} := ProfileRow.kernel_finite hg
  let f : V → {v : Counts g // ZeroFree v} × Fin g :=
    fun v => (⟨_,free_kernel hz v.property⟩,c v)
  have hu := Nat.card_le_card_of_injective f (by
    intro v w hw
    apply Subtype.ext
    funext ⟨a,i⟩
    apply Fin.ext
    fin_cases a
    · exact congrFun (congrArg (fun p => p.1.val) hw) i
    · change (v.val (1,i)).val = (w.val (1,i)).val
      rw [he,he,show c v = c w from congrArg Prod.snd hw])
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Fin g), Fintype.card_fin,
    Nat.card_eq_fintype_card (α:=V)] at hu
  exact hu

private theorem subset_telescoping {α : Type} (s : Finset α) (f : ℝ → ℝ) (x : ℝ) :
    ∑ t ∈ s.powerset, mixed (List.replicate t.card 1) f x = f (x+s.card) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [mixed]
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha,ih,card_insert_of_not_mem ha]
    have h : ∑ t ∈ s.powerset, mixed (List.replicate (insert a t).card 1) f x =
        ∑ t ∈ s.powerset, mixed (List.replicate t.card 1) (difference 1 f) x := by
      apply sum_congr rfl
      intro t ht
      rw [card_insert_of_not_mem (not_mem_mono (mem_powerset.mp ht) ha),
        List.replicate_succ,mixed]
    rw [h, ih, difference]
    push_cast
    ring

private theorem one_holes (x : Pos g 1) (i : Idx g 1) :
    i ∈ holes x ↔ (x i).val = 0 := by
  have hh : i.1.val = 0 := by omega
  simp [holes,hh]

private theorem one_removed (x : Pos g 1) : removed x = g := by
  have hh (i : Idx g 1) : (i.1.val+1) *
      ((x i).val + if (x i).val < 1/(i.1.val+1) then 1 else 0) = 1 := by
    have he : i.1.val = 0 := by omega
    have hp := (x i).isLt
    simp only [he,zero_add,Nat.div_one,one_mul] at hp ⊢
    split <;> omega
  simp only [removed,hh]
  simp [Idx]

private theorem one_steps (x : Pos g 1) : steps x = List.replicate (holes x).card 1 := by
  rw [←steps_card]
  apply List.eq_replicate_iff.mpr
  refine ⟨rfl,?_⟩
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  omega

theorem all_one_caps (hn : 2*m^2 ≤ n) (hg : g ∈ rows m n) (hj : 24*j < g) :
    ∑ x : Pos g 1, cap n j x ≤ bessel g j (partitions g j) (center n g 0 0 + 1) := by
  let f := bessel g j (partitions g j)
  let y := center n g 1 g
  let F (s : Finset (Idx g 1)) := mixed (List.replicate s.card 1) f y
  have he : Function.Injective (holes (g:=g) (b:=1)) := by
    intro x z h
    funext i
    apply Fin.ext
    have hu : (x i).val = 0 ↔ (z i).val = 0 := by rw [←one_holes,←one_holes,h]
    have hx := (x i).isLt
    have hz := (z i).isLt
    have hi : i.1.val = 0 := by omega
    simp only [hi,zero_add,Nat.div_one] at hx hz
    omega
  obtain ⟨hp,hd,hl⟩ := row_mem hg
  have hy : 0 ≤ y := le_trans (by positivity)
    (room hn hp hd hl (by simpa : g*1 ≤ m) (by simp : g ≤ g*1^2))
  calc
    _ = ∑ s ∈ univ.image (holes (g:=g) (b:=1)), F s := by
      rw [sum_image he.injOn]
      apply sum_congr rfl
      intro x _
      rw [cap,one_removed,one_steps]
    _ ≤ ∑ s ∈ (univ : Finset (Idx g 1)).powerset, F s :=
      sum_le_sum_of_subset_of_nonneg (fun _ _ => mem_powerset.mpr (subset_univ _))
        (fun _ _ _ => bessel_positive hj _ _ _ hy)
    _ = _ := by
      rw [show (∑ s ∈ (univ : Finset (Idx g 1)).powerset, F s) =
        f (y+(univ : Finset (Idx g 1)).card) from subset_telescoping _ _ _]
      congr 1
      simp [y,center,Idx]
      ring

end
end A002956.Correction
