import A002956.StabilizeTrim

namespace A002956.Shape
open Finset
noncomputable section
variable {α G : Type*} [DecidableEq α] [AddCommGroup G] [Finite G]
  {w : α → ℤ} {t : α → G} {A Y : Finset α} {u : ℤ} {d m L : ℕ} {z : G}
  {H : AddSubgroup G} {Γ : AddSubgroup (ℤ × G)}
  {cost bound rounds : ℕ}

def HasRun (w : α → ℤ) (t : α → G) (Y : Finset α) (L cost bound : ℕ) : Prop :=
  ∃ (H : AddSubgroup G) (A : Finset α) (u : ℤ) (z : G) (d m : ℕ),
    A ⊆ Y ∧ A.card + d*H.index ≤ cost ∧ d*H.index ≤ bound ∧
    0<d ∧ 10*H.index*(L+1)<m ∧ FullRun w t H A u z d m

def StableBand (w : α → ℤ) (t : α → G) (Y : Finset α) (L cost bound rounds : ℕ) : Prop :=
  ∃ (K : AddSubgroup (ℤ × G)) (C X : Finset α) (lo hi : ℤ) (d : ℕ),
    0<K.index ∧ K.index≤bound ∧ 0<d ∧ ((d:ℤ),0)∈K ∧ C⊆Y ∧ C.card≤cost ∧
    X⊆Y \ C ∧ (Y \ X).card≤rounds*cost ∧ (∀ i∈X, (w i,t i)∈K) ∧
    2*((L:ℤ)+1)+2*d < hi-lo ∧ Fills w t C K lo hi ∧ |lo| ≤ (cost:ℤ)*L ∧ |hi| ≤ (cost:ℤ)*L

omit [DecidableEq α] [Finite G] in
theorem run_bounds (ap : FullRun w t H A u z d m) (hs : A.card≤cost)
    (hw : ∀ i ∈ A, |w i|≤L) (k : ℕ) (hk : k≤m) :
    |u+(d:ℤ)*k| ≤ (cost:ℤ)*L := by
  obtain ⟨V,hV,_,he,_⟩ := ap k hk z (by rw [sub_self]; exact H.zero_mem)
  rw [← he]
  apply (bounded_coord w V L (fun i h => hw i (hV h))).trans
  exact_mod_cast Nat.mul_le_mul_right L ((card_le_card hV).trans hs)

omit [DecidableEq α] [Finite G] in
theorem index_growth {K Γ : AddSubgroup (ℤ × G)} (h : K≤Γ) (hp : 0<K.index) (hne : K≠Γ) :
    2*Γ.index≤K.index := by
  have he := AddSubgroup.relindex_mul_index h
  have ht : 0<K.relindex Γ := Nat.pos_of_mul_pos_right (he.symm ▸ hp : 0<K.relindex Γ*Γ.index)
  have hn : K.relindex Γ ≠ 1 := fun e => hne (le_antisymm h (AddSubgroup.relindex_eq_one.mp e))
  exact (Nat.mul_le_mul_right Γ.index (show 2≤K.relindex Γ by omega)).trans_eq he

theorem one_stage (ap : HasRun w t Y L cost bound)
    (hw : ∀ i ∈ Y, |w i|≤L) (points : ∀ i ∈ Y, (w i,t i) ∈ Γ) :
    StableBand w t Y L cost bound 1 ∨
    ∃ (K : AddSubgroup (ℤ × G)) (X : Finset α), X⊆Y ∧ Y.card≤X.card+cost ∧
      (∀ i∈X, (w i,t i)∈K) ∧ 2*Γ.index≤K.index ∧ 0<K.index ∧ K.index≤bound := by
  obtain ⟨H,A,u,z,d,m,hA,hcost,hb,hd,hm,p⟩ := ap
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨E,hE,hsmall,K,hk,reps⟩ := greedy (fun i => cyl H d (w i,t i)) (Y \ A)
  rw [cyl_card] at hsmall
  let Δ := K.comap (cyl H d)
  have idx : Δ.index = K.index := K.index_comap_of_surjective (cyl_surj H d)
  have hp : 0<Δ.index := idx.symm ▸ Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have hi : Δ.index ≤ bound := by
    rw [idx]
    have he := Nat.le_of_dvd (Nat.card_pos (α:=ZMod d × (G ⧸ H))) K.index_dvd_card
    rw [cyl_card] at he; exact he.trans hb
  have sep : Disjoint A E := disjoint_left.mpr (fun _ ha he => (mem_sdiff.mp (hE he)).2 ha)
  have ee : E ⊆ Y := hE.trans sdiff_subset
  have le : Δ ≤ Γ := preimage_le p (by omega) (fun i h => points i (hA h))
    (fun i h => points i (ee h)) reps
  let C := A ∪ E
  let X := Y \ C
  have sub : C ⊆ Y := union_subset hA ee
  have nc : C.card ≤ cost := (card_union_le A E).trans (by omega)
  have hx : ∀ i∈X, (w i,t i) ∈ Δ := by
    intro i h
    obtain ⟨hy,hc⟩ := mem_sdiff.mp h
    exact hk i (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy,fun a => hc (mem_union_left _ a)⟩,
      fun e => hc (mem_union_right _ e)⟩)
  by_cases eq : Δ=Γ
  · left
    let a : ℤ := u+↑(d*H.index*L : ℕ)
    let b : ℤ := u+(d:ℤ)*m-↑(d*H.index*L : ℕ)
    have hor : ((d:ℤ),(0:G)) ∈ Δ := by
      apply AddSubgroup.mem_comap.mpr
      rw [cyl_kernel.mpr ⟨dvd_refl _,H.zero_mem⟩]
      exact K.zero_mem
    have base : (u,z) ∈ Δ := by
      rw [eq]
      simpa using full_in p (fun i h => points i (hA h)) 0 (by omega) z
        (by rw [sub_self]; exact H.zero_mem)
    have len : 2*((L:ℤ)+1)+2*d < b-a := trimmed_width hd hm _
    have hc : (Y \ X).card≤1*cost := by
      have ss : Y \ X ⊆ C := by
        intro i h
        exact of_not_not (fun e => (mem_sdiff.mp h).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,e⟩))
      simpa using (card_le_card ss).trans nc
    refine ⟨Δ,C,X,a,b,d,hp,hi,hd,hor,sub,nc,Subset.rfl,hc,hx,len,
      fill_stable p hd sep hsmall.le (fun i h => hw i (ee h)) reps base,?_⟩
    have aux := run_bounds p (show A.card≤cost by omega) (fun i h => hw i (hA h))
    have low := (abs_le.mp (aux 0 (by omega))).1
    have high := (abs_le.mp (aux m le_rfl)).2
    simp only [Nat.cast_zero,mul_zero,add_zero] at low
    unfold a b at len ⊢
    constructor <;> rw [abs_le] <;> omega
  · right
    have size : X.card + C.card = Y.card := card_sdiff_add_card_eq_card sub
    exact ⟨Δ,X,sdiff_subset,by omega,hx,index_growth le hp eq,hp,hi⟩

end
end A002956.Shape
