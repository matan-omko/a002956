import A002956.StabilizeStage
namespace A002956.Shape
open Finset
noncomputable section
variable {α G : Type*} [DecidableEq α] [AddCommGroup G] [Finite G]
  {w : α → ℤ} {t : α → G} {Y : Finset α} {L cost bound rounds : ℕ}

/-- An index can double only logarithmically often. Every unsuccessful
stage consumes at most cost labels. At the stable stage both endpoints
lie within cost*L and every compatible point between them is realized. -/
theorem stabilize (hw : ∀ i ∈ Y, |w i|≤L) (hb : 0<bound) (hs : bound < 2^rounds)
    (run : ∀ V ⊆ Y, Y.card≤V.card+rounds*cost → HasRun w t V L cost bound) :
    StableBand w t Y L cost bound rounds := by
  have descend (k : ℕ) : ∀ (V : Finset α) (Γ : AddSubgroup (ℤ × G)), V⊆Y →
      Y.card+k*cost ≤ V.card+rounds*cost → (∀ i∈V, (w i,t i)∈Γ) →
      Γ.index≤bound → bound<2^k*Γ.index → StableBand w t Y L cost bound rounds := by
    induction k with
    | zero =>
      intro V Γ _ _ _ hi hj
      rw [pow_zero,one_mul] at hj
      omega
    | succ k ih =>
      intro V Γ sub size mem hi hj
      rw [Nat.succ_mul] at size
      have ap := run V sub (by omega)
      rcases one_stage ap (fun i h => hw i (sub h)) mem with fin|sm
      · obtain ⟨K,C,X,a,b,d,hp,hd,hg,hh,hC,hc,hX,hx,hk,len,fill,hlo,hhi⟩ := fin
        have xsub : X ⊆ V := hX.trans sdiff_subset
        have ha := card_sdiff_add_card_eq_card xsub
        have hb' := card_sdiff_add_card_eq_card (xsub.trans sub)
        rw [one_mul] at hx
        refine ⟨K,C,X,a,b,d,hp,hd,hg,hh,hC.trans sub,hc,?_,by omega,hk,len,fill,hlo,hhi⟩
        intro i h
        obtain ⟨v,e⟩ := mem_sdiff.mp (hX h)
        exact mem_sdiff.mpr ⟨sub v,e⟩
      · obtain ⟨K,X,hX,loss,hK,grow,_,cap⟩ := sm
        apply ih X K (hX.trans sub) (by omega) hK cap
        rw [pow_succ,mul_assoc] at hj
        exact hj.trans_le (Nat.mul_le_mul_left _ grow)
  apply descend rounds Y ⊤ (Subset.refl _) le_rfl (fun _ _ => AddSubgroup.mem_top _)
  · simpa using hb
  · simpa using hs

end
end A002956.Shape
