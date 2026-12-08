import A002956.ProfileRowPass

namespace A002956.ProfileRow
open Balance LiftedParts Finset Transfer
noncomputable section
variable {g b q : ℕ}

theorem finite_lows (hq : 0<q) (g b : ℕ) (X : ℕ → ZMod g → Prop) :
    Finite {l : Counts (g*q) // ValidLow g b q X l} := by
  let f (l : {l : Counts (g*q) // ValidLow g b q X l}) : Ledger g b :=
    Classical.choose (l.property.bounded hq)
  apply Finite.of_injective f
  intro x y h
  have hx : Reads hq (f x) x.val := Classical.choose_spec (x.property.bounded hq)
  have hy : Reads hq (f y) y.val := Classical.choose_spec (y.property.bounded hq)
  rw [h] at hx
  apply Subtype.ext
  funext i
  by_cases hp : 0<rep q i.val
  · rw [x.property.low i hp,y.property.low i hp]
  by_cases hh : -(b:ℤ)≤rep q i.val
  · exact ((hx i (by omega)).1 hh).symm.trans ((hy i (by omega)).1 hh)
  · rw [(hx i (by omega)).2 (by omega),(hy i (by omega)).2 (by omega)]

abbrev Top (g b q : ℕ) := ↥(level (@size (g*(q+b)) (q+b)) (q+b))
abbrev Bottom (p : Top g b q) :=
  {l : Counts (g*q) // ValidLow g b q (seen g b q p.val) l}

def decompose (room : 2*b<q) (x : Full g b q) : Σ p : Top g b q, Bottom p :=
  ⟨⟨x.val.2,(mem_level (fun i => (size_bounds (by omega : 0<q+b) i).1) _ _).mpr x.property.mass⟩,
    ⟨rest q x.val.1,valid_of_checks room x.property⟩⟩

def compose (room : 2*b<q) (x : Σ p : Top g b q, Bottom p) : Full g b q :=
  ⟨(x.2.val + trim (by omega : 0<q) b x.1.val,x.1.val),
    checks_of_valid _ room
      ((mem_level (fun i => (size_bounds (by omega : 0<q+b) i).1) _ _).mp x.1.property)
      x.2.property⟩

theorem split_count (room : 2*b<q) (g : ℕ) :
    (count g b q:ℝ) =
      ∑ p ∈ level (@size (g*(q+b)) (q+b)) (q+b), score g b q (seen g b q p) := by
  classical
  have hq : 0<q := by omega
  have hf (x : Full g b q) : compose room (decompose room x)=x := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change rest q x.val.1 + trim hq b x.val.2=x.val.1
    have he : trim hq b x.val.2 = positive q x.val.1 := by
      funext i
      by_cases hi : 0<rep q i.val
      · simp [trim,positive,hi,x.property.matchPos hq i hi]
      · simp [trim,positive,hi]
    rw [he,LiftedParts.split]
  have hb (x : Σ p : Top g b q, Bottom p) : decompose room (compose room x)=x := by
    obtain ⟨p,l⟩ := x
    exact congrArg (Sigma.mk p) (show (decompose room (compose room ⟨p,l⟩)).2=l from
      Subtype.ext (rest_trim hq l.property.low p.val))
  let e : Full g b q ≃ Σ p : Top g b q, Bottom p := ⟨decompose room,compose room,hf,hb⟩
  letI : ∀ p : Top g b q, Finite (Bottom p) := fun _ => finite_lows hq _ _ _
  rw [count,Nat.card_congr e,Nat.card_sigma,Nat.cast_sum,
    ← Finset.sum_coe_sort _ (fun p => score g b q (seen g b q p))]
  rfl

end
end A002956.ProfileRow
