import A002956.StabilizeGreedy

/-! The interface for a filled band, with its coordinate bounds. -/
namespace A002956.Shape
open Finset
variable {α G : Type*} [DecidableEq α] [AddCommGroup G]

omit [DecidableEq α] in
theorem sum_point (w : α → ℤ) (t : α → G) (V : Finset α) :
    ∑ i ∈ V, (w i,t i) = (∑ i ∈ V,w i, ∑ i ∈ V,t i) :=
  Prod.ext (by rw [Prod.fst_sum]) (by rw [Prod.snd_sum])

def Fills (w : α → ℤ) (t : α → G) (C : Finset α)
    (Γ : AddSubgroup (ℤ × G)) (a b : ℤ) : Prop :=
  ∀ x : ℤ, a≤x → x≤b → ∀ r : G, (x,r) ∈ Γ →
    ∃ U ⊆ C, U.Nonempty ∧ (∑ i ∈ U, w i) = x ∧ (∑ i ∈ U, t i) = r

omit [DecidableEq α] in
theorem bounded_coord (w : α → ℤ) (A : Finset α) (L : ℕ)
    (hw : ∀ i ∈ A, |w i| ≤ L) :
    |∑ i ∈ A, w i| ≤ (A.card:ℤ)*L := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s:=A) (f:=fun i => |w i|) (g:=fun _ => (L:ℤ)) hw

def StableBand (w : α → ℤ) (t : α → G) (Y : Finset α) (L cost bound rounds : ℕ) : Prop :=
  ∃ (K : AddSubgroup (ℤ × G)) (C X : Finset α) (lo hi : ℤ) (d : ℕ),
    0<K.index ∧ K.index≤bound ∧ 0<d ∧ ((d:ℤ),0)∈K ∧ C⊆Y ∧ C.card≤cost ∧
    X⊆Y \ C ∧ (Y \ X).card≤rounds*cost ∧ (∀ i∈X, (w i,t i)∈K) ∧
    2*((L:ℤ)+1)+2*d < hi-lo ∧ Fills w t C K lo hi ∧ |lo| ≤ (cost:ℤ)*L ∧ |hi| ≤ (cost:ℤ)*L

end A002956.Shape
