import Mathlib

namespace A002956.Vertical
variable {α G : Type*}

def Distinct (Y : Finset α) (w : α → ℤ) (t : α → G) : Prop :=
  ∀ i ∈ Y, ∀ j ∈ Y, w i=w j → t i=t j → i=j

end A002956.Vertical
