import A002956.VerticalPopular
import A002956.VerticalGrow

namespace A002956.Vertical
open Finset
variable {G : Type*} [AddCommGroup G]

theorem generators (P : Finset G) (H : AddSubgroup G) (he : H=AddSubgroup.closure (P:Set G))
    (V : Finset H) (hv : ∀ y : H, y∈V ↔ (y:G)∈P) :
    ∀ y : H, y∈AddSubgroup.closure (V:Set H) := by
  let T := AddSubgroup.closure (V:Set H)
  have h : H ≤ T.map H.subtype := by
    conv_lhs => rw [he]
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    have hxH : x∈H := by rw [he]; exact AddSubgroup.subset_closure hx
    exact ⟨⟨x,hxH⟩,AddSubgroup.subset_closure ((hv _).mpr hx),rfl⟩
  intro y
  obtain ⟨z,hz,e⟩ := h y.property
  exact (show z=y from Subtype.ext e) ▸ hz

end A002956.Vertical
