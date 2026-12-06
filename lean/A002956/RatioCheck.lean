import A002956.Ratio
import A002956.Prefix

namespace A002956.Ratio
open Finset
private def b2 : (ZMod 43)ˣ := ⟨2,22,by decide,by decide⟩
private def b3 : (ZMod 43)ˣ := ⟨3,29,by decide,by decide⟩
private def b6 : (ZMod 43)ˣ := ⟨6,36,by decide,by decide⟩
private def b7 : (ZMod 43)ˣ := ⟨7,37,by decide,by decide⟩
private def b23 : (ZMod 43)ˣ := ⟨23,15,by decide,by decide⟩


open PrimeTies Prefix Multiset

def labels (P : Multiset (ZMod 43)ˣ) : Multiset ℕ := P.map fun u => u.val.val

private def sample (a b : (ZMod 43)ˣ) : Multiset (ZMod 43)ˣ :=
  b ::ₘ b ::ₘ a ::ₘ a ::ₘ 1 ::ₘ 1 ::ₘ 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem obstruction :
  ∃ (P Q T : Multiset (ZMod 43)ˣ),
    (∀ R ∈ ({P,Q} : Finset _), (labels R).sum = 20 ∧ R.card = 6 ∧ peak R = 2 ∧
      ties R = 3 ∧ Split (labels (R+T)) (labels R) ∧ Memo.Atom (reduce 43 (labels (R+T)))) ∧
    1 ∈ pick (fun u => u.val.val) (top (P+T)) ∧ 1 ∉ pick (fun u => u.val.val) (top (Q+T)) := by
  refine ⟨sample b2 b7,sample b3 b6,{b23},?_,by decide +kernel⟩
  simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
  constructor <;> refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  all_goals
    first
    | apply atom_exact
      case hm => decide
      case he => decide +kernel
    |
      refine ⟨?_,{23},?_,?_⟩
      · simp only [labels,sample,Multiset.map_cons,Multiset.map_zero]
        repeat' apply Complete.cons
        all_goals first | exact complete_zero | decide +kernel
      · simp only [labels,Multiset.map_add,Multiset.map_singleton]
        rfl
      · simp only [Multiset.mem_singleton]
        rintro x rfl
        decide +kernel
  all_goals
      simp only [labels,sample,Multiset.add_cons,Multiset.cons_add,Multiset.add_zero,
        Multiset.map_cons, Multiset.map_zero,Multiset.mem_cons,Multiset.zero_add,
        Multiset.singleton_add,Multiset.map_singleton,Multiset.mem_singleton]
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
end A002956.Ratio
