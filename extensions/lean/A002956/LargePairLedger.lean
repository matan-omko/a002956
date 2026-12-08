import A002956.LargePairLedgerSweep

namespace A002956.ProfileRow
open Balance Finset
noncomputable section
variable {g b : ℕ} {Y : ℕ → ZMod g → Prop}

namespace LedgerEval

def unpack (v : Ledger g b) : Vec g b := fun i => (v i).val

theorem unpack_ne (v : Ledger g b) : unpack v ≠ 0 ↔ v ≠ 0 := by
  apply not_congr
  constructor
  · exact fun h => funext fun i => Fin.ext (congrFun h i)
  · rintro rfl; rfl

theorem valid_iff (v : Ledger g b) :
    Admissible Y v ↔ safe Y (unpack v) ∧ mass (unpack v) = b := by
  constructor
  · rintro ⟨h,p⟩
    refine ⟨?_,h⟩
    intro u hu hn
    let w : Ledger g b := fun i => ⟨u i,lt_of_le_of_lt (hu i) (v i).isLt⟩
    exact p w (fun i => hu i) ((unpack_ne w).mp hn)
  · rintro ⟨p,h⟩
    exact ⟨h,fun w hw hn => p (unpack w) (fun i => hw i) ((unpack_ne w).mpr hn)⟩

theorem card_eq (Y : ℕ → ZMod g → Prop) (b : ℕ) :
    Nat.card {v : Ledger g b // Admissible Y v} = Nat.card (Tail Y 0 (slots g b)) := by
  let f : {v : Ledger g b // Admissible Y v} → Tail Y 0 (slots g b) :=
    fun v => ⟨unpack v.val,by
      rw [zero_add]
      obtain ⟨h,p⟩ := (valid_iff v.val).mp v.property
      refine ⟨h,p,fun i => Nat.le_of_lt_succ (v.val i).isLt,?_⟩
      rintro ⟨a,c⟩ hh
      exact False.elim (hh (List.mem_product.mpr ⟨List.mem_finRange a,List.mem_finRange c⟩))⟩
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro a b h
    exact Subtype.ext (funext fun i => Fin.ext (congrFun (congrArg Subtype.val h) i))
  · intro w
    have hp := w.property
    rw [zero_add] at hp
    let v : Ledger g b := fun i => ⟨w.val i,Nat.lt_succ_of_le (hp.2.2.1 i)⟩
    exact ⟨⟨v,(valid_iff v).mpr ⟨hp.1,hp.2.1⟩⟩,Subtype.ext rfl⟩

theorem bad_zero (Y : ℕ → ZMod g → Prop) (b m c : ℕ) :
    bad Y (0 : Vec g b) m c ↔ Y m (-(c:ZMod g)) := by
  constructor
  · rintro ⟨u,h,he⟩
    have hz := le_antisymm h (show (0 : Vec g b)≤u from fun i => Nat.zero_le _)
    simpa [hz,mass,Packets.mass,tint,Transfer.color] using he
  · intro h
    exact ⟨0,le_rfl,by simpa [mass,Packets.mass,tint,Transfer.color] using h⟩

end LedgerEval
open LedgerEval

theorem ledger_certificate {X : ℕ → ℕ → Bool}
    (hx : ∀ m c : ℕ, X m c=true ↔ Y m (-(c:ZMod g))) :
    ledgerScore g b Y = (ledgerCompute g b X:ℝ) := by
  have hz : safe Y (0 : Vec g b) := by
    intro u hu hn
    exact False.elim (hn (le_antisymm hu (fun _ => Nat.zero_le _)))
  have hL : (slots g b).Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
  unfold ledgerScore ledgerCompute
  rw [card_eq Y b,sweep_correct Y _ hL 0 b X hz (fun _ => Nat.zero_le _)
    (fun _ _ => rfl) (by simp [LedgerEval.mass,Packets.mass])
    (fun m c => (hx m c).trans (bad_zero Y b m c).symm)]

end
end A002956.ProfileRow
