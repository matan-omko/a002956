import A002956.ProfileRowLift

namespace A002956.Transfer
open Finset LiftedParts ProfileRow
noncomputable section

/-- Re-indexing the finite difference recursion only needs the weights,
caps, and state updates on the list. -/
theorem evaluate_map {α β σ : Type} (e : α → β) (w cap : β → ℕ)
    (step : β → σ → σ) (score : σ → ℝ) (f : ℕ → ℝ) (L : List α) (s : σ) (m : ℕ) :
    evaluate w cap step score f (L.map e) s m =
    evaluate (fun i => w (e i)) (fun i => cap (e i)) (fun i => step (e i)) score f L s m := by
  induction L generalizing s m with
  | nil => rfl
  | cons i L ih =>
    simp only [List.map_cons,evaluate,ih]

theorem reaches_zero {α : Type} [Fintype α] {g : ℕ} (b : ℕ) (w : α → ℕ)
    (C : α → ZMod g) :
    reaches b w C 0 = (fun m r => m=0 ∧ r=0) := by
  funext m r
  simp [reaches,nonpos_iff_eq_zero,Packets.mass,color,eq_comm (a:=0)]
  aesop

/-- The positive letters that can affect a test of mass at most b admit
a fixed q-independent ordering by size and color. -/
theorem transport (g q b : ℕ) (hb : b < q) (score : (ℕ → ZMod g → Prop) → ℝ) :
    (∑ v ∈ level (size q) q, score (reaches b (size q) (shade g q) v)) =
      evaluate (fun i : Fin b × Fin g => i.1.val+1) (fun i => b/(i.1.val+1))
        (fun i => addPair b (i.1.val+1) (i.2.val : ZMod g)) score (partitionPart g)
        ((List.finRange b).product (List.finRange g)) (fun m r => m=0 ∧ r=0) q := by
  have hq : 0<q := by omega
  let e : Fin b × Fin g → Fin (g*q) := fun i => ⟨i.1.val+1+q*i.2.val,by
    have ht : i.1.val+1<q := by omega
    have hh := Nat.mul_le_mul_left q i.2.isLt
    rw [Nat.mul_succ] at hh
    rw [Nat.mul_comm g]
    omega⟩
  have mod_e (i : Fin b × Fin g) : (e i).val%q = i.1.val+1 := by
    dsimp only [e]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : i.1.val+1<q)]
  have div_e (i : Fin b × Fin g) : (e i).val/q = i.2.val := by
    dsimp only [e]
    rw [Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt (by omega : i.1.val+1<q),zero_add]
  have size_e (i : Fin b × Fin g) : size q (e i) = i.1.val+1 := by
    simp [size,mod_e]
  have shade_e (i : Fin b × Fin g) : shade g q (e i) = (i.2.val:ZMod g) := by
    simp [shade,div_e]
  have ei : Function.Injective e := by
    intro i j hij
    apply Prod.ext
    · exact Fin.ext (Nat.add_right_cancel (show i.1.val+1=j.1.val+1 by rw [←mod_e,←mod_e,hij]))
    · exact Fin.ext (by rw [←div_e,←div_e,hij])
  let L := (List.finRange b).product (List.finRange g)
  have hn : (L.map e).Nodup :=
    ((List.nodup_finRange b).product (List.nodup_finRange g)).map ei
  have ha (i : Fin (g*q)) (hi : size q i≤b) : i∈L.map e := by
    have hp : 0 < i.val%q ∧ i.val%q≤b := by unfold size at hi; split at hi <;> omega
    let j : Fin b × Fin g := (⟨i.val%q-1,by omega⟩,⟨i.val/q,(Nat.div_lt_iff_lt_mul hq).mpr i.isLt⟩)
    refine List.mem_map.mpr ⟨j,List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,Fin.ext ?_⟩
    dsimp only [e,j]
    rw [Nat.sub_add_cancel hp.1,Nat.mod_add_div]
  rw [reachable_transfer hq b (shade g q) score (L.map e) hn ha, evaluate_map, reaches_zero]
  simp only [size_e,shade_e,L]

end
end A002956.Transfer
