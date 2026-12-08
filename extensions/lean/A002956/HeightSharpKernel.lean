import A002956.HeightSharpCaps
import A002956.DeepPointed

/-! Reachability of the empty sum makes the zero-mass part of each ledger
a zero-sum-free sequence. Encoding its cumulative counts costs at most 4^g. -/
namespace A002956.Deep
open Finset Transfer DeepProfile ProfileRow LiftedParts
noncomputable section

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

/-- Adjoin the unused mass plus one as an initial part. Each color is then
encoded by a composition of b+1, and removing the first part recovers it. -/
private def profileParts {b : ℕ} (v : Fin b → ℕ) : Multiset ℕ :=
  ∑ i : Fin b, Multiset.replicate (v i) (i.val+1)

private theorem profileParts_count {b : ℕ} (v : Fin b → ℕ) (i : Fin b) :
    (profileParts v).count (i.val+1) = v i := by
  simp [profileParts, Multiset.count_sum', Multiset.count_replicate, Fin.val_inj]

private def padded {b : ℕ} (v : Fin b → ℕ) (hv : ∑ i, (i.val+1)*v i ≤ b) :
    Composition (b+1) := by
  let p := profileParts v
  have h : p.sum ≤ b := by
    change Multiset.sumAddMonoidHom (∑ i : Fin b, Multiset.replicate (v i) (i.val+1)) ≤ b
    rw [map_sum]
    simpa [Multiset.sumAddMonoidHom, Multiset.sum_replicate, mul_comm] using hv
  refine ⟨(b+1-p.sum)::p.toList, ?_, ?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with he|he
    · omega
    rw [Multiset.mem_toList,show p = profileParts v from rfl,profileParts,Finset.mem_sum] at he
    obtain ⟨j,_,hj⟩ := he
    rw [Multiset.eq_of_mem_replicate hj]
    omega
  · rw [List.sum_cons, Multiset.sum_toList, Nat.sub_add_cancel (by omega)]

private theorem padded_inj {b : ℕ} (v w : Fin b → ℕ) (hv hw)
    (h : padded v hv = padded w hw) : v = w := by
  have h' := congrArg (fun c => (c.blocks.tail : Multiset ℕ)) h
  simp only [padded,List.tail_cons,Multiset.coe_toList] at h'
  funext i
  rw [←profileParts_count v i,←profileParts_count w i,h']

theorem height_ledger_zero {g b L : ℕ} (hg : 0 < g)
    (hbg : b*g ≤ L) (s : ℕ → ZMod g → Prop) (hs : s 0 0) :
    |ledgerScore g b s| ≤ (4:ℝ)^g * 2^L := by
  let V := {v : Balance.Ledger g b // Admissible s v}
  let k (v : V) (c : Fin g) (i : Fin b) := (v.val (i.succ,c)).val
  have hk (v : V) (c : Fin g) : ∑ i, (i.val+1)*k v c i ≤ b := by
    have hm := v.property.1
    rw [tagMass,Fintype.sum_prod_type,Fin.sum_univ_succ] at hm
    refine le_trans ?_ ((Nat.le_add_left _ _).trans_eq hm)
    exact Finset.sum_le_sum (fun i _ => single_le_sum
      (f:= fun d : Fin g => i.succ.val*(v.val (i.succ,d)).val)
      (fun _ _ => Nat.zero_le _) (mem_univ c))
  let f : V → KernelCode g × (Fin g → Composition (b+1)) := fun v =>
    (⟨_,DeepPointed.length_lt hg (free_kernel hs v.property)⟩, fun c => padded (k v c) (hk v c))
  have h := Nat.card_le_card_of_injective f (by
    intro v w he
    apply Subtype.ext
    funext ⟨j,i⟩
    apply Fin.ext
    cases j using Fin.cases with
    | zero => exact congrFun (congrArg (fun p => p.1.val) he) i
    | succ a =>
      exact congrFun (padded_inj (k v i) (k w i) (hk v i) (hk w i)
        (congrFun (congrArg Prod.snd he) i)) a)
  rw [Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card (α:=Composition (b+1)),
    composition_card,Nat.card_eq_fintype_card (α:=Fin g),Fintype.card_fin,Nat.add_sub_cancel,
    ←pow_mul] at h
  have hu := h.trans (Nat.mul_le_mul (kernel_card g) (Nat.pow_le_pow_right (by decide : 0 < 2) hbg))
  rw [ledgerScore,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hu

end
end A002956.Deep
