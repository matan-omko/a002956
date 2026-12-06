import A002956.ColoredDiff
import A002956.LiftedParts

namespace A002956.LiftedParts
open Finset Sieve Differences
noncomputable section

theorem restrict_count {α : Type} [Fintype α] [DecidableEq α] {w : α → ℕ} (hw : ∀ a, 0<w a)
    (U : Finset α) (m : ℕ) :
    (Nat.card {v : Packets.Level w m // ∀ i∈U, v.val i=0} : ℝ) = R w U m := by
  let A := {v : Packets.Level w m // ∀ i∈U, v.val i=0}
  let B := restricted w m 1 U
  let e : A ≃ ↥B := {
    toFun := fun x => ⟨x.val.val,(mem_restricted w hw _ _ _ _).mpr
      ⟨x.val.property,fun i hi => Nat.lt_one_iff.mpr (x.property i hi)⟩⟩
    invFun := fun y => ⟨⟨y.val,((mem_restricted w hw _ _ _ _).mp y.property).1⟩,
      fun i hi => Nat.lt_one_iff.mp (((mem_restricted w hw _ _ _ _).mp y.property).2 i hi)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have h := Nat.card_congr e
  rw [Nat.card_eq_fintype_card (α:=↥B),Fintype.card_coe] at h
  exact congrArg (fun v : ℕ => (v:ℝ)) h

theorem restrict_empty {g q m : ℕ} (hq : 0<q) (hm : m≤q) :
    R (@size (g*q) q) ∅ m = partitionPart g m := by
  let index (i : Fin (g*q)) : Fin q × Fin g :=
    (⟨size q i - 1,by have := size_bounds hq i; omega⟩,
      ⟨i.val/q,(Nat.div_lt_iff_lt_mul hq).mpr i.isLt⟩)
  have hi : Function.Injective index := by
    intro i j he
    have hc : i.val/q = j.val/q := congrArg (fun z : Fin q × Fin g => z.2.val) he
    have hw : size q i - 1 = size q j - 1 := congrArg (fun z : Fin q × Fin g => z.1.val) he
    have hmod : i.val%q=j.val%q := by
      have h1 := Nat.mod_lt i.val hq
      have h2 := Nat.mod_lt j.val hq
      unfold size at hw
      split_ifs at hw <;> omega
    apply Fin.ext
    rw [← Nat.mod_add_div i.val q,hmod,hc,Nat.mod_add_div]
  let e := Equiv.ofBijective index ((Fintype.bijective_iff_injective_and_card index).mpr
    ⟨hi,by simp [Nat.mul_comm]⟩)
  have he (i : Fin (g*q)) : wt (e i) = size q i := Nat.sub_add_cancel (size_bounds hq i).1
  let A := restricted (@size (g*q) q) m 1 ∅
  let B := restricted (@wt g q) m 1 ∅
  have eq (x : Fin q × Fin g → ℕ) : x ∈ B ↔ x ∘ e ∈ A := by
    rw [mem_restricted wt (fun _ => Nat.succ_pos _),mem_restricted (size q) (fun i => (size_bounds hq i).1)]
    rw [Packets.mass,← Equiv.sum_comp e (fun i => wt i * x i)]
    simp only [he,Packets.mass,Function.comp_apply]
    simp
  let j (x : ↥B) : ↥A := ⟨x.val ∘ e,(eq _).mp x.property⟩
  have bij : Function.Bijective j := by
    constructor
    · intro x y h
      apply Subtype.ext
      funext i
      obtain ⟨i,rfl⟩ := e.surjective i
      exact congrFun (congrArg Subtype.val h) i
    · intro y
      let x := y.val ∘ e.symm
      have h : x ∘ e = y.val := by funext i; simp [x]
      exact ⟨⟨x,(eq x).mpr (by rw [h]; exact y.property)⟩,Subtype.ext h⟩
  have hc := Fintype.card_congr (Equiv.ofBijective j bij)
  rw [Fintype.card_coe, Fintype.card_coe] at hc
  rw [← fixed (g:=g) hm]
  exact congrArg (fun v : ℕ => (v:ℝ)) hc.symm

def backward (f : ℕ → ℝ) (r m : ℕ) :=
  ∑ j ∈ range (r+1), (-1:ℝ)^j*(Nat.choose r j:ℝ)*f (m-j)

theorem backward_step (f : ℕ → ℝ) (r m : ℕ) :
    backward f (r+1) m = backward f r m - backward f r (m-1) := by
  let t := fun r m j : ℕ => (-1:ℝ)^j*(Nat.choose r j:ℝ)*f (m-j)
  have extra : backward f r m = ∑ j ∈ range (r+1+1), t r m j := by
    rw [sum_range_succ]
    simp [t,backward]
  have he (j : ℕ) : t (r+1) m (j+1) = t r m (j+1) - t r (m-1) j := by
    unfold t
    rw [Nat.choose_succ_succ',Nat.cast_add,pow_succ,show m-(j+1) = m-1-j by omega]
    ring
  rw [extra]
  change (∑ j ∈ range (r+1+1), t (r+1) m j) = _ - ∑ j ∈ range (r+1), t r (m-1) j
  rw [sum_range_succ' (t (r+1) m),sum_range_succ' (t r m)]
  simp_rw [he]
  rw [sum_sub_distrib,show t (r+1) m 0=t r m 0 by simp [t]]
  ring

theorem avoid_count {g q : ℕ} (hq : 0<q) (U : Finset (Fin (g*q)))
    (hw : ∀ i∈U, size q i=1) {m : ℕ} (hc : U.card ≤ m) (hm : m≤q) :
    R (size q) U m = backward (partitionPart g) U.card m := by
  induction U using Finset.induction_on generalizing m with
  | empty =>
    rw [restrict_empty hq hm]
    simp [backward]
  | @insert i U hi ih =>
    have hw' := fun j hj => hw j (mem_insert_of_mem hj)
    rw [card_insert_of_not_mem hi] at hc ⊢
    have h := recurrence (w:=@size (g*q) q) (fun i => (size_bounds hq i).1) hi (m-1)
    rw [hw i (mem_insert_self _ _),Nat.sub_add_cancel (by omega)] at h
    rw [backward_step,← ih hw' (by omega : U.card≤m) hm,← ih hw' (by omega : U.card≤m-1) (by omega)]
    linarith

theorem avoid_ones {g q : ℕ} (hq : 0<q) (U : Finset (Fin (g*q)))
    (hw : ∀ i∈U, size q i=1) (hc : U.card≤q) :
    (Nat.card {v : Packets.Level (@size (g*q) q) q // ∀ i∈U, v.val i=0} : ℝ) =
    ∑ j ∈ range (U.card+1), (-1:ℝ)^j*(Nat.choose U.card j:ℝ)*partitions g (q-j) := by
  rw [restrict_count (fun i => (size_bounds hq i).1)]
  exact avoid_count hq U hw hc le_rfl

end
end A002956.LiftedParts
