import A002956.ShearDefs
import A002956.DefectSignCore

namespace A002956.Shear
open Finset
noncomputable section
variable {R : Type*} [CommRing R] {g b : ℕ} (z : R)

theorem wt_sum (i : Idx g b) : (∑ k : Fin (b/(i.1.val+1)+1), wt z i k.val) = 1 :=
  Cubic.wt_sum z i.1

theorem all_wt (g b : ℕ) : (∑ x : Pos g b, ∏ i, wt z i (x i).val) = 1 := by
  rw [← Fintype.prod_sum (fun i : Idx g b => fun k : Fin (b/(i.1.val+1)+1) => wt z i k.val)]
  simp [wt_sum]

private abbrev Cap (i : Idx g b) := Fin (b/(i.1.val+1)+1)

private def swapAt (i : Idx g b) : (Cap i × Pos g b) ≃ (Cap i × Pos g b) :=
  Equiv.mk (fun p => (p.2 i, Function.update p.2 i p.1))
    (fun p => (p.2 i, Function.update p.2 i p.1))
    (fun p => by simp) (fun p => by simp)

/-- Resampling one coordinate of a product of geometric weights. -/
theorem wt_update (i : Idx g b) (f : Pos g b → R) :
    (∑ k : Fin (b/(i.1.val+1)+1), wt z i k.val *
      ∑ x : Pos g b, (∏ j, wt z j (x j).val) * f (Function.update x i k)) =
    ∑ x : Pos g b, (∏ j, wt z j (x j).val) * f x := by
  conv_rhs => rw [← one_mul (∑ x : Pos g b, _),← wt_sum z i,sum_mul]
  simp only [mul_sum]
  let F (p : Cap i × Pos g b) := wt z i p.1.val *
    ((∏ j, wt z j (p.2 j).val) * f (Function.update p.2 i p.1))
  let G (p : Cap i × Pos g b) := wt z i p.1.val *
    ((∏ j, wt z j (p.2 j).val) * f p.2)
  rw [← Fintype.sum_prod_type F,← Fintype.sum_prod_type G]
  refine Fintype.sum_equiv (swapAt i) _ _ ?_
  rintro ⟨k,x⟩
  change wt z i k.val * ((∏ j, wt z j (x j).val) * f (Function.update x i k)) =
    wt z i (x i).val * ((∏ j, wt z j (Function.update x i k j).val) * f (Function.update x i k))
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j =>
    wt z j (Function.update x i k j).val) (mem_univ i), Function.update_self]
  have he : (∏ j ∈ univ.erase i, wt z j (Function.update x i k j).val) =
      ∏ j ∈ univ.erase i, wt z j (x j).val := by
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he]
  ring

open Transfer ProfileRow Balance
open Cubic (horner)
private theorem horner_add (u v : List ℤ) :
    horner z (sumPoly u v) = horner z u + horner z v := by
  induction u generalizing v with
  | nil => simp [sumPoly,horner]
  | cons a u ih =>
    cases v with
    | nil => simp [sumPoly,horner]
    | cons b v => rw [sumPoly,horner,horner,horner,ih,Int.cast_add]; ring

private theorem horner_shift (u : List ℤ) (d : ℕ) :
    horner z (shiftPoly d u) = z^d * horner z u := by
  unfold shiftPoly
  induction d with
  | zero => simp
  | succ d ih => simp [List.replicate_succ,horner,ih,pow_succ',mul_assoc]

private theorem horner_neg (u : List ℤ) :
    horner z (u.map Neg.neg) = -horner z u := by
  induction u with
  | nil => simp [horner]
  | cons a u ih => simp [horner,ih,neg_add,add_comm]

private theorem horner_comb (p : ℕ → List ℤ) (a j : ℕ) :
    horner z (Transfer.combine j p a) =
    (∑ k ∈ range a, z^(j*k)*(1-z^j)*horner z (p k)) + z^(j*a)*horner z (p a) := by
  induction a with
  | zero => simp [Transfer.combine]
  | succ a ih =>
    rw [Transfer.combine,horner_add,horner_shift,polyDiff,horner_add,horner_neg,
      ih,sum_range_succ,Nat.mul_comm (a+1),Nat.mul_succ,pow_add]
    ring

private theorem horner_chain (p : ℕ → List ℤ) (i : Idx g b) :
    horner z (chain (i.1.val+1) p (b/(i.1.val+1))).1 =
    ∑ k : Fin (b/(i.1.val+1)+1), wt z i k.val * horner z (p k.val) := by
  rw [chain_spec,Fin.sum_univ_castSucc]
  simp only [wt,Cubic.wt,Fin.coe_castSucc,Fin.isLt,↓reduceIte,Fin.val_last,lt_self_iff_false,mul_one]
  rw [horner_comb,Fin.sum_univ_eq_sum_range
    (fun k => z^((i.1.val+1)*k)*(1-z^(i.1.val+1))*horner z (p k))]

private def put (i : Idx g b) := addPair b (i.1.val+1) (i.2.val:ZMod g)

variable [NeZero g]

private theorem horner_run (L : List (Idx g b)) (hn : L.Nodup)
    {X : ℕ → ℕ → Bool} {Y : ℕ → ZMod g → Prop}
    (h : ∀ m c : ℕ, X m c=true ↔ Y m (-(c:ZMod g))) :
    horner z (rowRun g b L X) = ∑ x : Pos g b, (∏ i, wt z i (x i).val) *
      (Nat.card {v : Ledger g b // Admissible (run put L (fun i => (x i).val) Y) v} : R) := by
  induction L generalizing X Y with
  | nil =>
    have he := ledger_certificate (b:=b) h
    unfold ledgerScore at he
    have hc : Nat.card {v : Ledger g b // Admissible Y v} = ledgerCompute g b X := by
      exact_mod_cast he
    simp only [rowRun,horner,Int.cast_natCast,mul_zero,add_zero,run,hc,
      ← sum_mul,all_wt,one_mul]
  | cons i L ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    rw [rowRun]
    split
    · next hf =>
      rw [horner]
      symm
      refine sum_eq_zero ?_
      intro x _
      have hf' : ∀ c, run put (i::L) (fun j => (x j).val) Y b c := by
        suffices H : ∀ (l : List (Idx g b)) (T : ℕ → ZMod g → Prop), (∀ c, T b c) →
            ∀ c, run put l (fun j => (x j).val) T b c from H _ _ (fullBool_correct h hf.2)
        intro l
        induction l with
        | nil => exact fun T hT => hT
        | cons j l il =>
          intro T hT
          rw [run]
          apply il
          suffices H : ∀ k : ℕ, ∀ c, ((put j)^[k] T) b c from H _
          intro k
          induction k with
          | zero => exact hT
          | succ k ik => rw [Function.iterate_succ_apply']; exact addPair_full _ _ ik
      have he := ledgerScore_full hf.1 hf'
      unfold ledgerScore at he
      have hc := Nat.cast_eq_zero.mp he
      rw [hc,Nat.cast_zero,mul_zero]
    · rw [horner_chain z _ i]
      rw [← wt_update z i (fun x => (Nat.card {v : Ledger g b //
        Admissible (run put (i::L) (fun j => (x j).val) Y) v} : R))]
      refine sum_congr rfl ?_
      intro k _
      have hk := iterate_compat (b:=b) (i.1.val+1) i.2.val k.val h
      rw [ih hn hk]
      congr 1
      refine sum_congr rfl ?_
      intro x _
      rw [run, Function.update_self]
      have he : run put L (fun j => (Function.update x i k j).val) =
          run put L (fun j => (x j).val) := by
        funext s
        apply run_eq
        intro j hj
        rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
      rw [he]
      rfl

/-- The g-colour numerator is the product-geometric average of the
number of legal negative ledgers. Valid over any commutative ring. -/
theorem horner_row (b : ℕ) :
    horner z (rowPoly g b) = ∑ x : Pos g b, weight z x *
      (Nat.card {v : Ledger g b // Admissible (reach x) v} : R) := by
  let w (i : Idx g b) := i.1.val+1
  let C (i : Idx g b) := (i.2.val:ZMod g)
  have h : ∀ m c : ℕ, initialBool g m c=true ↔ reaches b w C 0 m (-(c:ZMod g)) := by
    intro m c
    rw [initialBool_correct]
    constructor
    · rintro ⟨rfl,he⟩
      exact ⟨Nat.zero_le _,0,le_rfl,by simp [Packets.mass],by simp [he,color]⟩
    · rintro ⟨_,u,hu,hm,hc⟩
      have he : u=0 := le_antisymm hu (fun i => Nat.zero_le _)
      exact ⟨by simpa [he,Packets.mass] using hm.symm,by simpa [he,color] using hc.symm⟩
  let L := (List.finRange b).product (List.finRange g)
  have hn : L.Nodup := (List.nodup_finRange b).product (List.nodup_finRange g)
  rw [rowPoly,horner_run z _ hn h]
  refine sum_congr rfl ?_
  intro x _
  have he : run put L (fun i => (x i).val) (reaches b w C 0) = reach x := by
    unfold put
    rw [run_reach b w C _ _ _ hn,zero_add,
        reach_small b w C _ L (fun i _ => List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩)]
    funext m r
    apply propext
    constructor
    · exact fun h => h
    · exact fun h => h
  rw [he,weight]

end
end A002956.Shear
