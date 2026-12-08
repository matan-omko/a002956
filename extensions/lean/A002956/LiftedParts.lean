import A002956.Coverage
import A002956.Packets

namespace A002956.LiftedParts
open Records
noncomputable section

variable {n q g N b : ℕ}

/-- Each of the g lifts of a quotient weight is a separate part type.
Weight q fills the unused residue-zero slot. -/
def size (q : ℕ) (i : Fin n) := if i.val % q = 0 then q else i.val % q

theorem size_bounds (hq : 0<q) (i : Fin n) : 0 < size q i ∧ size q i ≤ q := by
  have h := Nat.mod_lt i.val hq
  unfold size
  split <;> omega

theorem level_le_partitions (hq : 0<q) (hn : n=g*q) (hN : q≤N) :
    Nat.card (Packets.Level (@size n q) N) ≤ partitions g N := by
  classical
  let index (i : Fin n) : Fin N × Fin g :=
    (⟨if size q i = N then 0 else size q i,by have := size_bounds hq i; split <;> omega⟩,
     ⟨i.val/q,(Nat.div_lt_iff_lt_mul hq).mpr (hn ▸ i.isLt)⟩)
  have weightIndex (i : Fin n) : partSize (index i).1 = size q i := by
    have hs := size_bounds hq i
    dsimp only [partSize,index]
    split_ifs <;> omega
  have hi : Function.Injective index := by
    intro i j he
    have hc : i.val/q = j.val/q := congrArg (fun z : Fin N × Fin g => z.2.val) he
    have hw : size q i = size q j := by rw [← weightIndex,← weightIndex,he]
    have hmod : i.val%q=j.val%q := by
      have h1 := Nat.mod_lt i.val hq
      have h2 := Nat.mod_lt j.val hq
      unfold size at hw
      split_ifs at hw <;> omega
    apply Fin.ext
    rw [← Nat.mod_add_div i.val q,hmod,hc,Nat.mod_add_div]
  let V := Packets.Level (@size n q) N
  have bound (v : V) (i : Fin n) : v.val i ≤ N := by
    have hh := Finset.single_le_sum (s:=Finset.univ) (fun j _ => Nat.zero_le (size q j * v.val j))
      (Finset.mem_univ i)
    exact (Nat.le_mul_of_pos_left _ (size_bounds hq i).1).trans (hh.trans_eq v.property)
  let raw (v : V) (i : Fin n) : Fin (N+1) := ⟨v.val i,Nat.lt_succ_of_le (bound v i)⟩
  let pad (v : V) : Colored g N := Function.extend index (raw v) (fun _ => 0)
  have padded (v : V) (i : Fin n) : (pad v (index i)).val = v.val i := by
    unfold pad
    rw [hi.extend_apply]
  have wt (v : V) : partWeight (pad v) = N := by
    let f (j : Fin N × Fin g) := partSize j.1 * (pad v j).val
    have sub : (∑ j ∈ Finset.univ.image index, f j) = ∑ j, f j := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have miss : ¬∃ i, index i=j := by simpa using hj
      simp only [f,pad,Function.extend_apply' _ _ _ miss,Fin.val_zero,mul_zero]
    change (∑ j, f j) = N
    rw [← sub,Finset.sum_image hi.injOn]
    simp only [f,padded,weightIndex]
    exact v.property
  let enc (v : V) : {p : Colored g N // partWeight p=N} := ⟨pad v,wt v⟩
  apply Nat.card_le_card_of_injective enc
  intro v u e
  have hh : pad v = pad u := congrArg Subtype.val e
  exact Subtype.ext (funext fun i => by rw [← padded,← padded,hh])

def positive (q : ℕ) (v : Counts n) : Counts n := fun i => if 0<rep q i.val then v i else 0
def rest (q : ℕ) (v : Counts n) : Counts n := fun i => if 0<rep q i.val then 0 else v i

theorem split (q : ℕ) (v : Counts n) : rest q v + positive q v = v := by
  funext i
  simp only [Pi.add_apply,rest,positive]
  split <;> simp

theorem pos_size (i : Fin n) (hp : 0 < rep q i.val) : (size q i : ℤ) = rep q i.val := by
  rw [rep_eq_centered] at hp ⊢
  unfold size
  by_cases hq : q=0
  · subst q
    simp at hp
    simp [hp.ne']
  · have := Nat.mod_lt i.val (by omega : 0<q)
    split_ifs <;> omega

theorem positive_mass (a : Local n q b) :
    Packets.mass (size q) (positive q a.val.val) = q+b := by
  have h : ((Packets.mass (size q) (positive q a.val.val)):ℤ) =
      signedTotal q a.val.val + negativeMass q a.val.val := by
    unfold Packets.mass signedTotal negativeMass
    rw [Nat.cast_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hp : 0 < rep q i.val
    · simp [positive,hp,pos_size i hp,max_eq_left (neg_nonpos.mpr hp.le)]
    · simp [positive,hp,max_eq_right (neg_nonneg.mpr (le_of_not_gt hp)),neg_mul]
  rw [a.property.1,a.property.2] at h
  exact_mod_cast h

theorem rest_signed (a : Local n q b) : signedTotal q (rest q a.val.val) = -(b:ℤ) := by
  refine Eq.trans ?_ (congrArg Neg.neg a.property.2)
  unfold signedTotal negativeMass
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : 0 < rep q i.val
  · simp [rest,hp,max_eq_left (neg_nonpos.mpr hp.le)]
  · simp [rest,hp,max_eq_right (neg_nonneg.mpr (le_of_not_gt hp))]

end
end A002956.LiftedParts
