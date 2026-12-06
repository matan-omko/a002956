import A002956.LargePairLedgerBits
import A002956.TransferCache

namespace A002956.Transfer.Orbit
open ProfileRow Balance Finset

variable {g b u t : ℕ} [NeZero g]

/-- Apply a linear change to the color of each slot, compensating for
the convention that positive-mass slots start with color 1. -/
def move (u t : ℕ) (i : Slot g b) : Slot g b :=
  let z : ZMod g := u * (slotColor i : ZMod g) + t * (i.1.val : ZMod g) -
    ((if i.1.val = 0 then 0 else 1 : ℕ) : ZMod g)
  (i.1, ⟨z.val,ZMod.val_lt z⟩)

theorem move_color (u t : ℕ) (i : Slot g b) :
    (slotColor (move u t i) : ZMod g) =
      u * (slotColor i : ZMod g) + t * (i.1.val : ZMod g) := by
  unfold slotColor move
  dsimp only
  rw [Nat.cast_add,ZMod.natCast_zmod_val,sub_add_cancel]
  rfl

theorem move_inj (hu : u.Coprime g) (t : ℕ) :
    Function.Injective (move (g:=g) (b:=b) u t) := by
  rintro ⟨i,x⟩ ⟨k,y⟩ h
  have he : i=k := congrArg Prod.fst h
  subst k
  have ha := congrArg (fun j : Slot g b => (slotColor j : ZMod g)) h
  dsimp only at ha
  rw [move_color,move_color,add_left_inj,
    ((ZMod.isUnit_iff_coprime u g).mpr hu).mul_right_inj] at ha
  simp only [slotColor,Nat.cast_add,add_left_inj] at ha
  have hb := congrArg ZMod.val ha
  rw [ZMod.val_natCast_of_lt x.isLt,ZMod.val_natCast_of_lt y.isLt] at hb
  exact Prod.ext rfl (Fin.ext hb)

noncomputable def rotate (hu : u.Coprime g) (t : ℕ) : Slot g b ≃ Slot g b :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (move_inj hu t))

noncomputable def changeLedger (hu : u.Coprime g) (t : ℕ) : Ledger g b ≃ Ledger g b :=
  Equiv.arrowCongr (rotate hu t) (Equiv.refl _)

theorem move_apply (hu : u.Coprime g) (t : ℕ) (v : Ledger g b) (i : Slot g b) :
    changeLedger hu t v (rotate hu t i) = v i := by
  simp [changeLedger]

theorem change_mass (hu : u.Coprime g) (t : ℕ) (v : Ledger g b) :
    tagMass (changeLedger hu t v) = tagMass v := by
  unfold tagMass
  rw [← Equiv.sum_comp (rotate hu t)]
  apply sum_congr rfl
  intro i _
  rw [move_apply]
  rfl

theorem change_color (hu : u.Coprime g) (t : ℕ) (v : Ledger g b) :
    tagColor (changeLedger hu t v) = u * tagColor v + t * (tagMass v : ZMod g) := by
  unfold tagMass tagColor
  rw [← Equiv.sum_comp (rotate hu t),Nat.cast_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [move_apply,Nat.cast_mul]
  change _ * (slotColor (move u t i) : ZMod g) = _
  rw [move_color]
  ring

theorem change_le (hu : u.Coprime g) (t : ℕ) (w v : Ledger g b) :
    changeLedger hu t w ≤ changeLedger hu t v ↔ w ≤ v := by
  constructor
  · intro h i
    simpa only [move_apply] using h (rotate hu t i)
  · intro h i
    exact h ((rotate hu t).symm i)

theorem change_ne (hu : u.Coprime g) (t : ℕ) (w : Ledger g b) :
    changeLedger hu t w ≠ 0 ↔ w ≠ 0 := by
  have he : changeLedger hu t (0 : Ledger g b) = 0 := rfl
  constructor
  · rintro h rfl
    exact h he
  · intro h e
    exact h ((changeLedger hu t).injective (e.trans he.symm))

def state (g X : ℕ) (m : ℕ) (c : ZMod g) : Prop :=
  readBits g X m (-c).val = true

omit [NeZero g] in
theorem state_eq (X m d : ℕ) :
    readBits g X m d = true ↔ state g X m (-(d : ZMod g)) := by
  simp only [state,neg_neg,ZMod.val_natCast,readBits,Nat.mod_mod]

def test (g b u t X Y : ℕ) : Bool :=
  decide (u.Coprime g) && (List.range (b+1)).all fun m =>
    (List.range g).all fun d => readBits g X m d == readBits g Y m (u*d+t*m)

theorem test_correct {X Y : ℕ} (h : test g b u t X Y = true) :
    ledgerBits g b X = ledgerBits g b Y := by
  rw [ledgerBits_correct,ledgerBits_correct]
  apply Nat.cast_injective (R:=ℝ)
  rw [← ledger_certificate (b:=b) (state_eq (g:=g) X),
      ← ledger_certificate (b:=b) (state_eq (g:=g) Y)]
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,beq_iff_eq] at h
  obtain ⟨hu,ht⟩ := h
  have co (w : Ledger g b) (hw : tagMass w ≤ b) :
      state g X (tagMass w) (-tagColor w) ↔
        state g Y (tagMass (changeLedger hu t w)) (-tagColor (changeLedger hu t w)) := by
    rw [change_mass,change_color]
    simp only [state,neg_neg]
    rw [ht _ (by omega) _ (ZMod.val_lt _)]
    have he : (u:ZMod g)*tagColor w+t*(tagMass w:ZMod g) =
        ((u*(tagColor w).val+t*tagMass w : ℕ) : ZMod g) := by
      simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
    rw [he,ZMod.val_natCast]
    simp only [readBits,Nat.mod_mod]
  apply congrArg (Nat.cast : ℕ → ℝ)
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (changeLedger hu t)
  intro v
  have le (w : Ledger g b) (hv : tagMass v = b) (hw : w ≤ v) : tagMass w ≤ b := by
    apply le_trans (b:=tagMass v) _ hv.le
    exact sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (hw i))
  constructor
  · rintro ⟨hv,hv'⟩
    refine ⟨(change_mass hu t v).trans hv,?_⟩
    intro w
    obtain ⟨z,rfl⟩ := (changeLedger hu t).surjective w
    rw [change_le,change_ne]
    intro hz hn
    rw [← co _ (le z hv hz)]
    exact hv' _ hz hn
  · rintro ⟨hv,hv'⟩
    rw [change_mass] at hv
    refine ⟨hv,?_⟩
    intro w hw hn
    rw [co _ (le w hv hw)]
    exact hv' _ ((change_le hu t w v).mpr hw) ((change_ne hu t w).mpr hn)

/-- The external witness map proposes a representative and two parameters.
Both membership of that representative and the full affine relation are checked. -/
def guard (g b : ℕ) (W R : Cache) (x : ℕ) (v : List ℤ) : Bool :=
  match W.find x with
  | some [y,a,c] => test g b a.toNat c.toNat x y.toNat && decide (R.find y.toNat = some v)
  | _ => false

theorem guard_ok {W R : Cache} {x : ℕ} {v : List ℤ}
    (hr : R.check (Cache.guardBase (ledgerBits g b)) = true)
    (hg : guard g b W R x v = true) : Cache.guardBase (ledgerBits g b) x v = true := by
  unfold guard at hg
  split at hg
  · rw [Bool.and_eq_true,decide_eq_true_eq] at hg
    unfold Cache.guardBase
    rw [test_correct hg.1]
    exact Cache.get_checked hr hg.2
  · contradiction

theorem check_ok {W R T : Cache}
    (hr : R.check (Cache.guardBase (ledgerBits g b)) = true)
    (hg : T.check (guard g b W R) = true) : T.check (Cache.guardBase (ledgerBits g b)) = true := by
  induction T with
  | empty => rfl
  | node x v l r il ir =>
    rw [Cache.check,Bool.and_eq_true,Bool.and_eq_true] at hg
    exact Cache.check_node (guard_ok hr hg.1.1) (il hg.1.2) (ir hg.2)

end A002956.Transfer.Orbit
