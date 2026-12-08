import A002956.ProfileRowLow

namespace A002956.ProfileRow
open Balance LiftedParts Finset
noncomputable section

variable {g b q : ℕ}

abbrev Slot (g b : ℕ) := Fin (b+1) × Fin g

def slotColor (j : Slot g b) : ℕ := j.2.val + (if j.1.val=0 then 0 else 1)

def tagMass (v : Ledger g b) := ∑ j, j.1.val * (v j).val

def tagColor (v : Ledger g b) : ZMod g :=
  ∑ j, ((v j).val : ZMod g) * (slotColor j : ZMod g)

def Admissible (X : ℕ → ZMod g → Prop) (v : Ledger g b) : Prop :=
  tagMass v = b ∧ ∀ w : Ledger g b, w≤v → w≠0 → ¬ X (tagMass w) (-tagColor w)

def ledgerScore (g b : ℕ) (X : ℕ → ZMod g → Prop) : ℝ :=
  Nat.card {v : Ledger g b // Admissible X v}

def place (room : 2*b<q) (j : Slot g b) : Fin (g*q) :=
  ⟨j.2.val*q + (if j.1.val=0 then 0 else q-j.1.val), by
    have h := Nat.mul_le_mul_right q (show j.2.val+1≤g from j.2.isLt)
    rw [Nat.add_mul,one_mul] at h
    split <;> omega⟩

theorem place_mod (room : 2*b<q) (j : Slot g b) :
    (place room j).val%q=if j.1.val=0 then 0 else q-j.1.val := by
  dsimp [place]
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by split <;> omega)]

theorem place_div (room : 2*b<q) (j : Slot g b) :
    (place room j).val/q=j.2.val := by
  have h := Nat.mod_add_div (place room j).val q
  rw [place_mod,mul_comm q] at h
  dsimp only [place] at h ⊢
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0<q) (by omega)

theorem place_rep (room : 2*b<q) (j : Slot g b) :
    rep q (place room j).val = -(j.1.val:ℤ) := by
  rw [rep_eq_centered,place_mod]
  split_ifs <;> omega

theorem place_turns (room : 2*b<q) (j : Slot g b) :
    turns q (place room j).val = slotColor j := by
  rw [turns,place_mod,place_div,slotColor]
  split_ifs <;> omega

theorem place_inj (room : 2*b<q) : Function.Injective (place (g:=g) room) := by
  intro i j h
  have hx := place_rep room i
  rw [h,place_rep] at hx
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by rw [← place_div room i,h,place_div]))

def readSlot (room : 2*b<q) (i : Fin (g*q)) (lo : -(b:ℤ) ≤ rep q i.val) : Slot g b :=
  (⟨(-rep q i.val).toNat,by omega⟩,
    ⟨i.val/q,(Nat.div_lt_iff_lt_mul (by omega : 0<q)).mpr i.isLt⟩)

theorem place_read (room : 2*b<q) (i : Fin (g*q)) (lo : -(b:ℤ) ≤ rep q i.val)
    (hi : rep q i.val≤0) : place room (readSlot room i lo)=i := by
  have hm := Nat.mod_lt i.val (by omega : 0<q)
  have he : (if (-rep q i.val).toNat=0 then 0 else q-(-rep q i.val).toNat)=i.val%q := by
    rw [rep_eq_centered] at hi lo ⊢
    split_ifs <;> omega
  apply Fin.ext
  dsimp only [place,readSlot]
  rw [he,mul_comm,Nat.add_comm,Nat.mod_add_div]

def enter (room : 2*b<q) (v : Ledger g b) : Counts (g*q) :=
  Function.extend (place room) (fun j => (v j).val) (fun _ => 0)

theorem enter_apply (room : 2*b<q) (v : Ledger g b) (j : Slot g b) :
    enter room v (place room j) = (v j).val :=
  (place_inj room).extend_apply _ _ _

theorem enter_inj (room : 2*b<q) : Function.Injective (enter (g:=g) room) := by
  intro v w he
  funext j
  apply Fin.ext
  rw [← enter_apply room v j,he,enter_apply]

theorem enter_zero (room : 2*b<q) : enter (g:=g) room 0=0 := by
  funext i
  by_cases h : ∃ j, place room j=i
  · obtain ⟨j,rfl⟩ := h
    rw [enter_apply]; rfl
  · rw [enter,Function.extend_apply' _ _ _ h]; rfl

theorem enter_le (room : 2*b<q) (w v : Ledger g b) (h : w≤v) : enter room w≤enter room v := by
  intro i
  by_cases hi : ∃ j, place room j=i
  · obtain ⟨j,rfl⟩ := hi
    rw [enter_apply,enter_apply]; exact h j
  · rw [enter,Function.extend_apply' _ _ _ hi]; exact Nat.zero_le _

theorem enter_sum {R : Type} [AddCommMonoid R] (room : 2*b<q) (v : Ledger g b)
    (f : Fin (g*q) → ℕ → R) (hf : ∀ i, f i 0 = 0) :
    (∑ i, f i (enter room v i)) = ∑ j, f (place room j) (v j).val := by
  have he : (∑ i ∈ univ.image (place (g:=g) room), f i (enter room v i)) =
      ∑ i, f i (enter room v i) := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have miss : ¬∃ j, place room j=i := by simpa using hi
    rw [enter,Function.extend_apply' _ _ _ miss,hf]
  rw [← he,sum_image (place_inj room).injOn]
  simp only [enter_apply]

theorem enter_mass (room : 2*b<q) (v : Ledger g b) :
    negativeMass q (enter room v)=(tagMass v:ℤ) := by
  unfold negativeMass tagMass
  rw [enter_sum room v (fun i k => max 0 (-rep q i.val)*(k:ℤ)) (by simp),Nat.cast_sum]
  simp only [place_rep,neg_neg,max_eq_right (Int.natCast_nonneg _),Nat.cast_mul]

theorem enter_tint (room : 2*b<q) (v : Ledger g b) :
    tint g q (enter room v)=tagColor v := by
  unfold tint tagColor
  rw [enter_sum room v (fun i k => (k:ZMod g)*(turns q i.val:ZMod g)) (by simp)]
  simp only [place_turns]

theorem enter_sub (room : 2*b<q) (v : Ledger g b) (u : Counts (g*q))
    (hu : u≤enter room v) : ∃ w≤v, enter room w = u := by
  have h (j : Slot g b) : u (place room j) ≤ (v j).val :=
    (hu _).trans_eq (enter_apply room v j)
  let w : Ledger g b := fun j => ⟨u (place room j),(h j).trans_lt (v j).isLt⟩
  refine ⟨w,fun j => h j,?_⟩
  funext i
  by_cases hi : ∃ j, place room j=i
  · obtain ⟨j,rfl⟩ := hi
    rw [enter_apply]
  · have he := hu i
    rw [enter,Function.extend_apply' _ _ _ hi] at he ⊢
    exact (Nat.eq_zero_of_le_zero he).symm

theorem enter_reads (room : 2*b<q) (v : Ledger g b) (hq : 0<q) :
    Reads hq v (enter room v) := by
  intro i hi
  constructor
  · intro lo
    exact (enter_apply room v (readSlot room i lo)).symm.trans
      (congrArg (enter room v) (place_read room i lo hi))
  · intro h
    have miss : ¬∃ j, place room j=i := by
      rintro ⟨j,rfl⟩
      rw [place_rep] at h
      omega
    rw [enter,Function.extend_apply' _ _ _ miss]

theorem enter_low (room : 2*b<q) (v : Ledger g b) : Low q (enter room v) := by
  intro i hi
  have miss : ¬∃ j, place room j=i := by
    rintro ⟨j,rfl⟩
    rw [place_rep] at hi
    omega
  rw [enter,Function.extend_apply' _ _ _ miss]

theorem enter_iff (room : 2*b<q) (X : ℕ → ZMod g → Prop) (v : Ledger g b) :
    ValidLow g b q X (enter room v) ↔ Admissible X v := by
  constructor
  · intro h
    refine ⟨by exact_mod_cast (enter_mass room v).symm.trans h.neg,?_⟩
    intro w hw hw0
    have hn : enter room w ≠ 0 := fun e =>
      hw0 (enter_inj room (e.trans (enter_zero room).symm))
    simpa only [enter_mass,Int.toNat_natCast,enter_tint] using
      h.pass _ (enter_le room _ _ hw) hn
  · rintro ⟨hm,hv⟩
    refine ⟨enter_low room v,by rw [enter_mass,hm],fun hq => ⟨v,enter_reads room v hq⟩,?_⟩
    intro u hu h0
    obtain ⟨w,hw,rfl⟩ := enter_sub room v u hu
    rw [enter_mass,Int.toNat_natCast,enter_tint]
    exact hv w hw (fun e => h0 (by rw [e,enter_zero]))

theorem enter_exists (room : 2*b<q) (X : ℕ → ZMod g → Prop) (u : Counts (g*q))
    (hu : ValidLow g b q X u) : ∃ v : Ledger g b, enter room v=u := by
  have hq : 0<q := by omega
  obtain ⟨v,hv⟩ := hu.bounded hq
  refine ⟨v,?_⟩
  funext i
  by_cases h : 0<rep q i.val
  · rw [enter_low room v i h,hu.low i h]
  have hi := le_of_not_gt h
  have hr := enter_reads room v hq i hi
  by_cases lo : -(b:ℤ)≤rep q i.val
  · exact (hr.1 lo).symm.trans ((hv i hi).1 lo)
  · exact (hr.2 (by omega)).trans ((hv i hi).2 (by omega)).symm

/-- The terminal weight in the transfer recurrence depends only on the defect and the
number of colors. This bijection also covers the zero defect and arbitrary test sets. -/
theorem score_eq_ledger (room : 2*b<q) (X : ℕ → ZMod g → Prop) :
    score g b q X = ledgerScore g b X := by
  let f : {v : Ledger g b // Admissible X v} → {u : Counts (g*q) // ValidLow g b q X u} :=
    fun v => ⟨enter room v.val,(enter_iff room X v.val).mpr v.property⟩
  have h : Function.Bijective f := by
    refine ⟨fun _ _ he => Subtype.ext (enter_inj room (congrArg Subtype.val he)),?_⟩
    rintro ⟨u,hu⟩
    obtain ⟨v,rfl⟩ := enter_exists room X u hu
    exact ⟨⟨v,(enter_iff room X v).mp hu⟩,rfl⟩
  unfold score ledgerScore
  rw [Nat.card_congr (Equiv.ofBijective f h)]

end
end A002956.ProfileRow
