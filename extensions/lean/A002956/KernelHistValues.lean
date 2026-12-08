import A002956.KernelHistogram
namespace A002956.KernelCount
open Finset
noncomputable section
variable {g : ℕ}

theorem marked_zero {v : Counts g} {B : ℕ → Bool} (hv : ZeroFree v)
    (hb : ∀ i : ℕ, B i=true ↔ blocked v i) (t : ℕ) :
    Nat.card (Marked v 0 t) = if pop g B g = t then 1 else 0 := by
  rw [pop_reach hb]
  have he (w : Tail v 0) : w.val=0 := funext fun j => w.property.2 j (Nat.zero_le _)
  split
  · next ht =>
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => Subtype.ext
      (Subtype.ext ((he x.val).trans (he y.val).symm))⟩,?_⟩
    exact ⟨⟨⟨0,by simp [hv]⟩,by simpa using ht⟩⟩
  · next ht =>
    haveI : IsEmpty (Marked v 0 t) := ⟨fun w => ht (by
      have e := w.property
      rw [he w.val,add_zero] at e
      exact e)⟩
    simp

theorem marked_blocked (t : ℕ) {v : Counts g} (hv : ZeroFree v) (i : Fin g) (hi : blocked v i.val) :
    Nat.card (Marked (v+oneCopy i) (i.val+1) t)=0 := by
  haveI : IsEmpty (Marked (v+oneCopy i) (i.val+1) t) := by
    constructor
    intro w
    exact (zeroFree_insert hv i).mp
      (fun x hx hd => w.val.property.1 x (hx.trans le_self_add) hd) hi
  simp

def tally (g t : ℕ) : ℕ → ℕ → (ℕ → Bool) → Option ℕ
  | 0, _, _ => none
  | _+1, 0, B => some (if pop g B g = t then 1 else 0)
  | k+1, r+1, B =>
    if B r then tally g t k r B
    else add (tally g t k r B) (tally g t k (r+1) (fun y => B y || B (y+r)))

def computeHist (g t : ℕ) := tally g t (2*g+1) g (fun i => i%g == 0)

theorem correct_hist {g : ℕ} (t : ℕ) (k r : ℕ) (v : Counts g) (B : ℕ → Bool) (hr : r≤g)
    (hv : ZeroFree v) (hb : ∀ i : ℕ, B i=true ↔ blocked v i)
    (c : ℕ) (h : tally g t k r B=some c) : Nat.card (Marked v r t) = c := by
  induction k generalizing r v B c with
  | zero => simp [tally] at h
  | succ k ih =>
    cases r with
    | zero =>
      simp [tally] at h
      exact (marked_zero hv hb t).trans h
    | succ r =>
      let i : Fin g := ⟨r,hr⟩
      have e := split_marked v i t
      change Nat.card (Marked v (r+1) t) = Nat.card (Marked v r t) + Nat.card (Marked (v+oneCopy i) (r+1) t) at e
      rw [e]
      rw [tally] at h
      split at h
      · next hh =>
        rw [marked_blocked t hv i ((hb r).mp hh),add_zero]
        exact ih r v B (by omega) hv hb c h
      · next hh =>
        have hv' : ZeroFree (v+oneCopy i) := (zeroFree_insert hv i).mpr (mt (hb r).mpr hh)
        have hb' (y : ℕ) : (B y || B (y+r))=true ↔ blocked (v+oneCopy i) y := by
          rw [Bool.or_eq_true,hb,hb,blocked_insert,Nat.cast_add]
        cases h1 : tally g t k r B with
        | none => simp [h1,add] at h
        | some a =>
          cases h2 : tally g t k (r+1) (fun y => B y || B (y+r)) with
          | none => simp [h1,h2,add] at h
          | some b =>
            simp [h1,h2,add] at h
            exact (congrArg₂ Nat.add (ih r v B (by omega) hv hb a h1)
              (ih (r+1) _ _ hr hv' hb' b h2)).trans h

theorem hist_certificate {g t c : ℕ} (h : computeHist g t = some c) :
    hist g t = c := by
  have hz : ZeroFree (0 : Counts g) := by
    intro w hw _
    exact le_antisymm hw (fun _ => Nat.zero_le _)
  have hb (i : ℕ) : (i%g == 0) = true ↔ blocked (0 : Counts g) i := by
    rw [beq_iff_eq,← Nat.dvd_iff_mod_eq_zero,← ZMod.natCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro he
      exact ⟨0,le_rfl,by simp [weight,he]⟩
    · rintro ⟨w,hw,he⟩
      have e := le_antisymm hw (show (0 : Counts g)≤w from fun _ => Nat.zero_le _)
      simpa [e,weight,eq_comm] using he
  have hh := correct_hist t (2*g+1) g 0 _ le_rfl hz hb c h
  let e : Tail (0 : Counts g) g ≃ {v : Counts g // ZeroFree v} :=
    { toFun w := ⟨w.val,by simpa using w.property.1⟩
      invFun v := ⟨v.val,by simp [v.property],fun i hi => (not_le.mpr i.isLt hi).elim⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  apply Eq.trans _ hh
  symm
  exact Nat.card_congr (Equiv.subtypeEquiv e (fun a => by
    change reach (0+a.val)=t ↔ reach a.val=t
    rw [zero_add]))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem hist_six (r : ℕ) : hist 6 r = ([0, 1, 5, 4, 10, 4, 14] : List ℕ)[r]?.getD 0 := by
  by_cases h : r ≤ 6
  · interval_cases r <;> apply hist_certificate <;> decide +kernel
  · rw [hist_outside (by omega),List.getElem?_eq_none (by simp; omega)]
    rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem hist_seven (r : ℕ) : hist 7 r = ([0, 1, 6, 6, 18, 12, 24, 30] : List ℕ)[r]?.getD 0 := by
  by_cases h : r ≤ 7
  · interval_cases r <;> apply hist_certificate <;> decide +kernel
  · rw [hist_outside (by omega),List.getElem?_eq_none (by simp; omega)]
    rfl

end
end A002956.KernelCount
