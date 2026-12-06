import A002956.Descent

namespace A002956.KernelCount
noncomputable section
variable {g : ℕ}

abbrev Tail (v : Counts g) (r : ℕ) :=
  {w : Counts g // ZeroFree (v+w) ∧ ∀ j : Fin g, r ≤ j.val → w j=0}

theorem finite_tail (hg : 0<g) (v : Counts g) (r : ℕ) : Finite (Tail v r) := by
  have bound (w : Tail v r) (i : Fin g) : w.val i ≤ g := by
    obtain ⟨j,h⟩ := Descent.complete hg _ w.property.1
    have hh := atom_entry_le h i
    simp only [Pi.add_apply] at hh
    omega
  let enc (w : Tail v r) (i : Fin g) : Fin (g+1) := ⟨w.val i,Nat.lt_succ_of_le (bound w i)⟩
  exact Finite.of_injective enc (fun _ _ e =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun e i)))

theorem empty (v : Counts g) (hv : ZeroFree v) : Nat.card (Tail v 0)=1 := by
  let z : Tail v 0 := ⟨0,by simp [hv]⟩
  have he : ∀ w : Tail v 0, w=z :=
    fun w => Subtype.ext (funext fun j => w.property.2 j (Nat.zero_le _))
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => (he a).trans (he b).symm⟩,⟨z⟩⟩

def combine (v : Counts g) (i : Fin g) :
    Tail v i.val ⊕ Tail (v + oneCopy i) (i.val+1) → Tail v (i.val+1)
  | .inl w => ⟨w.val,w.property.1,fun j hj => w.property.2 j (by omega)⟩
  | .inr w => ⟨w.val+oneCopy i,by
      rw [← add_assoc,add_right_comm]
      exact w.property.1,by
      intro j hj
      have ne : j≠i := fun h => by subst j; omega
      simp [oneCopy,Pi.single_eq_of_ne ne,w.property.2 j hj]⟩

theorem split_tail (v : Counts g) (i : Fin g) : Function.Bijective (combine v i) := by
  constructor
  · rintro (a|a) (b|b) e <;> have hh := congrArg Subtype.val e
    · exact congrArg Sum.inl (Subtype.ext hh)
    · have h := congrFun hh i
      change a.val i = (b.val+oneCopy i) i at h
      simp [oneCopy,a.property.2 i le_rfl] at h
    · have h := congrFun hh i
      change (a.val+oneCopy i) i = b.val i at h
      simp [oneCopy,b.property.2 i le_rfl] at h
    · change a.val+oneCopy i = b.val+oneCopy i at hh
      exact congrArg Sum.inr (Subtype.ext (add_right_cancel hh))
  · intro w
    by_cases h : w.val i=0
    · refine ⟨.inl ⟨w.val,w.property.1,?_⟩,rfl⟩
      intro j hj
      by_cases hi : j=i
      · exact hi ▸ h
      exact w.property.2 j (by have : j.val ≠ i.val := fun e => hi (Fin.ext e); omega)
    · let u := w.val-oneCopy i
      have eq : u+oneCopy i=w.val := by
        funext j
        by_cases hj : j=i
        · subst j; simp [u,oneCopy]; omega
        · simp [u,oneCopy,Pi.single_eq_of_ne hj]
      have hu : ZeroFree (v+oneCopy i+u) := by
        rw [add_right_comm,add_assoc,eq]
        exact w.property.1
      have hz : ∀ j : Fin g, i.val+1≤j.val → u j = 0 := by
        intro j hj
        simp [u,w.property.2 j hj]
      exact ⟨.inr ⟨u,hu,hz⟩,Subtype.ext eq⟩

theorem recursive (v : Counts g) (i : Fin g) :
    Nat.card (Tail v (i.val+1)) =
      Nat.card (Tail v i.val) + Nat.card (Tail (v+oneCopy i) (i.val+1)) := by
  have hg : 0<g := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  letI := finite_tail hg v i.val
  letI := finite_tail hg (v+oneCopy i) (i.val+1)
  rw [← Nat.card_sum]
  exact (Nat.card_congr (Equiv.ofBijective _ (split_tail v i))).symm

theorem no_branch {v : Counts g} (hv : ZeroFree v) (i : Fin g) (hi : blocked v i.val) :
    Nat.card (Tail (v+oneCopy i) (i.val+1))=0 := by
  haveI : IsEmpty (Tail (v+oneCopy i) (i.val+1)) := by
    constructor
    intro w
    exact (zeroFree_insert hv i).mp
      (fun t ht hd => w.property.1 t (ht.trans le_self_add) hd) hi
  simp


end

def add (a b : Option ℕ) : Option ℕ :=
  match a,b with
  | some x,some y => some (x+y)
  | _,_ => none

def walk : ℕ → ℕ → (ℕ → Bool) → Option ℕ
  | 0, _, _ => none
  | _+1, 0, _ => some 1
  | k+1, r+1, B =>
    if B r then walk k r B
    else add (walk k r B) (walk k (r+1) (fun y => B y || B (y+r)))

def compute (g : ℕ) := walk (2*g+1) g (fun i => i%g == 0)

theorem correct {g : ℕ} (k r : ℕ) (v : Counts g) (B : ℕ → Bool) (hr : r≤g)
    (hv : ZeroFree v) (hb : ∀ i : ℕ, B i=true ↔ blocked v i)
    (c : ℕ) (h : walk k r B=some c) : Nat.card (Tail v r) = c := by
  induction k generalizing r v B c with
  | zero => simp [walk] at h
  | succ k ih =>
    cases r with
    | zero =>
      simp [walk] at h
      exact (empty v hv).trans h
    | succ r =>
      let i : Fin g := ⟨r,hr⟩
      have e := recursive v i
      change Nat.card (Tail v (r+1)) = Nat.card (Tail v r) + Nat.card (Tail (v+oneCopy i) (r+1)) at e
      rw [e]
      rw [walk] at h
      split at h
      · next hh =>
        rw [no_branch hv i ((hb r).mp hh),add_zero]
        exact ih r v B (by omega) hv hb c h
      · next hh =>
        have hv' : ZeroFree (v+oneCopy i) := (zeroFree_insert hv i).mpr (mt (hb r).mpr hh)
        have hb' (y : ℕ) : (B y || B (y+r))=true ↔ blocked (v+oneCopy i) y := by
          rw [Bool.or_eq_true,hb,hb,blocked_insert,Nat.cast_add]
        cases h1 : walk k r B with
        | none => simp [h1,add] at h
        | some a =>
          cases h2 : walk k (r+1) (fun y => B y || B (y+r)) with
          | none => simp [h1,h2,add] at h
          | some b =>
            simp [h1,h2,add] at h
            exact (congrArg₂ Nat.add (ih r v B (by omega) hv hb a h1)
              (ih (r+1) _ _ hr hv' hb' b h2)).trans h

theorem certificate {g c : ℕ} (h : compute g = some c) :
    Nat.card {v : Counts g // ZeroFree v} = c := by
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
  have hh := correct (2*g+1) g 0 _ le_rfl hz hb c h
  have eq : Tail (0 : Counts g) g = {v : Counts g // ZeroFree v} := by
    unfold Tail
    congr 1
    funext w
    simp [show ∀ i : Fin g, ¬(g ≤ i.val) from fun i => not_le.mpr i.isLt]
  rwa [eq] at hh

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem eight : Nat.card {v : Counts 8 // ZeroFree v} = 146 :=
  certificate (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem nine : Nat.card {v : Counts 9 // ZeroFree v} = 285 :=
  certificate (by decide +kernel)

end A002956.KernelCount
