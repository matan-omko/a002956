import A002956.Basic
import Mathlib.Data.ZMod.Basic

namespace A002956

def oneCopy {n : ℕ} (i : Fin n) : Counts n := Pi.single i 1

theorem weight_oneCopy {n : ℕ} (i : Fin n) : weight (oneCopy i) = i.val := by
  simp [oneCopy, weight_single]

/-- Every submultiset after one insertion uses either zero or one newly available copy. -/
theorem sub_insert {n : ℕ} {v w : Counts n} {i : Fin n}
    (hw : w ≤ v + oneCopy i) :
    w ≤ v ∨ ∃ u ≤ v, w = u + oneCopy i := by
  classical
  by_cases h : w ≤ v
  · exact Or.inl h
  right
  have hi : v i < w i := by
    by_contra! hu
    apply h
    intro j
    by_cases e : j=i
    · simpa [e] using hu
    · simpa [oneCopy, Pi.single_eq_of_ne e] using hw j
  let u : Counts n := w - oneCopy i
  refine ⟨u, ?_, ?_⟩
  · intro j
    have hh := hw j
    by_cases e : j=i
    · subst j; simp [oneCopy, u] at hh ⊢; omega
    · simpa [oneCopy, u, Pi.single_eq_of_ne e] using hh
  · funext j
    by_cases e : j=i
    · subst j; simp [oneCopy, u]; omega
    · simp [u, oneCopy, Pi.single_eq_of_ne e]

def blocked {n : ℕ} (v : Counts n) (x : ZMod n) : Prop :=
  ∃ w ≤ v, (weight w : ZMod n) = -x

theorem blocked_insert {n : ℕ} (v : Counts n) (i : Fin n) (y : ZMod n) :
    blocked (v+oneCopy i) y ↔ blocked v y ∨ blocked v (y + i.val) := by
  constructor
  · rintro ⟨w,hw,ht⟩
    obtain h | ⟨u,hu,rfl⟩ := sub_insert hw
    · exact Or.inl ⟨w,h,ht⟩
    · right
      refine ⟨u,hu,?_⟩
      rw [weight_add, weight_oneCopy, Nat.cast_add] at ht
      linear_combination ht
  · rintro (⟨w,hw,ht⟩ | ⟨w,hw,ht⟩)
    · exact ⟨w,le_trans hw (le_self_add),ht⟩
    · refine ⟨w+oneCopy i,add_le_add_right hw _,?_⟩
      rw [weight_add, weight_oneCopy, Nat.cast_add]
      linear_combination ht

/-- With holes equal to the complement of blocked, this is H' = H ∩ rotr_n(H,i). -/
theorem holes_insert {n : ℕ} (v : Counts n) (i : Fin n) (y : ZMod n) :
    ¬blocked (v+oneCopy i) y ↔ ¬blocked v y ∧ ¬blocked v (y+i.val) := by
  rw [blocked_insert, not_or]

/-- A run of k equal terms checks the k+1 possible subset multiplicities.
This identity can be used to batch legal extensions by multiplicity. -/
theorem holes_copies {n : ℕ} (v : Counts n) (i : Fin n) (k : ℕ) (y : ZMod n) :
    ¬blocked (v + k • oneCopy i) y ↔
      ∀ j ≤ k, ¬blocked v (y + j • (i.val : ZMod n)) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ← add_assoc, holes_insert, ih, ih]
    constructor
    · rintro ⟨hl,hr⟩ j hj
      by_cases h : j ≤ k
      · exact hl j h
      · have he : j = k+1 := by omega
        subst j
        simpa only [succ_nsmul, add_assoc, add_left_comm, add_comm] using hr k le_rfl
    · intro h
      constructor
      · exact fun j hj => h j (by omega)
      · intro j hj
        simpa only [succ_nsmul, add_assoc, add_left_comm, add_comm] using h (j+1) (by omega)

def ZeroFree {n : ℕ} (v : Counts n) : Prop :=
  ∀ w ≤ v, n ∣ weight w → w = 0

theorem zeroFree_insert {n : ℕ} {v : Counts n} (hv : ZeroFree v) (i : Fin n) :
    ZeroFree (v+oneCopy i) ↔ ¬blocked v i.val := by
  constructor
  · rintro h ⟨w,hw,ht⟩
    have hdiv : n ∣ weight (w+oneCopy i) := by
      apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [weight_add, weight_oneCopy, Nat.cast_add, ht, neg_add_cancel]
    have hh := congrFun (h _ (add_le_add_right hw _) hdiv) i
    simp [oneCopy] at hh
  · intro h w hw hd
    obtain hw | ⟨u,hu,rfl⟩ := sub_insert hw
    · exact hv w hw hd
    · exfalso
      apply h
      refine ⟨u,hu,?_⟩
      have hh := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hd
      rw [weight_add, weight_oneCopy, Nat.cast_add] at hh
      linear_combination hh

/-- Closing a zero-sum-free prefix at its unique complementary residue gives an atom. -/
theorem closing_atom {n : ℕ} {v : Counts n} (hv : ZeroFree v) (i : Fin n)
    (hc : n ∣ weight (v+oneCopy i)) : IsAtom (v+oneCopy i) := by
  refine ⟨?_,hc,?_⟩
  · intro he
    have hh := congrFun he i
    simp [oneCopy] at hh
  · intro w hw hw0 hd
    obtain h | ⟨u,hu,rfl⟩ := sub_insert hw
    · exact False.elim (hw0 (hv w h hd))
    · let t : Counts n := v - u
      have he : u+t=v := funext fun j => Nat.add_sub_of_le (hu j)
      have hsum : (u+oneCopy i)+t = v+oneCopy i := by rw [add_right_comm, he]
      have htdiv : n ∣ weight t := by
        rw [← hsum, weight_add] at hc
        exact (Nat.dvd_add_iff_right hd).mpr hc
      have hz := hv t (fun _ => Nat.sub_le _ _) htdiv
      simpa [hz] using hsum

end A002956
