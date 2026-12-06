import A002956.Moments

namespace A002956.DeepNewton

/-- A finite Laurent polynomial acts by the indicated signed integer shifts.
The natural-number argument is truncated only at the left endpoint. -/
def apply (t : List (ℤ×ℤ)) (f : ℕ → ℝ) (q : ℕ) : ℝ :=
  (t.map fun (s,c) => (c:ℝ)*f ((q:ℤ)+s).toNat).sum

/-- The coefficient of the forward difference of order j. No expansion
depth occurs in this definition. -/
def coeff (t : List (ℤ×ℤ)) (j : ℕ) : ℚ :=
  (t.map fun (s,c) => (c:ℚ)*newtonCoeff s j).sum

def right (c : ℤ) : ℕ → List (ℤ×ℤ)
  | 0 => []
  | n+1 => ((n:ℤ),c) :: right c n

def left (c : ℤ) : ℕ → List (ℤ×ℤ)
  | 0 => []
  | n+1 => (-((n:ℤ)+1),-c) :: left c n

/-- The Laurent quotient of c(Y^s−1) by Y−1. -/
def segment (s c : ℤ) : List (ℤ×ℤ) :=
  if 0≤s then right c s.toNat else left c (-s).toNat

def divide (t : List (ℤ×ℤ)) := t.flatMap fun (s,c) => segment s c

def tail (t : List (ℤ×ℤ)) : ℕ → List (ℤ×ℤ)
  | 0 => t
  | k+1 => divide (tail t k)

end A002956.DeepNewton

namespace A002956.DeepNewton

theorem next_binom (s : ℤ) (j : ℕ) :
    newtonCoeff s (j+1) = newtonCoeff s j * ((s:ℚ) - j) / (j+1) := by rw [newtonCoeff]

theorem pascal (s : ℤ) (j : ℕ) :
    newtonCoeff (s+1) (j+1) = newtonCoeff s (j+1) + newtonCoeff s j := by
  induction j with
  | zero => simp [newtonCoeff]
  | succ j ih =>
    rw [next_binom (s+1) (j+1),ih,next_binom s (j+1),next_binom s j]
    push_cast
    field_simp
    ring

theorem zero_coeff (j : ℕ) : newtonCoeff 0 (j+1) = 0 := by
  induction j with
  | zero => simp [newtonCoeff]
  | succ j ih => rw [next_binom 0 (j+1),ih,zero_mul,zero_div]

theorem coeff_cons (s c : ℤ) (t : List (ℤ×ℤ)) (j : ℕ) :
    coeff ((s,c)::t) j = c * newtonCoeff s j + coeff t j := by
  simp [coeff]

theorem coeff_append (t u : List (ℤ×ℤ)) (j : ℕ) :
    coeff (t++u) j = coeff t j + coeff u j := by
  simp [coeff]

theorem coeff_right (c : ℤ) (n j : ℕ) :
    coeff (right c n) j = c * newtonCoeff n (j+1) := by
  induction n with
  | zero => simp [right,coeff,zero_coeff]
  | succ n ih =>
    rw [right,coeff_cons,ih,Nat.cast_succ,pascal]
    ring

theorem coeff_left (c : ℤ) (n j : ℕ) :
    coeff (left c n) j = c * newtonCoeff (-(n:ℤ)) (j+1) := by
  induction n with
  | zero => simp [left,coeff,zero_coeff]
  | succ n ih =>
    have he := pascal (-((n:ℤ)+1)) j
    rw [show -((n:ℤ)+1)+1=-(n:ℤ) by ring] at he
    rw [left,coeff_cons,ih,he,Int.cast_neg,Nat.cast_succ]
    ring

theorem coeff_segment (s c : ℤ) (j : ℕ) :
    coeff (segment s c) j = c * newtonCoeff s (j+1) := by
  rw [segment]
  split
  · next h => rw [coeff_right,Int.toNat_of_nonneg h]
  · next h => rw [coeff_left,Int.toNat_of_nonneg (by omega : 0≤-s),neg_neg]

theorem coeff_divide (t : List (ℤ×ℤ)) (j : ℕ) :
    coeff (divide t) j = coeff t (j+1) := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨s,c⟩ := p
    change coeff (segment s c ++ divide t) j = _
    rw [coeff_append,coeff_segment,ih,coeff_cons]

theorem coeff_tail (t : List (ℤ×ℤ)) (k j : ℕ) :
    coeff (tail t k) j = coeff t (j+k) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [tail,coeff_divide,ih,show j+1+k=j+(k+1) by omega]

end A002956.DeepNewton

namespace A002956.DeepNewton
open Filter

/-- The stencil does not cross the left endpoint at q. -/
def fits (t : List (ℤ×ℤ)) (q : ℕ) := ∀ p ∈ t, 0 ≤ (q:ℤ)+p.1

theorem fits_cons (s c : ℤ) (t : List (ℤ×ℤ)) (q : ℕ) :
    fits ((s,c)::t) q ↔ 0 ≤ (q:ℤ)+s ∧ fits t q := by
  simp [fits]

theorem fits_append (t u : List (ℤ×ℤ)) (q : ℕ) :
    fits (t++u) q ↔ fits t q ∧ fits u q := by
  simp only [fits,List.forall_mem_append]

theorem eventually_fits (t : List (ℤ×ℤ)) : ∀ᶠ q : ℕ in atTop, fits t q := by
  induction t with
  | nil => exact Eventually.of_forall fun q => by simp [fits]
  | cons p t ih =>
    obtain ⟨s,c⟩ := p
    filter_upwards [ih,eventually_ge_atTop (-s).toNat] with q hq h
    exact (fits_cons _ _ _ _).mpr ⟨by omega,hq⟩

theorem fits_right (c : ℤ) (n q : ℕ) : fits (right c n) q := by
  induction n with
  | zero => simp [right,fits]
  | succ n ih => rw [right,fits_cons]; exact ⟨by omega,ih⟩

theorem fits_left (c : ℤ) (n q : ℕ) (h : n≤q) : fits (left c n) q := by
  induction n with
  | zero => simp [left,fits]
  | succ n ih => rw [left,fits_cons]; exact ⟨by omega,ih (by omega)⟩

theorem fits_segment {s : ℤ} (c : ℤ) {q : ℕ} (h : 0≤(q:ℤ)+s) :
    fits (segment s c) q := by
  rw [segment]
  split
  · exact fits_right _ _ _
  · exact fits_left _ _ _ (by omega)

theorem fits_divide {t : List (ℤ×ℤ)} {q : ℕ} (h : fits t q) :
    fits (divide t) q := by
  induction t with
  | nil => exact h
  | cons p t ih =>
    obtain ⟨s,c⟩ := p
    rw [fits_cons] at h
    exact (fits_append _ _ _).mpr ⟨fits_segment c h.1,ih h.2⟩

theorem fits_tail {t : List (ℤ×ℤ)} {q : ℕ} (h : fits t q) (k : ℕ) :
    fits (tail t k) q := by
  induction k with
  | zero => exact h
  | succ k ih => exact fits_divide ih

theorem apply_cons (s c : ℤ) (t : List (ℤ×ℤ)) (f : ℕ → ℝ) (q : ℕ) :
    apply ((s,c)::t) f q = c * f ((q:ℤ)+s).toNat + apply t f q := by
  simp [apply]

theorem apply_append (t u : List (ℤ×ℤ)) (f : ℕ → ℝ) (q : ℕ) :
    apply (t++u) f q = apply t f q + apply u f q := by
  simp [apply]

theorem apply_right (c : ℤ) (f : ℕ → ℝ) (k n q : ℕ) :
    apply (right c n) (delta f (k+1)) q =
    c * (delta f k (q+n) - delta f k q) := by
  induction n with
  | zero => simp [right,apply]
  | succ n ih =>
    rw [right,apply_cons,ih,show ((q:ℤ)+n).toNat=q+n by omega,delta,show q+n.succ=q+n+1 by omega]
    ring

theorem apply_left (c : ℤ) (f : ℕ → ℝ) (k n q : ℕ) (h : n≤q) :
    apply (left c n) (delta f (k+1)) q =
    c * (delta f k (q-n) - delta f k q) := by
  induction n with
  | zero => simp [left,apply]
  | succ n ih =>
    rw [left,apply_cons,ih (by omega),Int.cast_neg,delta,
      show ((q:ℤ) + -((n:ℤ)+1)).toNat=q-(n+1) by omega,
      show q-(n+1)+1=q-n by omega]
    ring

theorem apply_segment (s c : ℤ) (f : ℕ → ℝ) (k q : ℕ) (h : 0≤(q:ℤ)+s) :
    apply (segment s c) (delta f (k+1)) q =
    c * (delta f k ((q:ℤ)+s).toNat - delta f k q) := by
  rw [segment]
  split
  · rw [apply_right,show q+s.toNat=((q:ℤ)+s).toNat by omega]
  · rw [apply_left _ _ _ _ _ (by omega),show q-(-s).toNat=((q:ℤ)+s).toNat by omega]

theorem step (t : List (ℤ×ℤ)) (f : ℕ → ℝ) (k q : ℕ) (h : fits t q) :
    apply t (delta f k) q = (coeff t 0:ℝ) * delta f k q +
      apply (divide t) (delta f (k+1)) q := by
  induction t with
  | nil => simp [apply,coeff,divide]
  | cons p t ih =>
    obtain ⟨s,c⟩ := p
    rw [fits_cons] at h
    rw [show divide ((s,c)::t) = segment s c ++ divide t from rfl,apply_cons,
      apply_append,apply_segment _ _ _ _ _ h.1,ih h.2,coeff_cons,newtonCoeff]
    push_cast
    ring

end A002956.DeepNewton

namespace A002956.DeepNewton
open Finset Filter

/-- Exact Newton expansion including its finite Laurent remainder. The
only endpoint requirement concerns the original stencil, independently
of k, and the identity holds for every real sequence. -/
theorem exact_at (t : List (ℤ×ℤ)) (k q : ℕ) (h : fits t q) (f : ℕ → ℝ) :
    apply t f q = (∑ j ∈ range k, (coeff t j:ℝ)*delta f j q) +
      apply (tail t k) (delta f k) q := by
  induction k with
  | zero =>
    rw [sum_range_zero,zero_add,tail]
    have he : delta f 0=f := funext fun q => by rw [delta]
    rw [he]
  | succ k ih =>
    rw [ih,step _ f k q (fits_tail h k),coeff_tail,zero_add,
      sum_range_succ,tail,add_assoc]

theorem exact_stencil (t : List (ℤ×ℤ)) (d : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ f : ℕ → ℝ,
      apply t f q = (∑ j ∈ range (d+1), (coeff t j:ℝ)*delta f j q) +
        apply (tail t (d+1)) (delta f (d+1)) q := by
  filter_upwards [eventually_fits t] with q hq using exact_at t (d+1) q hq

end A002956.DeepNewton
