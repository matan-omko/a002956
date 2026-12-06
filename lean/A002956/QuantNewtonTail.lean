import A002956.QuantNewtonPoly

namespace A002956.Explicit.Poly
open DeepProfile DeepNewton

abbrev Terms := List (ℤ × ℤ)
def mass (t : Terms) := (t.map fun x => x.2.natAbs).sum
def short (t : Terms) := ∀ p ∈ t, -1000 ≤ p.1 ∧ p.1 ≤ 1000

private theorem cons (s c : ℤ) (t : Terms) :
    short ((s,c)::t) ↔ (-1000 ≤ s ∧ s ≤ 1000) ∧ short t := by
  simp [short]

private theorem append (t u : Terms) :
    short (t++u) ↔ short t ∧ short u := by
  simp only [short,List.forall_mem_append]

private theorem weight_cons (s c : ℤ) (t : Terms) : mass ((s,c)::t) = c.natAbs + mass t := by
  simp [mass]

private theorem weight_append (t u : Terms) : mass (t++u) = mass t + mass u := by
  simp [mass]

private theorem start (s : ℤ) (p : List ℤ) (h : s ≤ 1000)
    (hp : (p.length:ℤ) ≤ 1000+s) :
    short (descending s p) ∧ mass (descending s p) = size p := by
  induction p generalizing s with
  | nil => simp [descending,short,mass,size]
  | cons a p ih =>
    simp only [List.length_cons,Nat.cast_succ] at hp
    obtain ⟨hs,hm⟩ := ih (s-1) (by omega) (by omega)
    rw [descending,cons,weight_cons,hm]
    exact ⟨⟨⟨by omega,h⟩,hs⟩,by simp [size]⟩

private theorem right_le (c : ℤ) (k : ℕ) (h : k ≤ 1000) :
    short (right c k) ∧ mass (right c k) = k*c.natAbs := by
  induction k with
  | zero => simp [right,short,mass]
  | succ k ih =>
    obtain ⟨hs,hm⟩ := ih (by omega)
    rw [right,cons,weight_cons,hm,Nat.succ_mul]
    exact ⟨⟨by omega,hs⟩,Nat.add_comm _ _⟩

private theorem left_le (c : ℤ) (k : ℕ) (h : k ≤ 1000) :
    short (left c k) ∧ mass (left c k) = k*c.natAbs := by
  induction k with
  | zero => simp [left,short,mass]
  | succ k ih =>
    obtain ⟨hs,hm⟩ := ih (by omega)
    rw [left,cons,weight_cons,hm,Nat.succ_mul,Int.natAbs_neg]
    exact ⟨⟨by omega,hs⟩,Nat.add_comm _ _⟩

private theorem segment_le (s c : ℤ) (h : -1000 ≤ s ∧ s ≤ 1000) :
    short (segment s c) ∧ mass (segment s c) ≤ 1000*c.natAbs := by
  rw [DeepNewton.segment]
  split
  · obtain ⟨hs,hm⟩ := right_le c s.toNat (by omega)
    exact ⟨hs,hm.le.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · obtain ⟨hs,hm⟩ := left_le c (-s).toNat (by omega)
    exact ⟨hs,hm.le.trans (Nat.mul_le_mul_right _ (by omega))⟩

private theorem divide_le (t : Terms) (ht : short t) :
    short (divide t) ∧ mass (divide t) ≤ 1000*mass t := by
  induction t with
  | nil => simp [divide,short,mass]
  | cons p t ih =>
    obtain ⟨s,c⟩ := p
    rw [cons] at ht
    obtain ⟨hs,hm⟩ := ih ht.2
    obtain ⟨h1,h2⟩ := segment_le s c ht.1
    rw [show divide ((s,c)::t) = segment s c ++ divide t from rfl,
      append,weight_append,weight_cons,Nat.mul_add]
    exact ⟨⟨h1,hs⟩,Nat.add_le_add h2 hm⟩

theorem stencil_le {g b : ℕ} (hg9 : g ≤ 9) (hb : b ≤ 7) :
    short (stencil g b) ∧ mass (stencil g b) ≤ 15^63 * 17^72 := by
  obtain ⟨hl,hs⟩ := row_le hg9 hb
  obtain ⟨ha,he⟩ := start b (Transfer.rowPoly g b) (by omega) (by omega)
  exact ⟨ha,he.le.trans hs⟩

theorem tail_le (t : Terms) (ht : short t) (k : ℕ) :
    short (tail t k) ∧ mass (tail t k) ≤ 1000^k * mass t := by
  induction k with
  | zero => simpa [tail] using ht
  | succ k ih =>
    obtain ⟨hs,hm⟩ := divide_le _ ih.1
    rw [tail,pow_succ',mul_assoc]
    exact ⟨hs,hm.trans (Nat.mul_le_mul_left _ ih.2)⟩

theorem apply_le {f : ℕ → ℝ} {q : ℕ} {R : ℝ}
    (h : ∀ s : ℤ, -1000 ≤ s → s ≤ 1000 → |f ((q:ℤ)+s).toNat| ≤ R)
    (t : Terms) (ht : short t) :
    |DeepNewton.apply t f q| ≤ (mass t:ℝ)*R := by
  induction t with
  | nil => simp [DeepNewton.apply,mass]
  | cons p t ih =>
    obtain ⟨s,c⟩ := p
    rw [cons] at ht
    rw [apply_cons,weight_cons,Nat.cast_add,add_mul]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ (ih ht.2)
    rw [abs_mul,Int.cast_natAbs,Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (h s ht.1.1 ht.1.2) (abs_nonneg _)

end A002956.Explicit.Poly
