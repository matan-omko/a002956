import A002956.CoreTest

namespace A002956.CoreTypes
open Records LiftedParts Sieve Finset
noncomputable section
variable {n g q h s : ℕ}

def Window (_g q h s : ℕ) : Prop := 2≤h ∧ 12*h<q ∧ q+18*h≤2*s
instance (g q h s : ℕ) : Decidable (Window g q h s) := by unfold Window; infer_instance

def loss (n g q h s : ℕ) : Finset (Counts n) :=
  let w := @size n q
  let P := restricted w s 0 ∅
  if Window g q h s then
    failures w s 2 ((h-1)*g) (smallTypes n q (6*h)) ∪
    P.filter (fun v => ∃ i ∈ longTypes n q (h*h*g), 0<v i)
  else P

theorem loss_mem [NeZero n] (hd : q∣n) (hn : n=g*q)
    {a : Atom n} {v : Counts n} (le : v≤a.val) (p : Positive q v s) (hi : s≤q)
    (miss : ¬HasCore hd a (6*(h:ℤ))) : v ∈ loss n g q h s := by
  have hq := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have hw (i : Fin n) := (size_bounds hq i).1
  have all : v ∈ restricted (size q) s 0 ∅ :=
    (mem_restricted _ hw _ _ _ _).mpr ⟨p.mass,by simp⟩
  unfold loss
  dsimp only
  split
  · next hwin =>
    by_cases many : (h-1)*g ≤ (gaps q h v).card
    · exact mem_union_left _ ((mem_failures _ hw _ _ _ _ _).mpr ⟨p.mass,many⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨all,?_⟩
    by_contra H
    apply miss
    refine has_core hd hn hwin.1 hwin.2.1 le p hi hwin.2.2 (lt_of_not_ge many) ?_
    intro i hv
    by_contra! hl
    exact H ⟨i,mem_filter.mpr ⟨mem_univ _,hl⟩,Nat.pos_of_ne_zero hv⟩
  · exact all

def lossBound (n g q h s : ℕ) (x : ℝ) :=
  let r := (h-1)*g
  let factor := if Window g q h s then
    (Nat.choose (smallTypes n q (6*h)).card r:ℝ)*(1-x^(6*h*2))^r +
      ∑ i ∈ longTypes n q (h*h*g), x^(size q i)
    else 1
  factor * (∏ i : Fin n, (1-x^(size q i))⁻¹) / x^s

theorem loss_bound (hq : 0<q) {x : ℝ} (hx : 0<x) (hx' : x<1) :
    ((loss n g q h s).card : ℝ) ≤ lossBound n g q h s x := by
  have hw (i : Fin n) := (size_bounds hq i).1
  unfold lossBound loss
  dsimp only
  rw [le_div_iff₀ (by positivity)]
  split
  · have ha := many_missing (size q) hw s 2 (6*h) ((h-1)*g) (smallTypes n q (6*h))
      (fun _ hi => (mem_filter.mp hi).2) hx hx'
    have hb := large_parts (size q) hw s (longTypes n q (h*h*g)) hx hx'
    rw [add_mul]
    apply le_trans _ (add_le_add ha hb)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_union_le _ _) (by positivity)
  · have hh := fixed_set (size q) hw s 0 0 ∅ (by simp) hx hx'
    simpa using hh

end
end A002956.CoreTypes
