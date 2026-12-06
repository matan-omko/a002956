import A002956.Concentration

namespace A002956.Vertical
open Finset
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def jump (B : Finset G) (x y : G) : ℕ := if y∈B ∧ y+x∉B then 1 else 0
def delta (B : Finset G) (x : G) := ∑ y, jump B x y

theorem subadd (B : Finset G) (x z : G) :
    delta B (x+z) ≤ delta B x + delta B z := by
  have h : ∑ y, jump B z (y+x) = delta B z := Equiv.sum_comp (Equiv.addRight x) (jump B z)
  rw [← h,delta,delta,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  unfold jump
  rw [← add_assoc]
  by_cases h : y+x∈B <;> simp [h] <;> split_ifs <;> simp_all

theorem average (B : Finset G) :
    ∑ x, delta B x = B.card * (Fintype.card G-B.card) := by
  unfold delta
  rw [sum_comm]
  have h (y : G) : ∑ x, jump B x y = if y ∈ B then Fintype.card G-B.card else 0 := by
    by_cases hy : y∈B
    · rw [if_pos hy]
      simp only [jump,hy,true_and]
      rw [show (∑ x : G, if y+x∉B then 1 else 0 : ℕ) =
        ∑ x : G, if x∉B then 1 else 0 from
          Equiv.sum_comp (Equiv.addLeft y) (fun x => if x∉B then (1:ℕ) else 0)]
      rw [← sum_filter,show univ.filter (fun x => x∉B) = Bᶜ by ext; simp]
      simp [card_compl]
    · simp [jump,hy]
  simp_rw [h]
  simp [← sum_filter]

theorem delta_neg (B : Finset G) (x : G) : delta B (-x) = delta B x := by
  have e : ∑ y : G, jump B (-x) (y+x) = delta B (-x) :=
    Equiv.sum_comp (Equiv.addRight x) (jump B (-x))
  have h : ∑ y : G, (if y+x∈B then 1 else 0 : ℕ) =
      ∑ y : G, (if y∈B then 1 else 0 : ℕ) :=
    Equiv.sum_comp (Equiv.addRight x) (fun y => if y∈B then (1:ℕ) else 0)
  rw [←e]
  apply Nat.add_right_cancel (m:=∑ y : G, (if y∈B then 1 else 0 : ℕ))
  conv_rhs => rw [←h, delta]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hy : y∈B <;> by_cases hz : y+x∈B <;> simp [jump,hy,hz]

theorem crossing (B D : Finset G) (span : ∀ x : G, x∈AddSubgroup.closure (D:Set G))
    (T : ℕ) (large : ∃ x, T<delta B x) :
    ∃ u, T<delta B u ∧ delta B u ≤ T + D.sup (delta B) := by
  by_contra! fail
  have step (x : G) (hx : delta B x ≤ D.sup (delta B)) (y : G)
      (hy : delta B y ≤ T) : delta B (y+x) ≤ T := by
    by_contra! gt
    exact (not_le_of_gt (fail _ gt)) ((subadd B y x).trans (Nat.add_le_add hy hx))
  have safe (x : G) : ∀ y : G, delta B y ≤ T →
      delta B (y+x) ≤ T ∧ delta B (y+ -x) ≤ T := by
    induction (span x) using AddSubgroup.closure_induction with
    | mem x hx =>
      exact fun y hy => ⟨step x (le_sup hx) y hy,step (-x) (by rw [delta_neg]; exact le_sup hx) y hy⟩
    | one => simp
    | mul x z _ _ hi hj =>
      intro y hy
      have he := hi y hy
      constructor
      · rw [← add_assoc]
        exact (hj _ he.1).1
      · rw [neg_add,← add_assoc]
        exact (hj _ he.2).2
    | inv x _ hi =>
      intro y hy
      simpa using (hi y hy).symm
  obtain ⟨x,hx⟩ := large
  have he := (safe x 0 (by simp [delta,jump])).1
  rw [zero_add] at he
  omega

/-- Packing translates at spaced levels of the subadditive boundary
avoids constructing a shortest path in the Cayley graph. -/
theorem pack (B D : Finset G) (span : ∀ x : G, x∈AddSubgroup.closure (D:Set G))
    {k : ℕ} (large : Fintype.card G < k*D.card) (x : G) :
    delta B x ≤ 3*k*D.sup (delta B) := by
  let L := D.sup (delta B)
  by_contra! gt
  have level (i : Fin k) : ∃ u : G, 3*i.val*L<delta B u ∧ delta B u ≤ 3*i.val*L+L := by
    apply crossing B D span
    exact ⟨x,lt_of_le_of_lt (by dsimp [L]; gcongr; exact i.isLt.le) gt⟩
  choose u hu using level
  let f (p : Fin k × ↥D) := u p.1 + p.2.val
  have band (p : Fin k × ↥D) :
      3*p.1.val*L < delta B (f p)+L ∧ delta B (f p)+L ≤ 3*(p.1.val+1)*L := by
    have hd : delta B p.2.val ≤ L := le_sup p.2.property
    have hl := subadd B (f p) (-p.2.val)
    rw [delta_neg,show f p + -p.2.val = u p.1 by unfold f; abel] at hl
    have hh : delta B (f p) ≤ delta B (u p.1) + delta B p.2.val := subadd _ _ _
    constructor <;> linarith [(hu p.1).1,(hu p.1).2]
  have inj : Function.Injective f := by
    have le (a b : Fin k × ↥D) (e : f a = f b) : b.1.val≤a.1.val := by
      by_contra! lt
      have h := (band b).1
      rw [←e] at h
      have he : 3*(a.1.val+1)*L ≤ 3*b.1.val*L :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lt)
      exact (not_le_of_gt h) ((band a).2.trans he)
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have he : i=j := Fin.ext (Nat.le_antisymm (le _ _ h.symm) (le _ _ h))
    subst j
    have : a = b := Subtype.ext (add_left_cancel (show u i + a.val = u i + b.val from h))
    rw [this]
  have he := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at he
  exact (not_le_of_gt large) he

theorem grow_direction (B D : Finset G) (span : ∀ x : G, x∈AddSubgroup.closure (D:Set G))
    {k : ℕ} (large : Fintype.card G < k*D.card) :
    ∃ d∈D, B.card * (Fintype.card G - B.card) ≤ Fintype.card G * (3*k) * delta B d := by
  have hd : D.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt large))
  obtain ⟨d,h,he⟩ := exists_mem_eq_sup D hd (delta B)
  refine ⟨d,h,?_⟩
  have hs := sum_le_sum (s:=univ) (fun x _ => pack B D span large x)
  rw [average,sum_const,card_univ,smul_eq_mul,he,← mul_assoc] at hs
  exact hs

end
end A002956.Vertical
