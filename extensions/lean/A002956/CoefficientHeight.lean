import A002956.CoeffNext

/-! # Uniform height of the divisor coefficients

The colour obstruction leaves at most L positive types at depth L. Evaluate
the same transfer on generalized binomial coefficients to control the j-th
Newton coefficient directly, with no height estimate on intermediate polynomials.
-/

namespace A002956.Deep
open Finset Transfer DeepProfile ProfileRow
noncomputable section

private theorem moment_bound {s : ℤ} {j L : ℕ} (hj : j ≤ L)
    (hs : |(s:ℝ)| ≤ (L:ℝ)^2 + L) :
    |(newtonCoeff s j:ℝ)| ≤ (2*(L:ℝ)+1)^(2*j) := by
  induction j with
  | zero => simp [newtonCoeff]
  | succ j ih =>
    rw [DeepNewton.next_binom]
    push_cast
    rw [abs_div, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ j+1 by positivity)]
    refine (div_le_self (by positivity) (by simp)).trans ?_
    rw [Nat.mul_succ, pow_add]
    apply mul_le_mul (ih (by omega)) _ (abs_nonneg _) (by positivity)
    have hj' : (j:ℝ) ≤ L := by exact_mod_cast (show j ≤ L by omega)
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) L]

private theorem moment_eval (z : ℤ) (j m : ℕ) (p : List ℤ) (hp : p.length ≤ m) :
    evalPoly (fun n => (newtonCoeff ((n:ℤ)+z) j:ℝ)) m p =
      (DeepNewton.coeff (descending ((m:ℤ)+z) p) j : ℝ) := by
  induction p generalizing m with
  | nil => simp [evalPoly, descending, DeepNewton.coeff]
  | cons a p ih =>
    cases m with
    | zero => simp at hp
    | succ m =>
      rw [evalPoly, descending, DeepNewton.coeff_cons, ih m (by simpa using hp),
        show (↑(m+1):ℤ)+z-1=(m:ℤ)+z by omega]
      push_cast
      rfl

private theorem transfer_bound {α σ : Type} (w cap : α → ℕ) (step : α → σ → σ)
    (score : σ → ℝ) {L j : ℕ} (hj : j ≤ L)
    (hc : ∀ i, cap i ≤ L) (hw : ∀ i, cap i * w i ≤ L)
    (hh : ∀ s, |score s| ≤ (2*(L:ℝ)+1)^(2*L))
    (z : ℤ) (xs : List α) (s : σ) (m : ℕ)
    (hx : |((m:ℤ)+z:ℤ) + (0:ℝ)| + (xs.length:ℝ)*L ≤ (L:ℝ)^2 + L) :
    |evaluate w cap step score (fun n => (newtonCoeff ((n:ℤ)+z) j:ℝ)) xs s m| ≤
       (2*(L:ℝ)+1)^(2*j + 2*L + xs.length) := by
  induction xs generalizing s m with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero] at hx
    rw [evaluate, abs_mul, List.length_nil, add_zero, pow_add]
    exact mul_le_mul (moment_bound hj hx) (hh s) (abs_nonneg _) (by positivity)
  | cons i xs ih =>
    let R := (2*(L:ℝ)+1)^(2*j + 2*L + xs.length)
    have hr : 0 ≤ R := by unfold R; positivity
    simp only [add_zero, List.length_cons, Nat.cast_add, Nat.cast_one] at hx
    have h1 : |((m:ℤ)+z:ℤ) + (0:ℝ)| + (xs.length:ℝ)*L ≤ (L:ℝ)^2 + L := by
      rw [add_zero]; linarith [Nat.cast_nonneg (α:=ℝ) L]
    have he (a : ℕ) (ha : a ≤ m) (ha' : a ≤ L) (s' : σ) :
        |evaluate w cap step score (fun n => (newtonCoeff ((n:ℤ)+z) j:ℝ)) xs s' (m-a)| ≤ R := by
      apply ih
      have e : ((↑(m-a):ℤ)+z:ℤ) + (0:ℝ) = (↑((m:ℤ)+z):ℝ) - a := by
        rw [Int.natCast_sub ha]
        push_cast
        ring
      rw [e]
      have hab := abs_sub (↑((m:ℤ)+z):ℝ) (a:ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg a : (0:ℝ) ≤ a)] at hab
      have hal : (a:ℝ) ≤ L := by exact_mod_cast ha'
      linarith
    rw [evaluate]
    refine (abs_add_le _ _).trans ((add_le_add (ih s m h1)
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (g:=fun _ => 2*R) ?_))).trans ?_)
    · intro k hk
      split
      · next h =>
        have hk' : (k+1)*w i ≤ L :=
          (Nat.mul_le_mul_right _ (mem_range.mp hk)).trans (hw i)
        exact (abs_sub _ _).trans ((add_le_add (he _ h hk' _) (he _ h hk' _)).trans_eq
          (two_mul R).symm)
      · rw [abs_zero]; positivity
    · rw [sum_const, card_range, nsmul_eq_mul, List.length_cons, ← Nat.add_assoc, pow_succ]
      change R + _ ≤ R * _
      have hcap : (cap i:ℝ) ≤ L := by exact_mod_cast hc i
      nlinarith

private theorem stencil_bound {g b j L : ℕ} (hg : 0<g) (hL : g+2*j ≤ L)
    (hb : b ≤ L) (hbg : b*g ≤ L) :
    |(DeepNewton.coeff (stencil g b) j:ℝ)| ≤ (2*(L:ℝ)+1)^(2*j+2*L+L) := by
  letI : NeZero g := ⟨hg.ne'⟩
  let m := (rowPoly g b).length
  let z := (b:ℤ) - m
  have he : (m:ℤ)+z=b := by dsimp [z]; omega
  have hh (s : ℕ → ZMod g → Prop) : |ledgerScore g b s| ≤ (2*(L:ℝ)+1)^(2*L) := by
    rw [ledgerScore, abs_of_nonneg (Nat.cast_nonneg _)]
    have h := Nat.card_le_card_of_injective
      (Subtype.val : {v : Balance.Ledger g b // Admissible s v} → Balance.Ledger g b)
      Subtype.val_injective
    have hu : Nat.card (Balance.Ledger g b) ≤ (2*L+1)^(2*L) := by
      simp only [Balance.Ledger, Nat.card_fun, Nat.card_prod]
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
      rw [Nat.add_mul, one_mul]
      exact (Nat.pow_le_pow_left (show g+b+1 ≤ 2*L+1 by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast h.trans hu
  have hmain := transfer_bound (fun i : Fin b × Fin g => i.1.val+1)
    (fun i => b/(i.1.val+1)) (fun i => addPair b (i.1.val+1) (i.2.val : ZMod g))
    (ledgerScore g b) (L:=L) (j:=j) (by omega) (fun i => (Nat.div_le_self _ _).trans hb)
    (fun i => (Nat.div_mul_le_self _ _).trans hb) hh z
    ((List.finRange b).product (List.finRange g)) (fun n r => n=0 ∧ r=0) m
  have hlen : ((List.finRange b).product (List.finRange g)).length = b*g := by
    exact (List.length_product _ _).trans (by simp)
  simp only [hlen, he, Int.cast_natCast, add_zero,
    abs_of_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b)] at hmain
  rw [rowPoly_correct, moment_eval _ _ _ _ le_rfl, he] at hmain
  apply (hmain ?_).trans
  · exact pow_le_pow_right₀ (by simp) (by omega)
  · have hb' : (b:ℝ) ≤ L := by exact_mod_cast hb
    have hbg' : ((b*g:ℕ):ℝ) ≤ L := by exact_mod_cast hbg
    nlinarith

/-- One bound for the integer numerators at every order and every colour. -/
theorem coeff_bound {g j L : ℕ} (hg : 0<g) (hL : g+2*j ≤ L) :
    |(g:ℝ) * (coeff g j : ℝ)| ≤ (2*(L:ℝ)+1)^(4*L) := by
  let R := 2*(L:ℝ)+1
  have hr : 1 ≤ R := by unfold R; simp
  have h0 : 0 ≤ R := zero_le_one.trans hr
  have hb (b : ℕ) (h : b ∈ kept (g+2*j) g) :
      |(DeepNewton.coeff (stencil g b) j:ℝ)| ≤ R^(2*j+2*L+L) := by
    have hb := mem_range.mp (mem_filter.mp h).1
    by_cases he : b*g ≤ L
    · exact stencil_bound hg hL (by omega) he
    have hb' : 0 < b := by by_contra! hz; simp [show b=0 by omega] at he
    have hm : g*(b-1)+g = b*g := by
      rw [← Nat.mul_succ, show (b-1).succ=b by omega, Nat.mul_comm]
    have hv : j < LiftedParts.colourDepth g b := by
      unfold LiftedParts.colourDepth
      omega
    rw [colour_vanish hg hb' hv, Rat.cast_zero, abs_zero]
    exact pow_nonneg h0 _
  have hcard : ((kept (g+2*j) g).card:ℝ) ≤ R := by
    have h1 : (kept (g+2*j) g).card ≤ L :=
      (card_le_card (filter_subset _ _)).trans ((card_range _).le.trans hL)
    unfold R
    exact_mod_cast (show (kept (g+2*j) g).card ≤ 2*L+1 by omega)
  rw [coeff, Rat.cast_div, Rat.cast_natCast, Rat.cast_sum,
    mul_div_cancel₀ _ (by positivity : (g:ℝ) ≠ 0)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ _ hb).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hcard (pow_nonneg h0 _)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ hr (by omega)

/-- Absorb the coefficient height into the partition difference estimate. -/
theorem uniform_convert {g j q n : ℕ} {z : ℝ} (hz : 128 ≤ z) (he : z^32 = (n:ℝ))
    (hg : 0 < g) (hL : (↑(g+2*j:ℕ):ℝ) ≤ z)
    (hd : |delta (partitionPart g) j q| * z^(6*g+12*j) ≤ Descent.Z n) :
    |(coeff g j : ℝ) * delta (partitionPart g) j q| ≤
      Descent.Z n / (n:ℝ)^((↑(g+2*j:ℕ):ℝ)/32) := by
  let L := g+2*j
  have hz' : 1 ≤ z := by linarith
  have hz0 : 0 < z := by linarith
  have hv : |(coeff g j:ℝ)| ≤ z^(5*L) := by
    have hh := coeff_bound (L:=L) (j:=j) hg le_rfl
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg g : (0:ℝ) ≤ g)] at hh
    have hg' : 1 ≤ (g:ℝ) := by exact_mod_cast hg
    apply (le_mul_of_one_le_left (abs_nonneg _) hg').trans
    apply hh.trans
    rw [pow_mul _ 4 L, pow_mul z 5 L]
    apply pow_le_pow_left₀ (by positivity)
    change (L:ℝ) ≤ z at hL
    apply (pow_le_pow_left₀ (by positivity : 0 ≤ 2*(L:ℝ)+1)
      (by linarith : 2*(L:ℝ)+1 ≤ 3*z) 4).trans
    rw [mul_pow, show 5 = 4+1 from rfl, pow_succ' z 4]
    exact mul_le_mul_of_nonneg_right (by norm_num; linarith) (by positivity)
  have heq : (n:ℝ)^((L:ℝ)/32) = z^L := by
    rw [← he, ← Real.rpow_natCast_mul hz0.le, ← Real.rpow_natCast z L]
    congr 1
    push_cast
    ring
  rw [heq, abs_mul, mul_comm]
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_trans _ hd
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ z^L)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ hz' (by unfold L; omega)

end
end A002956.Deep
