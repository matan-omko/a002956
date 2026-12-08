import A002956.HeightSharpTransfer
import A002956.HeightSharpKernel

/-! Row-sensitive Newton heights. Retain the per-type mass cap L/g
instead of L, so all shifts are bounded by L²/g. -/
namespace A002956.Deep
open Finset Transfer DeepProfile ProfileRow Real
noncomputable section

private theorem scaled_moment_aux {s : ℤ} {j L : ℕ} {B : ℝ} (hB : 1 ≤ B) (hj : 2*j ≤ L)
    (hs : |(s:ℝ)| ≤ (L:ℝ)*B) :
    |(newtonCoeff s j:ℝ)| ≤ ((2*B)*L)^j / j.factorial := by
  induction j with
  | zero => simp [newtonCoeff]
  | succ j ih =>
    rw [DeepNewton.next_binom]
    push_cast
    rw [abs_div,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ j+1 by positivity)]
    have hh : |(s:ℝ)-j| ≤ (2*B)*L := by
      have hj' : 2*((j:ℝ)+1) ≤ L := by exact_mod_cast hj
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
      nlinarith [Nat.cast_nonneg (α:=ℝ) L]
    apply (div_le_div_of_nonneg_right
      (mul_le_mul (ih (by omega)) hh (abs_nonneg _) (by have := zero_le_one.trans hB; positivity)) (by positivity)).trans_eq
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

private theorem scaled_moment {s : ℤ} {j L : ℕ} {B : ℝ} (hB : 1 ≤ B) (hj : 2*j ≤ L)
    (hs : |(s:ℝ)| ≤ (L:ℝ)*B) :
    |(newtonCoeff s j:ℝ)| ≤ (2*B)^j * 3^L := by
  have : 0 ≤ B := zero_le_one.trans hB
  apply (scaled_moment_aux hB hj hs).trans
  rw [mul_pow,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (pow_div_factorial_le_exp _ (by positivity) _).trans
  rw [← mul_one (L:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [exp_one_lt_d9]) _

private theorem scaled_transfer {α σ : Type} (w cap : α → ℕ) (step : α → σ → σ)
    (score : σ → ℝ) {L j : ℕ} {D B : ℝ} (hB : 1 ≤ B) (hj : 2*j ≤ L)
    (hw : ∀ i, (↑(cap i * w i : ℕ) : ℝ) ≤ B) (P : σ → Prop)
    (hstep : ∀ i s, P s → P (step i s)) (hh : ∀ s, P s → |score s| ≤ D)
    (z : ℤ) (xs : List α) (s : σ) (m : ℕ) (hs : P s)
    (hx : ((m:ℤ)+z:ℤ) + (0:ℝ) ≤ (L:ℝ)*B ∧
      (xs.length:ℝ)*B - (↑((m:ℤ)+z):ℝ) ≤ (L:ℝ)*B) :
    |evaluate w cap step score (fun n => (newtonCoeff ((n:ℤ)+z) j:ℝ)) xs s m| ≤
       (2*B)^j * 3^L * D * (xs.map (fun i => (1:ℝ)+2*(cap i:ℝ))).prod := by
  have hB0 := zero_le_one.trans hB
  induction xs generalizing s m with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, zero_mul, zero_sub, add_zero] at hx
    have ha : |(↑((m:ℤ)+z):ℝ)| ≤ (L:ℝ)*B := abs_le.mpr ⟨by linarith [hx.2],hx.1⟩
    rw [evaluate, abs_mul, List.map_nil, List.prod_nil,mul_one]
    exact mul_le_mul (scaled_moment hB hj ha) (hh s hs) (abs_nonneg _) (by positivity)
  | cons i xs ih =>
    let R := (2*B)^j * 3^L * D * (xs.map (fun i => (1:ℝ)+2*(cap i:ℝ))).prod
    simp only [add_zero, List.length_cons, Nat.cast_add, Nat.cast_one] at hx
    have h1 : ((m:ℤ)+z:ℤ) + (0:ℝ) ≤ (L:ℝ)*B ∧
        (xs.length:ℝ)*B - (↑((m:ℤ)+z):ℝ) ≤ (L:ℝ)*B := by
      rw [add_zero]; exact ⟨hx.1,by linarith [hx.2,Nat.cast_nonneg (α:=ℝ) L]⟩
    have hr : 0 ≤ R := (abs_nonneg _).trans (ih s m hs h1)
    have he (a : ℕ) (ha : a ≤ m) (ha' : (a:ℝ) ≤ B) (s' : σ) (hs' : P s') :
        |evaluate w cap step score (fun n => (newtonCoeff ((n:ℤ)+z) j:ℝ)) xs s' (m-a)| ≤ R := by
      apply ih _ _ hs'
      have e : ((↑(m-a):ℤ)+z:ℤ) + (0:ℝ) = (↑((m:ℤ)+z):ℝ) - a := by
        rw [Int.natCast_sub ha]
        push_cast
        ring
      rw [add_zero] at e
      rw [add_zero,e]
      have hal : (a:ℝ) ≤ B := ha'
      exact ⟨by linarith [hx.1,Nat.cast_nonneg (α:=ℝ) a],by linarith [hx.2]⟩
    have hf (k : ℕ) : P ((step i)^[k] s) := by
      induction k with
      | zero => exact hs
      | succ k ihk => rw [Function.iterate_succ_apply']; exact hstep i _ ihk
    rw [evaluate]
    refine (abs_add_le _ _).trans ((add_le_add (ih s m hs h1)
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (g:=fun _ => 2*R) ?_))).trans_eq ?_)
    · intro k hk
      split
      · next h =>
        have hk' : (↑((k+1)*w i:ℕ):ℝ) ≤ B :=
          le_trans (by exact_mod_cast Nat.mul_le_mul_right (w i) (mem_range.mp hk)) (hw i)
        exact (abs_sub _ _).trans ((add_le_add (he _ h hk' _ (hf (k+1))) (he _ h hk' _ (hf k))).trans_eq
          (two_mul R).symm)
      · rw [abs_zero]; positivity
    · rw [sum_const,card_range,nsmul_eq_mul,List.map_cons,List.prod_cons]
      unfold R
      ring

private theorem scaled_stencil {g b j L : ℕ} (hg : 0<g) (hL : g+2*j ≤ L)
    (hb : b ≤ L) (hbg : b*g ≤ L) :
    |(DeepNewton.coeff (stencil g b) j:ℝ)| ≤ 4^g * (2*((L:ℝ)/g))^j * 41^L := by
  have gp : (0:ℝ) < g := by positivity
  have hB : (1:ℝ) ≤ (L:ℝ)/g := (le_div_iff₀ gp).mpr (by rw [one_mul]; exact_mod_cast (show g ≤ L by omega))
  have hbB : (b:ℝ) ≤ (L:ℝ)/g := (le_div_iff₀ gp).mpr (by exact_mod_cast hbg)
  letI : NeZero g := ⟨hg.ne'⟩
  let m := (rowPoly g b).length
  let z := (b:ℤ) - m
  have he : (m:ℤ)+z=b := by dsimp [z]; omega
  have hmain := scaled_transfer (fun i : Fin b × Fin g => i.1.val+1)
    (fun i => b/(i.1.val+1)) (fun i => addPair b (i.1.val+1) (i.2.val : ZMod g))
    (ledgerScore g b) (L:=L) (j:=j) (D:=4^g*2^L) hB (by omega)
    (fun i => le_trans (by exact_mod_cast Nat.div_mul_le_self b (i.1.val+1)) hbB)
    (fun s => s 0 0) (fun _ _ h => Or.inl h)
    (height_ledger_zero hg hbg) z
    ((List.finRange b).product (List.finRange g)) (fun n r => n=0 ∧ r=0) m ⟨rfl,rfl⟩
  have hlen : ((List.finRange b).product (List.finRange g)).length = b*g := by
    exact (List.length_product _ _).trans (by simp)
  simp only [hlen, he, Int.cast_natCast, add_zero] at hmain
  rw [rowPoly_correct, height_eval _ _ _ _ le_rfl, he] at hmain
  apply (hmain ?_).trans
  · apply (mul_le_mul_of_nonneg_left (height_caps hbg) (by positivity)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 3*2*(27/4)) (by norm_num : (3:ℝ)*2*(27/4) ≤ 41) L) (by positivity))
    simp only [mul_pow]
    exact le_of_eq (by ring)
  · have hb' : (b:ℝ) ≤ L := by exact_mod_cast hb
    have hbg' : ((b*g:ℕ):ℝ) ≤ L := by exact_mod_cast hbg
    have h1 : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    constructor
    · exact hb'.trans (le_mul_of_one_le_right (by positivity) hB)
    · exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_right hbg' (by positivity))

theorem scaled_height {g i L : ℕ} (hg : 0 < g) (h : g+2*i ≤ L) :
    |(coeff g i : ℝ)| * ((g:ℝ)/L)^i ≤ (2000:ℝ)^L := by
  have gp : (0:ℝ) < g := by positivity
  have lp : 0 < L := by omega
  have hb (b : ℕ) (hm : b ∈ kept (g+2*i) g) :
      |(DeepNewton.coeff (stencil g b) i:ℝ)| * ((g:ℝ)/L)^i ≤ (328:ℝ)^L := by
    have hk := mem_range.mp (mem_filter.mp hm).1
    by_cases he : b*g ≤ L
    · apply (mul_le_mul_of_nonneg_right (scaled_stencil hg h (by omega) he)
          (by positivity : (0:ℝ) ≤ ((g:ℝ)/L)^i)).trans
      calc
        _ = 4^g * (2:ℝ)^i * 41^L := by
          rw [show (4:ℝ)^g * (2*(L/g:ℝ))^i * 41^L * ((g:ℝ)/L)^i =
            4^g * ((2*(L/g:ℝ))^i * ((g:ℝ)/L)^i) * 41^L by ring,
            ← mul_pow,show 2*((L:ℝ)/g)*(g/L)=2 by field_simp]
        _ ≤ 4^L * (2:ℝ)^L * 41^L := by gcongr <;> norm_num <;> omega
        _ = _ := by rw [←mul_pow,←mul_pow]; norm_num
    have hb' : 0 < b := by by_contra! hz; simp [show b=0 by omega] at he
    have hm : g*(b-1)+g = b*g := by
      rw [← Nat.mul_succ, show (b-1).succ=b by omega, Nat.mul_comm]
    have hv : i < LiftedParts.colourDepth g b := by
      unfold LiftedParts.colourDepth
      omega
    rw [colour_vanish hg hb' hv,Rat.cast_zero,abs_zero,zero_mul]
    positivity
  have hc : (kept (g+2*i) g).card ≤ L :=
    (card_le_card (filter_subset _ _)).trans ((card_range _).le.trans h)
  rw [coeff,Rat.cast_div,Rat.cast_natCast,Rat.cast_sum,abs_div,abs_of_pos gp]
  apply (mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) (by exact_mod_cast hg : (1:ℝ) ≤ g))
    (by positivity : (0:ℝ) ≤ ((g:ℝ)/L)^i)).trans
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity : (0:ℝ) ≤ ((g:ℝ)/L)^i)).trans
  rw [sum_mul]
  apply (sum_le_card_nsmul _ _ _ hb).trans
  rw [nsmul_eq_mul]
  have hc' : ((kept (g+2*i) g).card:ℝ) ≤ 2^L := by
    exact_mod_cast hc.trans (Nat.lt_two_pow_self (n:=L)).le
  apply (mul_le_mul_of_nonneg_right hc' (by positivity : (0:ℝ) ≤ 328^L)).trans
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end
end A002956.Deep
