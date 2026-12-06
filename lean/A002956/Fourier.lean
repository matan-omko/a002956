import A002956.Occurrences
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

namespace A002956.Fourier
open Finset ZMod AddChar
noncomputable section
variable {n m d : ℕ} [NeZero n] {ι : Type} [Fintype ι]

def geom (m : ℕ) (z : ℂ) := ∑ j : Fin m, z^j.val

theorem norm_char (x : ZMod n) : ‖stdAddChar x‖ = 1 := Circle.norm_coe _

theorem geom_le (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) : ‖geom m z‖ ≤ m := by
  simpa [norm_pow,hz] using norm_sum_le (univ : Finset (Fin m)) (fun i => z^i.val)

theorem chord (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) : ‖geom m z‖ * ‖z-1‖ ≤ 2 := by
  have eq : geom m z * (z-1) = z^m - 1 := by
    unfold geom
    rw [Fin.sum_univ_eq_sum_range (fun i => z^i), geom_sum_mul]
  rw [← norm_mul,eq]
  have h := norm_sub_le (z^m) 1
  simpa [norm_pow,hz,one_add_one_eq_two] using h

def word (f : ι → ZMod n) (v : ι → Fin m) := ∑ j, (v j).val • f j
def walk (f : ι → ZMod n) (v : Fin d → ι → Fin m) := ∑ l, word f (v l)
def coeff (f : ι → ZMod n) (m : ℕ) (u : ZMod n) :=
  ∏ j, geom m (stdAddChar (f j*u))

omit [Fintype ι] in
theorem char_sum (s : Finset ι) (a : ι → ZMod n) (u : ZMod n) :
    stdAddChar ((∑ j ∈ s, a j)*u) = ∏ j ∈ s, stdAddChar (a j*u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [sum_insert h,add_mul,map_add_eq_mul,ih,prod_insert h]

open scoped Classical
theorem expand (f : ι → ZMod n) (m d : ℕ) (u : ZMod n) :
    coeff f m u ^ d = ∑ v : Fin d → ι → Fin m, stdAddChar (walk f v * u) := by
  classical
  have h : coeff f m u = ∑ w : ι → Fin m, stdAddChar (word f w * u) := by
    unfold coeff geom
    rw [Fintype.prod_sum (fun j (a : Fin m) => stdAddChar (f j*u)^a.val)]
    apply sum_congr rfl
    intro w _
    simp only [word,char_sum,smul_mul_assoc,map_nsmul_eq_pow]
  conv_lhs => rw [h,← Fintype.card_fin d,← card_univ,← prod_const]
  rw [Fintype.prod_sum (fun _ : Fin d => fun w : ι → Fin m => stdAddChar (word f w*u))]
  simp only [walk,char_sum]

theorem missing (f : ι → ZMod n) (t : ZMod n)
    (h : ∀ v : Fin d → ι → Fin m, walk f v ≠ t) :
    ∑ u : ZMod n, stdAddChar (-t*u) * coeff f m u ^ d = 0 := by
  simp_rw [expand,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro v _
  have hx : -t + walk f v ≠ 0 := by rw [add_comm,← sub_eq_add_neg]; exact sub_ne_zero.mpr (h v)
  simp_rw [← map_add_eq_mul,← add_mul]
  exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n hx)

theorem single_small (f : ι → ZMod n) (u : ZMod n) (i : ι)
    (h : 4 < (m:ℝ)*‖stdAddChar (f i*u)-1‖) :
    ‖coeff f m u‖ ≤ (m:ℝ)^Fintype.card ι/2 := by
  classical
  let a (j : ι) := ‖geom m (stdAddChar (f j*u))‖
  have hi : 2 * a i ≤ m := by
    have ht := chord _ (norm_char (f i*u)) m
    by_contra! hh
    exact (not_lt_of_ge (show (2:ℝ)*a i*‖stdAddChar (f i*u)-1‖ ≤ 4 by
      dsimp [a]; linarith)) (h.trans_le (mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)))
  have ha : ∏ j ∈ univ.erase i, a j ≤ ∏ _j ∈ univ.erase i, (m:ℝ) :=
    prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => geom_le _ (norm_char _) _)
  rw [coeff,norm_prod,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  change (∏ j, a j)*2 ≤ _
  rw [← prod_erase_mul _ _ (mem_univ i),mul_assoc,mul_comm (a i)]
  apply (mul_le_mul ha hi (by unfold a; positivity) (by positivity)).trans_eq
  rw [prod_erase_mul _ (fun _ => (m:ℝ)) (mem_univ i),prod_const,card_univ]

theorem spectral (f : ι → ZMod n) (t : ZMod n) (hm : 0<m) (hd : n<2^d)
    (h : ∀ v : Fin d → ι → Fin m, walk f v ≠ t) :
    ∃ u : ZMod n, u ≠ 0 ∧ ∀ i, (m:ℝ)*‖stdAddChar (f i*u)-1‖ ≤ 4 := by
  classical
  by_contra! hn
  let A := (m:ℝ)^Fintype.card ι
  let S := (univ : Finset (ZMod n)).erase 0
  let F (u : ZMod n) := stdAddChar (-t*u)*coeff f m u^d
  have le : ‖∑ u ∈ S, F u‖ ≤ ∑ _u ∈ S, (A/2)^d := by
    apply norm_sum_le_of_le
    intro u hu
    obtain ⟨i,hi⟩ := hn u (mem_erase.mp hu).1
    rw [show F u = _ from rfl,norm_mul,norm_char,one_mul,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (single_small f u i hi) _
  have hz : ∑ u ∈ S, F u = -F 0 :=
    eq_neg_of_add_eq_zero_left ((sum_erase_add univ F (mem_univ 0)).trans (missing f t h))
  have h0 : ‖F 0‖ = A^d := by
    simp [F,coeff,geom,A,norm_pow]
  rw [hz,norm_neg,h0,sum_const,nsmul_eq_mul,div_pow,← mul_div_assoc,
    le_div_iff₀ (by positivity)] at le
  have hs : S.card ≤ n := by simpa [ZMod.card] using card_le_univ S
  have hs' : (S.card:ℝ) < 2^d := by exact_mod_cast hs.trans_lt hd
  exact (not_lt_of_ge le) (by rw [mul_comm (A^d)]; exact mul_lt_mul_of_pos_right hs' (by unfold A; positivity))

theorem small_basis (Y : Finset (ZMod n)) (hd : n < 2^d) :
    ∃ D ⊆ Y, D.card ≤ d ∧ Y ⊆ D.addSpan := by
  apply exists_subset_addSpan_card_le_of_forall_addDissociated
  intro D _ h
  have hi : D.powerset.card ≤ (univ : Finset (ZMod n)).card := by
    apply card_le_card_of_injOn (fun s : Finset (ZMod n) => ∑ i ∈ s, i) (fun _ _ => mem_univ _)
    intro s hs t ht he
    exact h (coe_subset.mpr (mem_powerset.mp hs)) (coe_subset.mpr (mem_powerset.mp ht)) he
  rw [card_powerset,card_univ,ZMod.card] at hi
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hi.trans hd.le)

theorem chord_lower (x : ℝ) (hx : |x| ≤ Real.pi/2) :
    4/Real.pi*|x| ≤ ‖Complex.exp (2*(x:ℂ)*Complex.I)-1‖ := by
  have e : (Complex.exp (2*(x:ℂ)*Complex.I)-1)*Complex.exp (↑(-x)*Complex.I) =
      Complex.exp (↑x*Complex.I)-Complex.exp (↑(-x)*Complex.I) := by
    rw [sub_mul,one_mul,← Complex.exp_add]
    push_cast
    ring_nf
  rw [← mul_one ‖_ - (1:ℂ)‖,← Complex.norm_exp_ofReal_mul_I (-x),← norm_mul,e]
  apply le_trans _ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im,Real.sin_neg,
    sub_neg_eq_add,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := Real.mul_abs_le_abs_sin hx
  rw [show (4:ℝ)/Real.pi*|x| = 2*(2/Real.pi*|x|) by ring]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem rep_le (z : ZMod n) (h : (m:ℝ)*‖stdAddChar z-1‖ ≤ 4) :
    (m:ℤ)*|rep n z.val| ≤ (n:ℤ) := by
  let r := rep n z.val
  have hn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have hπ := Real.pi_pos
  have hr : 2*|(r:ℝ)| ≤ (n:ℝ) := by exact_mod_cast Records.centered (NeZero.pos n) z.val
  let x := Real.pi*(r:ℝ)/n
  have hx : |x| = Real.pi*|(r:ℝ)|/n := by
    rw [abs_div,abs_mul,abs_of_pos hπ,abs_of_pos hn]
  have hh : |x| ≤ Real.pi/2 := by
    rw [hx,div_le_div_iff₀ hn (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_le_mul_of_nonneg_left hr hπ.le]
  have hz : (r : ZMod n) = z := (Records.rep_mod _ _).trans (ZMod.natCast_zmod_val z)
  have he : stdAddChar z = Complex.exp (2*(x:ℂ)*Complex.I) := by
    conv_lhs => rw [← hz, stdAddChar_coe]
    unfold x
    push_cast
    congr 1
    ring
  rw [he] at h
  have hbound := (mul_le_mul_of_nonneg_left (chord_lower x hh)
    (show 0≤(m:ℝ) by positivity)).trans h
  rw [hx,show (4:ℝ)/Real.pi*(Real.pi*|(r:ℝ)|/n) = 4*|(r:ℝ)|/n by field_simp; ring,
    ← mul_div_assoc,div_le_iff₀ hn] at hbound
  have hf : (m:ℝ)*|(r:ℝ)| ≤ n := by linarith
  exact_mod_cast hf

/-- A missing walk endpoint forces a single nonzero frequency giving small
integer representatives simultaneously on the entire signed span. -/
theorem compress (Y : Finset (ZMod n)) (hm : 0<m) (hd : n<2^d)
    (miss : ∀ D ⊆ Y, D.card ≤ d → ∃ t : ZMod n,
      ∀ v : Fin d → ↥D → Fin m, walk (fun j : ↥D => j.val) v ≠ t) :
    ∃ u : ZMod n, u≠0 ∧ ∀ y ∈ Y, ∃ w : ℤ, (w : ZMod n)=y*u ∧
      (m:ℤ)*|w| ≤ (d:ℤ)*n := by
  obtain ⟨D,hD,hcard,hspan⟩ := small_basis Y hd
  obtain ⟨t,ht⟩ := miss D hD hcard
  obtain ⟨u,hu,hs⟩ := spectral (fun j : ↥D => j.val) t hm hd ht
  refine ⟨u,hu,?_⟩
  intro y hy
  obtain ⟨ε,hε,he⟩ := mem_addSpan.mp (hspan hy)
  refine ⟨∑ j ∈ D, ε j * rep n (j*u).val,?_,?_⟩
  · rw [← he,sum_mul,Int.cast_sum]
    apply sum_congr rfl
    intro j _
    rw [Int.cast_mul,Records.rep_mod,ZMod.natCast_zmod_val,zsmul_eq_mul,mul_assoc]
  · calc
      _ ≤ (m:ℤ)*∑ j ∈ D, |ε j * rep n (j*u).val| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ∑ _j ∈ D, (n:ℤ) := by
        rw [mul_sum]
        apply sum_le_sum
        intro j hj
        have hh := rep_le (j*u) (hs ⟨j,hj⟩)
        rcases hε j with h'|h'|h' <;> simp [h',hh]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end
end A002956.Fourier
