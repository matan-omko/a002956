import SieveFrame
import SieveGeometric

namespace A002956.ColorSieve
open Real Finset LiftedParts
noncomputable section
variable {g b q : ℕ}

abbrev HighIx (g q b : ℕ) := {i : Fin (g*q) // High q b i}
abbrev Slots (g q b : ℕ) := HighIx g q b → Fin (q+b+1)

lemma restricted {M : Type*} [AddCommMonoid M] (f : Fin (g*q) → M) :
    (∑ i : HighIx g q b, f i.val) = ∑ i : Fin (g*q), if High q b i then f i else 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (High q b)]
  have h : (∑ i : {i : Fin (g*q) // ¬High q b i}, if High q b i.val then f i.val else 0) = 0 :=
    sum_eq_zero fun i _ => if_neg i.property
  rw [h,add_zero]
  exact sum_congr rfl fun i _ => (if_pos i.property).symm

lemma cancel (hg : 0<g) (hq : 0<q) {ζ : ℂ} (hp : ζ^(g*q)=1) (hn : ζ^q ≠ 1)
    (f : ℕ → ℂ) :
    ∑ i : HighIx g q b, ζ^i.val.val * f (size q i.val) = 0 := by
  letI : NeZero (g*q) := ⟨(Nat.mul_pos hg hq).ne'⟩
  let F := fun i : Fin (g*q) => if High q b i then ζ^i.val * f (size q i) else 0
  have he (i : Fin (g*q)) : F (i+q) = F i * ζ^q := by
    have eq : (i+q : Fin (g*q)).val % q = i.val % q := by
      rw [Fin.val_add,Fin.val_natCast,Nat.mod_mod_of_dvd _ (dvd_mul_left q g),
        Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_mul_left q g),Nat.mod_self,add_zero,Nat.mod_mod]
    have ev : ζ^((i+q : Fin (g*q)).val) = ζ^i.val * ζ^q := by
      rw [Fin.val_add,Fin.val_natCast,← pow_eq_pow_mod _ hp,pow_add,← pow_eq_pow_mod q hp]
    simp only [F,High,rep_eq_centered,size,eq,ev]
    split_ifs <;> ring
  rw [restricted (fun i => ζ^i.val * f (size q i))]
  have e := Equiv.sum_comp (Equiv.addRight (q:Fin (g*q))) F
  change ∑ i : Fin (g*q), F (i+q) = ∑ i, F i at e
  simp_rw [he,← sum_mul] at e
  by_contra h
  exact hn ((mul_eq_left₀ h).mp e)

def benefit (g q b : ℕ) (r : ℝ) :=
  ∑ i : HighIx g q b, (1 - r^(size q i.val))*r^(size q i.val)/2

lemma high_product (hg : 0<g) (hq : 0<q) {ζ z : ℂ} (hp : ζ^(g*q)=1) (hn : ζ^q ≠ 1)
    (hζ : ‖ζ‖=1) {r : ℝ} (hr : 0<r) (hu : r<1) (hz : ‖z‖=r) :
    ‖∏ i : HighIx g q b, ∑ k : Fin (q+b+1), (ζ^i.val.val*z^(size q i.val))^k.val‖ ≤
      (∏ i : HighIx g q b, (1-r^(size q i.val))⁻¹) * exp (-benefit g q b r) := by
  let w (i : HighIx g q b) := ζ^i.val.val*z^(size q i.val)
  let a (i : HighIx g q b) := r^(size q i.val)
  have hw (i) : ‖w i‖=a i := by simp only [w,a,norm_mul,norm_pow,hζ,hz,one_pow,one_mul]
  have he : (∑ i : HighIx g q b, (1-a i)*(w i).re/2) = 0 := by
    have e := cancel (b:=b) hg hq hp hn (fun s => z^s*((1-r^s:ℝ):ℂ)/2)
    have eb := congrArg Complex.re e
    rw [Complex.re_sum,Complex.zero_re] at eb
    refine Eq.trans ?_ eb
    apply sum_congr rfl
    intro i _
    dsimp only [a,w]
    rw [← mul_div_assoc,← mul_assoc,Complex.div_ofNat_re,Complex.mul_re _ ((1-r^(size q i.val):ℝ):ℂ),
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [norm_prod]
  calc
    _ ≤ ∏ i : HighIx g q b, (1-a i)⁻¹ * exp (-((1-a i)*(a i-(w i).re)/2)) := by
      apply prod_le_prod (fun _ _ => norm_nonneg _)
      intro i _
      have hi : ‖w i‖ < 1 := by
        rw [hw]
        exact pow_lt_one₀ hr.le hu (size_bounds hq i.val).1.ne'
      have e := gain hi (show 0<q+b by omega)
      rw [hw] at e
      exact e
    _ = _ := by
      rw [prod_mul_distrib,← Real.exp_sum,Finset.sum_neg_distrib]
      simp_rw [mul_sub,sub_div,Finset.sum_sub_distrib,he,sub_zero]
      rfl

end
end A002956.ColorSieve
