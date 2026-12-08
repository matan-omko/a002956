import Band
import SharpElementary
import Assemble
import A002956.PowerLift

namespace A002956.Power.Gevrey
open Real Elementary Finset
noncomputable section

private theorem size_factor {g m : ℕ} (hg : 0 < g) (hu : g ≤ m) :
    |factor g| * |lead g| ≤ 24 * (m:ℝ)^2 * (√m)^(g-1) := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have h : (g:ℝ) ≤ m := by exact_mod_cast hu
  have he : (g:ℝ)^((g:ℝ)/2) = (√g)^g := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  rw [prefactor hg,he]
  calc
    _ ≤ 24 * (√m)^g * (m:ℝ) := by gcongr
    _ = 24 * (√m * (m:ℝ)) * (√m)^(g-1) := by
      rw [show (√m)^g = (√m)^(g-1)*√m by rw [←pow_succ,Nat.sub_add_cancel hg]]
      ring
    _ ≤ _ := by
      rw [sq (m:ℝ)]
      gcongr
      exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩

private theorem ratio {g q m : ℕ} (hg : 0 < g) (hm : 0 < m) :
    (1/Real.sqrt q) / radius g m = 16 * (√m * x (g*q))^2 := by
  rw [x_mul hg, radius, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

private theorem scale_error {g m q d : ℕ} (hg : 0 < g) (hu : g ≤ m) (hd : d = (m-g)/2)
    (hs : √m * x (g*q) ≤ 1) {U E : ℝ} (hU : 0 ≤ U)
    (he : |E| ≤ 2 * (|lead g| * U^m) * ((1/Real.sqrt q) / radius g m)^(d+1)) :
    |factor g * w g (g*q) * x (g*q)^(g-1) * E| ≤
      48 * (m:ℝ)^2 * 16^m * U^m * (√m * x (g*q))^m := by
  have hx : 0 ≤ x (g*q) := by unfold x; positivity
  have hm : 0 < m := by omega
  rw [ratio hg hm] at he
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hx]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg _) (w_le g (g*q))) (pow_nonneg hx _)) he
      (abs_nonneg _) (by positivity)).trans
  rw [mul_pow (16:ℝ),←pow_mul]
  let y := √m * x (g*q)
  have hy : 0 ≤ y := by unfold y; positivity
  calc
    _ = (|factor g| * |lead g|) * (2 * x (g*q)^(g-1) * 16^(d+1) * U^m * y^(2*(d+1))) := by
      unfold y
      ring
    _ ≤ (24 * (m:ℝ)^2 * (√m)^(g-1)) * (2 * x (g*q)^(g-1) * 16^(d+1) * U^m * y^(2*(d+1))) :=
      mul_le_mul_of_nonneg_right (size_factor hg hu) (by positivity)
    _ = 48 * (m:ℝ)^2 * 16^(d+1) * U^m * y^(g-1+2*(d+1)) := by
      rw [pow_add y,show y^(g-1) = (√m)^(g-1) * x (g*q)^(g-1) by unfold y; rw [mul_pow]]
      ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) (show d+1 ≤ m by omega)) (by positivity))
          (by positivity)) (pow_le_pow_of_le_one hy hs (show m ≤ g-1+2*(d+1) by omega))
            (by positivity) (by positivity)

private theorem absorb {m : ℕ} (hm : 0 < m) {U y : ℝ} (hU : 0 ≤ U) (hy : 0 ≤ y) :
    m * (48 * (m:ℝ)^2 * 16^m * U^m * y^m) ≤ (6144 * U * y)^m := by
  have hl : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le
  have hr : (48:ℝ) ≤ 48^m := le_self_pow₀ (by norm_num) (by omega)
  calc
    _ ≤ 2^m * (48^m * ((2:ℝ)^m)^2 * 16^m * U^m * y^m) := by gcongr
    _ = _ := by
      rw [pow_right_comm (2:ℝ), show (6144:ℝ) = 2*(48*2^2*16) by norm_num]
      simp only [mul_pow,mul_assoc]

/-- Uniform aggregation for the original and adaptive elementary rows. -/
theorem aggregate {a : ℕ → ℕ → ℝ} {m n : ℕ} (hm : 0 < m) (hn : 32 * (m:ℝ) ≤ Real.sqrt n)
    {U : ℝ} (hu : 0 ≤ U) {P : ℕ → ℕ → ℝ}
    (ht : ∀ g q : ℕ, 0 < g → g ≤ m → g ≤ q → 2*(1/Real.sqrt q) ≤ radius g m →
      |P g q - ∑ i ∈ range ((m-g)/2+1), a g i * (1/Real.sqrt q)^i| ≤
      2 * (|lead g| * U^m) * ((1/Real.sqrt q) / radius g m)^((m-g)/2+1)) :
    |(∑ g ∈ Icc 1 m, factor g * w g n * x n^(g-1) * P g (n/g)) - trunc (C a) (m-1) n| ≤
      (6144 * U * (Real.sqrt m * x n))^m := by
  have hy : 0 ≤ √m * x n := by unfold x; positivity
  rw [reindex,Nat.sub_add_cancel hm,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _g ∈ Icc 1 m, 48 * (m:ℝ)^2 * 16^m * U^m * (√m * x n)^m)
  · apply sum_le_sum
    intro g h
    obtain ⟨hg,hu'⟩ := mem_Icc.mp h
    by_cases hgn : g ∣ n
    · obtain ⟨q,rfl⟩ := hgn
      obtain ⟨hq,hx,hs⟩ := band hg hu' hn
      rw [piece_eq a _ hg, Nat.sub_add_cancel hm,Nat.mul_div_cancel_left _ hg,←mul_sub]
      exact scale_error hg hu' rfl hs hu (ht g q hg hu' hq hx)
    · simp only [piece,w_of_not_dvd hgn,mul_zero,zero_mul,sum_const_zero,sub_zero,abs_zero]
      positivity
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  exact absorb hm hu hy

/-- Uniform Taylor error for the actual elementary sum with unit spacing.
Both terms are normalized by the leading scale. -/
theorem elementary_aggregate {a : ℕ → ℕ → ℝ} (ha : Local a)
    {m n : ℕ} (hm : 0 < m) (hn : 32 * (m:ℝ) ≤ Real.sqrt n) :
    |Deep.series m (Deep.elementary m) n / Leading.main n - trunc (C a) (m-1) n| ≤
      (6144 * 72000 * (Real.sqrt m * x n))^m := by
  have eq : Deep.series m (Deep.elementary m) n / Leading.main n =
      ∑ g ∈ Icc 1 m, factor g * w g n * x n^(g-1) * frozen (Deep.elementary m) m g (n/g) := by
    rw [Deep.series,sum_div]
    apply sum_congr rfl
    intro g h
    obtain ⟨hg,hu⟩ := mem_Icc.mp h
    by_cases hgn : g ∣ n
    · obtain ⟨q,rfl⟩ := hgn
      obtain ⟨hq,_,_⟩ := band hg hu hn
      rw [row_eq _ _ hg (show 0 < q by omega), Nat.mul_div_cancel_left _ hg]
    · simp only [Deep.row,Deep.weight,if_neg hgn,zero_div,w_of_not_dvd hgn,mul_zero,zero_mul]
  rw [eq]
  exact aggregate hm hn (by norm_num : (0:ℝ) ≤ 72000) (P:=frozen (Deep.elementary m) m)
    (fun _ _ hg hu hq hx => elementary_tail ha hg hu hq hx)

end
end A002956.Power.Gevrey
