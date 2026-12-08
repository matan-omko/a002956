import PrincipalDefs
import WindowPolar

namespace A002956.Correction
noncomputable section
open Finset Real Power
open scoped Classical
variable {m n g : ℕ}

theorem empty_partition (g : ℕ) : partitions g 0 = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  exact ⟨inferInstance,⟨⟨0,by simp [partWeight]⟩⟩⟩

theorem principal_window (hn : m^2 ≤ n) : principal m n = window mainTerm m n := by
  rw [principal,window]
  apply sum_congr rfl
  intro g hg
  have hp := (row_mem hg).1
  have hs (b : ℕ) (hb : b ∈ defects m g) :
      signedDefect mainTerm n g b = defectTerm n g b 0 := by
    simpa only [empty_partition,mainTerm] using signed_bessel hn hg hb 0
  rw [saddle,if_pos (show 24*0<g by omega),sum_congr rfl hs]
  simp [zeroTerm,empty_partition,mainTerm,center]

theorem row_scale (hn : 0 < n) (hg : 0 < g) (hd : g ∣ n) :
    rowWeight n g = factor g * w g n * x n^(g-1) * prefactor g (n/g) / g := by
  have hp : 0 < (n:ℝ) := by positivity
  have hx : x n^(g-1) = 1/(n:ℝ)^colorOrder g := by
    rw [x_pow,Nat.cast_sub hg,Nat.cast_one,colorOrder]
  have hpow : (g:ℝ)^(colorOrder g+1) * ((n/g:ℕ):ℝ)^(colorOrder g+1) =
      (n:ℝ)^colorOrder g * n := by
    rw [←Real.mul_rpow (by positivity) (by positivity),←Nat.cast_mul,Nat.mul_div_cancel' hd,
      Real.rpow_add hp,Real.rpow_one]
  have hdiv : (1:ℝ) / Leading.main n = Leading.unitScale n / Leading.K := by
    simpa using Leading.ratio (fun _ => 1) n
  have hh := (Real.rpow_pos_of_pos hp (colorOrder g)).ne'
  rw [rowWeight,factor,w_pos_arg _ hn,if_pos hd,hx,prefactor,Nat.mul_div_cancel' hd]
  rw [show ∀ u v z t r s e : ℝ, u / v * z * t * (r / s) / e =
    u * r * t * z / (v*s*e) from by intros; simp only [div_eq_mul_inv,mul_inv_rev]; ring,
    hpow,mul_comm ((n:ℝ)^colorOrder g),mul_assoc _ _ (1 / _),mul_one_div,div_self hh]
  calc
    _ = ((n/g).totient:ℝ) / g * (1 / Leading.main n) := by ring
    _ = _ := by rw [hdiv,Leading.unitScale]; simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem window_frozen (P : ℕ → ℕ → ℝ) (m : ℕ) (hn : 0 < n) :
    window P m n = ∑ g ∈ Icc 1 m,
      factor g * w g n * x n^(g-1) * frozenRow P m g (n/g) := by
  rw [window]
  apply Eq.trans (b:=∑ g ∈ rows m n, factor g * w g n * x n^(g-1) * frozenRow P m g (n/g))
  · apply sum_congr rfl
    intro g hg
    obtain ⟨hp,hd,_⟩ := row_mem hg
    rw [row_scale hn hp hd,frozenRow,Nat.mul_div_cancel' hd]
    ring
  · apply sum_subset
    · exact fun g hg => mem_Icc.mpr ⟨(row_mem hg).1,(row_mem hg).2.2⟩
    intro g hg h
    have hd : ¬g∣n := fun hd =>
      h (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩,(mem_Icc.mp hg).2⟩)
    simp [w_of_not_dvd hd]

theorem principal_frozen (hm : 0 < m) (hn : 32*(m:ℝ) ≤ √(n:ℝ)) :
    principal m n = ∑ g ∈ Icc 1 m,
      factor g * w g n * x n^(g-1) * frozenRow mainTerm m g (n/g) := by
  have hs : m^2 ≤ n := by
    have hh : (m:ℝ) ≤ √(n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) m]
    exact_mod_cast (Real.le_sqrt (by positivity : 0 ≤ (m:ℝ)) (by positivity)).mp hh
  exact (principal_window hs).trans (window_frozen _ _ (lt_of_lt_of_le (by positivity) hs))

end
end A002956.Correction
