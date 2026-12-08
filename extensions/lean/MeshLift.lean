import MeshTail
import A002956.PowerLift

namespace A002956.Power.Gevrey
open Finset Real Elementary
noncomputable section

private theorem mesh_x_order {g : ℕ} (hg : 0<g) (n : ℕ) :
    x n ^ (g-1) = 1 / (n:ℝ)^colorOrder g := by
  rw [x,div_pow,one_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg n),
    Nat.cast_sub hg,Nat.cast_one,colorOrder,show (1:ℝ)/4*(g-1)=((g:ℝ)-1)/4 by ring]

theorem mesh_row_eq (h : ℕ → ℕ) (L : ℕ) {g q : ℕ} (hg : 0<g) (hq : 0<q) :
    EvenStep.row h L (Deep.elementary L) g (g*q) / Leading.main (g*q) =
    factor g * w g (g*q) * x (g*q)^(g-1) * meshLocal g ((L-g)/2) (h g) q := by
  have hn := Nat.mul_pos hg hq
  have hp : (0:ℝ)<↑(g*q:ℕ) := by exact_mod_cast hn
  rw [Leading.ratio (EvenStep.row h L (Deep.elementary L) g),Leading.unitScale, EvenStep.row,Deep.weight,
    w_pos_arg g hn,if_pos (dvd_mul_right g q),if_pos (dvd_mul_right g q),
    Nat.mul_div_cancel_left _ hg,mesh_x_order hg,factor,meshLocal,prefactor,Deep.elementary]
  have hpow : (g:ℝ)^(colorOrder g+1) * (q:ℝ)^(colorOrder g+1) =
      (↑(g*q:ℕ):ℝ)^colorOrder g * ↑(g*q:ℕ) := by
    rw [←Real.mul_rpow (by positivity) (by positivity),← Nat.cast_mul,
        Real.rpow_add hp,Real.rpow_one]
  have hh := (Real.rpow_pos_of_pos hp (colorOrder g)).ne'
  rw [show ∀ u v z t r s e : ℝ, u / v * z * t * (r / s * e) =
    u * r * t * z * e / (v*s) from by intros; simp only [div_eq_mul_inv,mul_inv_rev]; ring,
    hpow]
  rw [mul_comm ((↑(g*q:ℕ):ℝ)^colorOrder g),mul_assoc _ _ (1 / _),
    mul_one_div, div_self hh]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem mesh_series_eq (h : ℕ → ℕ) (m : ℕ) {n : ℕ} (hn : 0<n) :
    EvenStep.series h m (Deep.elementary m) n / Leading.main n =
    ∑ g ∈ Icc 1 m, factor g * w g n * x n^(g-1) * meshLocal g ((m-g)/2) (h g) (n/g) := by
  rw [EvenStep.series,sum_div]
  refine sum_congr rfl fun g hg => ?_
  have gp := (mem_Icc.mp hg).1
  by_cases hd : g ∣ n
  · obtain ⟨q,rfl⟩ := hd
    have hq : 0 < q := Nat.pos_of_mul_pos_left hn
    rw [mesh_row_eq h m gp hq,Nat.mul_div_cancel_left _ gp]
  · simp [EvenStep.row,Deep.weight,w_pos_arg g hn,hd]

theorem band_tail {a : ℕ → ℕ → ℝ} (ha : Local a) {m g q h : ℕ}
    (hg : 0<g) (hm : g ≤ m) (hq : g ≤ q) (hl : m ≤ g*h) (hh : g*h ≤ 3*m)
    (hx : 2*(1/Real.sqrt q) ≤ radius g m) :
    |meshLocal g ((m-g)/2) h q -
      ∑ i ∈ range ((m-g)/2+1), a g i * (1/Real.sqrt q)^i| ≤
      2 * (|lead g| * (exp 13 * 18)^m) * ((1/Real.sqrt q) / radius g m)^((m-g)/2+1) := by
  rw [mul_pow,← exp_nat_mul,mul_comm (m:ℝ) 13,mul_left_comm _ (exp _)]
  exact adaptive_tail ha hg (by omega) hq hl hh hx

end
end A002956.Power.Gevrey
