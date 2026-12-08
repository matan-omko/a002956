import SignedPrincipal
import PrincipalDefs
import WindowStability
import Matched

/-! A single signed choice in a retained stencil. The shift may be
negative. Its true multiplicity and Bessel value share one Taylor jet. -/
namespace A002956.Correction
open Finset Real Shear Elementary
open scoped Classical
noncomputable section
variable {g m q d b : ℕ}

def rowError (g m q d : ℕ) :=
  |lead g| * 972^m * ((1/√(q:ℝ)) / Power.Gevrey.radius g m)^(d+1)

theorem error_pos (g m q d : ℕ) : 0 ≤ rowError g m q d := by
  unfold rowError Power.Gevrey.radius
  positivity

theorem band_room (hg : 0 < g) (hgm : g ≤ m) (hgq : g ≤ q)
    (hx : 2*(1/√(q:ℝ)) ≤ Power.Gevrey.radius g m) : 2*m^2 ≤ g*q := by
  have hq := hg.trans_le hgq
  have hm := hg.trans_le hgm
  have hr : 32*(m:ℝ) ≤ √(g:ℝ)*√(q:ℝ) := by
    rw [Power.Gevrey.radius] at hx
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)] at hx
    linarith
  have he := pow_le_pow_left₀ (by positivity) hr 2
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)] at he
  exact_mod_cast (show 2*(m:ℝ)^2 ≤ g*q by nlinarith)

theorem term_match (hg : 0 < g) (hd : g+2*d ≤ m) (hgq : g ≤ q)
    (hx : 2*(1/√(q:ℝ)) ≤ Power.Gevrey.radius g m)
    (s : ℤ) (hs : |(s:ℝ)| ≤ Power.Gevrey.window g m)
    (t : ℕ) (hgt : g ≤ t) (he : (t:ℝ) = q+(s:ℝ)) :
    Matched q d (fun k => Power.prefactor g k * partitionPart g ((k:ℤ)+s).toNat)
      (Power.prefactor g q * mainTerm g t) (rowError g m q d) := by
  obtain ⟨a,_,ha,hb⟩ := Power.Gevrey.signed_principal hg hd hs
  exact ⟨a,ha,(hb q t (hg.trans_le hgq) hgt he hx).2⟩

theorem choice_match (hg : 0 < g) (hd : g+2*d ≤ m) (hgq : g ≤ q)
    (hx : 2*(1/√(q:ℝ)) ≤ Power.Gevrey.radius g m)
    (hb : b ∈ defects m g) (w : Choice g b) :
    Matched q d (fun k => (sign w:ℝ) * (Power.prefactor g k *
      partitionPart g (k+b-Shear.mass w))) ((sign w:ℝ) *
      (Power.prefactor g q * mainTerm g (q+b-Shear.mass w))) (rowError g m q d) := by
  by_cases hw : sign w = 0
  · simp only [hw,Int.cast_zero,zero_mul]
    exact Matched.exact_zero (error_pos _ _ _ _)
  have hgm : g ≤ m := by omega
  have hl : g*Shear.mass w ≤ m^2 := by
    apply (Nat.mul_le_mul_left _ ((mass_le_removed w hw).trans (removed_le w.1.1))).trans
    rw [← mul_assoc,←sq,←mul_pow]
    exact Nat.pow_le_pow_left (defect_le hb) 2
  have hu := band_room hg hgm hgq hx
  have hs : |((Shear.shift w):ℝ)| ≤ Power.Gevrey.window g m := by
    have h1 : (g:ℝ)*Shear.mass w ≤ (m:ℝ)^2 := by exact_mod_cast hl
    have h2 : (g:ℝ)*b ≤ (m:ℝ)^2 := by
      exact_mod_cast (defect_le hb).trans (show m ≤ m^2 by nlinarith)
    unfold Power.Gevrey.window Shear.shift
    push_cast
    rw [le_div_iff₀ (by positivity),← abs_of_nonneg (show 0≤(g:ℝ) by positivity)]
    rw [← abs_mul,abs_le]
    constructor <;> nlinarith [show 0 ≤ (g:ℝ)*b by positivity,
      show 0 ≤ (g:ℝ)*Shear.mass w by positivity]
  have h3 : g + Shear.mass w ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hg
    rw [mul_add]
    nlinarith [Nat.pow_le_pow_left hgm 2]
  have he : ((q+b-Shear.mass w:ℕ):ℝ)=q+((Shear.shift w):ℝ) := by
    unfold Shear.shift
    rw [Nat.cast_sub (by omega : Shear.mass w ≤ q+b)]
    push_cast; ring
  have h := ((term_match hg hd hgq hx _ hs (q+b-Shear.mass w) (by omega) he).mul
    (sign w:ℝ)).mono (mul_le_of_le_one_left (error_pos _ _ _ _) (sign_bound w))
  have hshift (k : ℕ) : ((k:ℤ)+Shear.shift w).toNat = k+b-Shear.mass w := by
    unfold Shear.shift; omega
  simp_rw [hshift] at h
  exact h
end
end A002956.Correction
