import A002956.DeepScale
import A002956.DeepNewton
import A002956.Tail

namespace A002956.Deep
open Filter Asymptotics LiftedParts Differences
noncomputable section

def unitRate (g j q : ℕ) := partitionPart 1 (g*q) / (q:ℝ)^(colorOrder g+(j:ℝ)/2)

def weight (g : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if g∣n then ((n/g).totient:ℝ)*f (n/g) else 0

theorem local_diff {g : ℕ} (hg : 0<g) (k : ℕ) (s : ℤ) :
    (fun q : ℕ => delta (partitionPart g) k ((q:ℤ)+s).toNat) =O[atTop] unitRate g k := by
  apply isBigO_iff.mpr
  let t := s.toNat
  obtain ⟨D,hD,hb⟩ := window hg (top k t) _ (by positivity) (top_window k t)
  refine ⟨2^k*D,?_⟩
  filter_upwards [hb,eventually_ge_atTop (2*k+1+(-s).toNat)] with q h hq
  have h0 : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hf := finite_bound (k:=k) (s:=((q:ℤ)+s).toNat) (M:=Nat.sqrt q) (N:=top k t q)
    hg (by omega) (by unfold top t; omega)
  have hs := (mul_le_mul_of_nonneg_left (sqrt_factor q k)
    (abs_nonneg (delta (partitionPart g) k (((q:ℤ)+s).toNat)))).trans hf
  rw [unitRate,Real.norm_eq_abs,Real.norm_of_nonneg (by unfold partitionPart; positivity),← mul_div_assoc, le_div_iff₀ (by positivity)]
  rw [Real.rpow_add h0,mul_comm ((q:ℝ)^colorOrder g),← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (q:ℝ)^colorOrder g)).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)


theorem stencil_rate {g : ℕ} (hg : 0<g) (k : ℕ) (t : List (ℤ × ℤ)) :
    DeepNewton.apply t (delta (partitionPart g) k) =O[atTop] unitRate g k := by
  induction t with
  | nil => exact isBigO_zero _ _
  | cons a t ih =>
    simpa [DeepNewton.apply] using ((local_diff hg k a.1).const_mul_left (a.2:ℝ)).add ih

theorem weight_rate {g L k : ℕ} {f : ℕ → ℝ} (gp : 0<g) (hk : L ≤ g-1+2*k)
    (hf : f =O[atTop] unitRate g k) : weight g f =O[atTop] err L := by
  have rg : (0:ℝ)<g := by exact_mod_cast gp
  obtain ⟨C,hC,hb⟩ := isBigO_iff'.mp hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  apply isBigO_iff.mpr
  refine ⟨(g:ℝ)^((L:ℝ)/4)*C, eventually_atTop.mpr ⟨g*(N+1),?_⟩⟩
  intro n hn
  by_cases hd : g∣n
  · obtain ⟨q,rfl⟩ := hd
    have hh := Nat.le_of_mul_le_mul_left hn gp
    have hq : 0<q := by omega
    have rq : (1:ℝ)≤q := by exact_mod_cast hq
    have qp : (0:ℝ)<q := by exact_mod_cast hq
    have hc : ((L:ℝ)/4) ≤ colorOrder g + ((k:ℕ):ℝ)/2 := by
      unfold colorOrder
      have h : (L:ℝ) + 1 ≤ (g:ℝ) + 2*k := by exact_mod_cast (show L+1 ≤ g+2*k by omega)
      linarith
    have h := hN q (by omega)
    rw [Real.norm_eq_abs,unitRate,Real.norm_of_nonneg (by unfold partitionPart; positivity),← mul_div_assoc, le_div_iff₀ (by positivity)] at h
    have hp := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le rq hc)
      (abs_nonneg _)).trans h
    have tg : (q.totient:ℝ) ≤ (g*q).totient := by
      exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos gp hq))
        (Nat.totient_dvd_of_dvd (dvd_mul_left q g))
    have hpos : 0 ≤ err L (g*q) := by unfold err scale; positivity
    have hpos' : 0 ≤ partitionPart 1 (g*q) := by unfold partitionPart; positivity
    have compare := mul_le_mul tg hp (by positivity) (by positivity)
    simp only [weight,if_pos (dvd_mul_right g q),Nat.mul_div_cancel_left _ gp,
      Real.norm_eq_abs,abs_of_nonneg hpos,abs_mul,abs_of_nonneg
      (by positivity : (0:ℝ)≤(q.totient:ℝ))]
    unfold err scale
    rw [← mul_div_assoc,mul_one,← mul_div_assoc,le_div_iff₀ (by positivity)]
    rw [Nat.cast_mul,Real.mul_rpow rg.le qp.le]
    unfold partitionPart at compare
    convert mul_le_mul_of_nonneg_left compare (by positivity : (0:ℝ) ≤ (g:ℝ)^((L:ℝ)/4)) using 1 <;> ring
  · simp only [weight,if_neg hd,norm_zero]
    positivity


end
end A002956.Deep
