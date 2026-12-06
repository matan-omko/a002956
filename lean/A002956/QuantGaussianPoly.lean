import A002956.QuantGaussianUpper

namespace A002956.CircleArc
open Real MeasureTheory Finset Watson
noncomputable section

/-- For the nine required rows the quotient by (1-u)^(d+1) has degree at
most ten. Writing it out permits a short bound on the whole interval. -/
def residue (g : ℕ) (u : ℝ) : ℝ :=
  match g with
  | 2 => 21*u^3/16 + 21*u^2/4 + 77*u/16 + 1
  | 4 => -32*u^3 - 453*u^2/8 - 207*u/8 - 1
  | 5 => -64*u^4 - 192*u^3 - 192*u^2 - 64*u
  | 6 => 128*u^6 + 256*u^5 + 128*u^4 + 32*u^2 + 65*u/2 + 1
  | 7 => 256*u^7 + 512*u^6 + 192*u^5 - 128*u^4 - 16*u^3 + 96*u^2 + 48*u
  | 8 => -512*u^9 - 512*u^8 + 768*u^7 + 768*u^6 - 352*u^5 - 352*u^4 + 48*u^3 + 48*u^2 - 2*u - 1
  | 9 => -1024*u^10 - 1024*u^9 + 1792*u^8 + 1792*u^7 - 1024*u^6 - 1024*u^5 +
      208*u^4 + 208*u^3 - 12*u^2 - 12*u
  | _ => 0

set_option maxHeartbeats 4000000 in
theorem residue_eq {g : ℕ} (hg : 1 ≤ g) (hG : g ≤ 9) (u : ℝ) :
    ch (g+2) u - u*poly g ((9-g)/2+1) (1-u^2) = (1-u)^((9-g)/2+1) * residue g u := by
  interval_cases g <;> norm_num [ch,poly,sum_range_succ,localCoeff_eq,coeff,residue] <;> ring

set_option maxHeartbeats 2000000 in
theorem residue_bound {g : ℕ} (hg : 1 ≤ g) (hG : g ≤ 9) {u : ℝ} (hu : 0≤u) (h1 : u≤1) :
    |residue g u| ≤ 10000 := by
  have a (k : ℕ) : 0 ≤ u^k := pow_nonneg hu k
  have b (k : ℕ) : u^k ≤ 1 := pow_le_one₀ hu h1
  interval_cases g <;> norm_num [residue, abs_le] <;>
    constructor <;> linarith only [hu,h1,a 2,b 2,a 3,b 3,a 4,b 4,a 5,b 5,a 6,b 6,a 7,b 7,
      a 8,b 8,a 9,b 9,a 10,b 10]

set_option maxHeartbeats 1200000 in
theorem coeff_bound {g : ℕ} (hg : 1 ≤ g) (hG : g ≤ 9) :
    (∑ h ∈ range ((9-g)/2+1), |localCoeff g h|) ≤ 10000 := by
  interval_cases g <;> norm_num [sum_range_succ,localCoeff_eq,coeff,abs_div]

end
end A002956.CircleArc
