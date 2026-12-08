import GammaTaylor
import GammaTransfer

/-! A simultaneous bound in the order, argument and truncation depth. -/
open Real Finset
noncomputable section
namespace A002956.PositiveStencil

theorem normalizedI_expansion {ν d x z : ℝ} {L : ℕ}
    (hv : 1/2 ≤ ν) (hd : 0 ≤ d) (hx : 0 ≤ x) (hz : 0 < z) (hze : z^2=4*d*x) (hL : 0 < L) :
    |normalizedI ν d x z - ∑ k ∈ range L, binCoeff (ν-1/2) k *
        (Gamma (ν+1/2+k)/Gamma (ν+1/2)) / (2*z)^k| ≤
      (1+exp (ν-1/2+L)) * (Gamma (ν+1/2+L)/Gamma (ν+1/2)) / z^L :=
  normalizedI_expansion_of_taylor hv hd hx hz hze fun _ hy =>
    gamma_taylor (sub_nonneg.mpr hv) hy hL

end A002956.PositiveStencil
