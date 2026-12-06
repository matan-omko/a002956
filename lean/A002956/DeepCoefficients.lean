import A002956.DeepUnique
import A002956.DeepNewton
import A002956.DeepProfileOrder
import A002956.DeepCount

namespace A002956.Deep
open Filter Asymptotics Finset LiftedParts DeepProfile
noncomputable section

/-- At order j use the first cutoff at which this difference occurs. -/
def coeff (g j : ℕ) : ℚ :=
  (∑ b ∈ kept (g+2*j) g, DeepNewton.coeff (stencil g b) j) / (g:ℚ)

theorem newton_rate {g : ℕ} (hg : 0<g) (b d : ℕ) :
    (fun q => DeepNewton.apply (stencil g b) (partitionPart g) q -
      ∑ i ∈ range (d+1), (DeepNewton.coeff (stencil g b) i:ℝ)*delta (partitionPart g) i q)
      =O[atTop] unitRate g (d+1) := by
  apply (stencil_rate hg (d+1) (DeepNewton.tail (stencil g b) (d+1))).congr' _
    Filter.EventuallyEq.rfl
  filter_upwards [DeepNewton.exact_stencil (stencil g b) d] with q h
  rw [h,add_sub_cancel_left]

/-- One power of obstruction eliminates one Newton coefficient. -/
theorem vanish {g b j : ℕ} (hg : 0<g) (hj : j < depth b) :
    DeepNewton.coeff (stencil g b) j = 0 := by
  have h := ((DeepProfile.order hg b).trans (unit_mono g hj)).sub (newton_rate hg b j)
  apply unique hg (DeepNewton.coeff (stencil g b)) _ (le_refl j)
  simpa only [sub_sub_cancel] using h

theorem stable {g L j : ℕ} (hg : 0<g) (hj : g+2*j ≤ L) :
    coeff g j = (∑ b ∈ kept L g, DeepNewton.coeff (stencil g b) j) / (g:ℚ) := by
  unfold coeff
  congr 1
  apply sum_subset
  · intro b hb
    exact mem_kept.mpr (lt_of_lt_of_le (mem_kept.mp hb) hj)
  intro b _ hb
  rw [mem_kept] at hb
  apply vanish hg
  unfold quarterCost at hb
  unfold depth
  split_ifs at * <;> omega

end
end A002956.Deep
