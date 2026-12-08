import A002956.DeepRecovery
import A002956.CoeffNext
import A002956.DeepTen

namespace A002956.Deep
open Filter Asymptotics Finset DeepProfile LiftedParts
noncomputable section

/-- Recentre the verified Laurent rows at the unshifted integer. -/
def verifiedStencil (g : ℕ) :=
  (shiftNumerators g).map fun (s,c) => (((44+s).toNat:ℤ)-44,c)

private theorem tab_rate {g : ℕ} (hg : g ∈ rows) (d : ℕ) :
    (fun q => (∑ b ∈ range (maxDefect g+1), (ProfileRow.count g b q:ℝ)) -
      ∑ j ∈ range (d+1), (DeepNewton.coeff (verifiedStencil g) j:ℝ) * delta (partitionPart g) j q)
       =O[atTop] unitRate g (d+1) := by
  have gp : 0<g := (mem_Icc.mp hg).1
  have h : ∀ᶠ q : ℕ in atTop, ∑ b ∈ range (maxDefect g+1), (ProfileRow.count g b q:ℝ) =
      Newton.applyShifts (shiftNumerators g) (partitionPart g) (q-44) := verified_rows g hg
  apply (stencil_rate gp (d+1) (DeepNewton.tail (verifiedStencil g) (d+1))).congr' _
    Filter.EventuallyEq.rfl
  filter_upwards [h,eventually_ge_atTop (44:ℕ),DeepNewton.exact_stencil (verifiedStencil g) d] with q he hq hs
  have hr : DeepNewton.apply (verifiedStencil g) (partitionPart g) q =
      Newton.applyShifts (shiftNumerators g) (partitionPart g) (q-44) := by
    simp only [DeepNewton.apply,verifiedStencil,List.map_map,Newton.applyShifts,Function.comp_def]
    congr 1
    apply List.map_congr_left
    rintro ⟨s,c⟩ _
    dsimp only
    rw [show ((q:ℤ)+(((44+s).toNat:ℤ)-44)).toNat = q-44+(44+s).toNat by omega]
  rw [he,←hr,hs,add_sub_cancel_left]

/-- A verified Laurent row supplies every Newton moment of its finite
defect sum, including orders above the original table cutoff. -/
theorem verified_moment {g : ℕ} (hg : g∈rows) (d : ℕ) :
    (∑ b ∈ range (maxDefect g+1), DeepNewton.coeff (stencil g b) d) =
      DeepNewton.coeff (verifiedStencil g) d := by
  have gp : 0<g := (mem_Icc.mp hg).1
  let gap := fun j => (∑ b ∈ range (maxDefect g+1), DeepNewton.coeff (stencil g b) j) -
    DeepNewton.coeff (verifiedStencil g) j
  have hr : (fun q => ∑ j ∈ range (d+1), (gap j:ℝ)*delta (partitionPart g) j q)
      =O[atTop] unitRate g (d+1) := by
    have h := (tab_rate hg d).sub (IsBigO.sum (s:=range (maxDefect g+1))
      (fun b _ => newton_rate gp b d))
    apply h.congr' _ Filter.EventuallyEq.rfl
    filter_upwards [eventually_all_finset (range (maxDefect g+1)) |>.mpr
      (fun b _ => DeepProfile.eventually_stencil gp b)] with q hq
    rw [sum_sub_distrib,sum_congr rfl hq,sub_sub_sub_cancel_left,sum_comm,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    dsimp only [gap]
    rw [Rat.cast_sub,Rat.cast_sum,sub_mul,sum_mul]
  exact sub_eq_zero.mp (unique gp gap hr (le_refl d))

/-- The colour-dependent cutoff lets a verified row yield further moments
even beyond the nominal truncation order of the original table. -/
theorem recover_more {g d : ℕ} (hg : g∈rows) (hd : 0<d)
    (hc : 2*(d-1)/g+2 ≤ maxDefect g+1) :
    coeff g d = DeepNewton.coeff (verifiedStencil g) d / (g:ℚ) := by
  have gp : 0<g := (mem_Icc.mp hg).1
  have hh := verified_moment hg d
  rw [coeff_short gp hd,←hh]
  congr 1
  apply sum_subset (range_mono hc)
  intro b _ hb
  rw [mem_range] at hb
  have hu : 2*(d-1) < (b-1)*g := (Nat.div_lt_iff_lt_mul gp).mp (by omega)
  rw [mul_comm (b-1)] at hu
  apply colour_vanish gp (show 0<b by by_contra! hz; simp [show b=0 by omega] at hu)
  unfold colourDepth
  omega

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem sharp_coeff_2 : coeff 2 4 = 55 := by
  rw [recover_more (g:=2) (d:=4) (by decide) (by decide) (by decide)]
  decide +kernel

theorem sharp_coeff_4 : coeff 4 3 = 3 := by
  rw [recover_more (g:=4) (d:=3) (by decide) (by decide) (by decide)]
  decide +kernel

theorem sharp_coeff_6 : coeff 6 2 = 5 := by
  rw [recover_more (g:=6) (d:=2) (by decide) (by decide) (by decide)]
  decide +kernel

theorem sharp_coeff_8 : coeff 8 1 = 1 := linear_coeff (by decide)
theorem sharp_coeff_10 : coeff 10 0 = 217/5 := tenth_coeff

end
end A002956.Deep
