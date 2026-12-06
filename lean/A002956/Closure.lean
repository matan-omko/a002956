import A002956.Absorb

namespace A002956.Descent
open Filter Asymptotics Elementary Near
noncomputable section

def rounds (n : ℕ) := Nat.log 2 n+1

theorem rounds_ok (n : ℕ) : n<2^rounds n :=
  Nat.lt_pow_of_log_lt (by decide : 1<2) (Nat.lt_succ_self _)

theorem rounds_le {n : ℕ} (hn : 2≤n) :
    (rounds n:ℝ) ≤ (2/Real.log 2)*Real.log n := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hl : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hpow : (2:ℝ)^Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n≠0)
  have hh := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hh
  rw [rounds,Nat.cast_add,Nat.cast_one,div_mul_eq_mul_div,le_div_iff₀ h2]
  linarith

theorem parameters {β : ℝ} (hb : 0≤β) (ht : β<1/2) :
    ∀ᶠ n : ℕ in atTop, 0<Sparse.cutoff β n ∧ Budget n (cost (Sparse.cutoff β n) (rounds n)) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  let L := 2/Real.log 2
  let C := 16*L^3
  have lp : 0<L := by unfold L; positivity
  have cp : 0<C := by unfold C; positivity
  have cc := c_pos
  have sm := (isLittleO_log_rpow_rpow_atTop 4 (sub_pos.mpr ht)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [sm.bound (show 0<c/4/C by positivity),eventually_ge_atTop (2:ℕ)] with n hs hn
  have n1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have np : (0:ℝ)<n := by linarith
  have mp : 1 ≤ Sparse.cutoff β n :=
    (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow n1 hb)
  have ml : (Sparse.cutoff β n:ℝ) ≤ (n:ℝ)^β := Nat.floor_le (by positivity)
  have dp : 1 ≤ rounds n := Nat.succ_pos _
  have dl : (rounds n:ℝ) ≤ L*Real.log n := rounds_le hn
  have lg := Real.log_nonneg n1
  change ‖Real.log n ^ (4:ℝ)‖ ≤ c/4/C * ‖(n:ℝ)^(1/2-β)‖ at hs
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity),show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hs
  have h1 : (1:ℝ) ≤ (rounds n:ℝ)^3*(Sparse.cutoff β n:ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pow_pos dp) mp
  have hcoeff : (cost (Sparse.cutoff β n) (rounds n):ℝ)+4 ≤
      16*(rounds n:ℝ)^3*(Sparse.cutoff β n:ℝ) := by
    unfold cost
    push_cast
    linarith
  refine ⟨mp,?_⟩
  unfold Budget
  calc
    _ ≤ (16*(L*Real.log n)^3*(n:ℝ)^β)*Real.log n := by
      apply mul_le_mul_of_nonneg_right _ lg
      apply hcoeff.trans
      gcongr
    _ = C*(n:ℝ)^β*(Real.log n)^4 := by unfold C; ring
    _ ≤ C*(n:ℝ)^β*(c/4/C*(n:ℝ)^(1/2-β)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      rw [show C*(n:ℝ)^β*(c/4/C*(n:ℝ)^(1/2-β)) =
        C*(c/4/C)*((n:ℝ)^β*(n:ℝ)^(1/2-β)) by ring,
        ← Real.rpow_add np,add_sub_cancel,← Real.sqrt_eq_rpow]
      field_simp
      ring

/-- The recurrence has been eliminated. The right side contains only one
family of arbitrary atoms, all with a large quotient and no positive
subpartition after S exceptional labels are allowed. -/
theorem localization (tr : Truncation) {β : ℝ} (hb : 0≤β) (ht : β<1/2)
    {k S : ℕ → ℕ} {H : ℕ → ℕ → ℕ} {x : ℕ → ℕ → ℝ} {M : ℕ → ℕ → ℕ → ℕ}
    (ok : ∀ᶠ n in atTop, Majorant.Admissible n (k n) (K (H n)) (x n))
    (bound : (fun n => baseBound n (k n) (S n) (Sparse.cutoff β n) (rounds n)
      (H n) (M n) (x n)) =O[atTop] remainderScale) :
    (fun n => actual n-total localRow n) =O[atTop] remainderScale := by
  have hp := parameters hb ht
  apply absorb tr bound (e:=fun n => cost (Sparse.cutoff β n) (rounds n)) (hp.mono fun _ h => h.2)
  filter_upwards [ok,hp,eventually_ge_atTop (2:ℕ)] with n hn h hn2
  exact recursive_bound hn2 h.1 (rounds_ok n) hn

theorem targets (tr : Truncation) {β : ℝ} (hb : 0≤β) (ht : β<1/2)
    {k S : ℕ → ℕ} {H : ℕ → ℕ → ℕ} {x : ℕ → ℕ → ℝ} {M : ℕ → ℕ → ℕ → ℕ}
    (ok : ∀ᶠ n in atTop, Majorant.Admissible n (k n) (K (H n)) (x n))
    (bound : (fun n => baseBound n (k n) (S n) (Sparse.cutoff β n) (rounds n)
      (H n) (M n) (x n)) =O[atTop] remainderScale)
    (raw : ∀ g ∈ rows, (fun n => localRow g n - rawRow g n) =O[atTop] remainderScale) :
    Target E ∧ Target F :=
  Elementary.targets tr (localization tr hb ht ok bound) raw

end
end A002956.Descent
