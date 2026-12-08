import A002956.FixedDefects

open Filter Asymptotics
namespace A002956.LiftedParts
noncomputable section

/-- Two unshifted growth inequalities at a common exponential rate.
The lower estimate is needed only for ordinary partitions. -/
structure Growth (c : ℝ) : Prop where
  nonneg : 0≤c
  lower : ∃ L : ℝ, 0≤L ∧ ∀ᶠ m : ℕ in atTop,
    Real.exp (c*Real.sqrt m) ≤ L*(m:ℝ)*partitionPart 1 m
  upper : ∀ g : ℕ, 0<g → ∃ U : ℝ, 0≤U ∧ ∀ᶠ m : ℕ in atTop,
    partitionPart g m * (m:ℝ)^colorOrder g * m ≤ U*Real.exp (c*Real.sqrt ((g:ℝ)*m))

def WindowGrowth (g : ℕ) := ∀ (f : ℕ → ℕ) (A : ℝ), 0≤A →
    (∀ q : ℕ, 1≤q → q≤f q ∧ (f q:ℝ) ≤ q+A*Real.sqrt q) →
    ∃ D : ℝ, 0≤D ∧ ∀ᶠ q : ℕ in atTop,
      partitionPart g (f q) * (q:ℝ)^colorOrder g ≤ D * partitionPart 1 (g*q)

theorem window_of_bounds {c : ℝ} (hc : 0≤c) {g : ℕ} (hg : 0<g)
    (lo : ∃ L : ℝ, 0≤L ∧ ∀ᶠ m : ℕ in atTop,
      Real.exp (c*Real.sqrt m) ≤ L*(m:ℝ)*partitionPart 1 m)
    (up : ∃ U : ℝ, 0≤U ∧ ∀ᶠ m : ℕ in atTop,
      partitionPart g m * (m:ℝ)^colorOrder g * m ≤ U*Real.exp (c*Real.sqrt ((g:ℝ)*m))) :
    WindowGrowth g := by
  intro f A ha bounds
  obtain ⟨L,hL,lower⟩ := lo
  obtain ⟨U,hU,upper⟩ := up
  obtain ⟨N,hN⟩ := eventually_atTop.mp lower
  obtain ⟨M,hM⟩ := eventually_atTop.mp upper
  let E := Real.exp (c*Real.sqrt g*A)
  refine ⟨U*E*L*g,by dsimp [E]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N+M+1)] with q hq
  obtain ⟨hlo,hhi⟩ := bounds q (by omega)
  have pos : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hq1 : 0≤(q:ℝ) := pos.le
  have hf : (q:ℝ)≤f q := by exact_mod_cast hlo
  have hroot : Real.sqrt (f q) ≤ Real.sqrt q+A := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt hq1,mul_nonneg ha (Real.sqrt_nonneg (q:ℝ))]
  have hexp : Real.exp (c*Real.sqrt ((g:ℝ)*(f q:ℝ))) ≤ E*Real.exp (c*Real.sqrt (g*q:ℕ)) := by
    dsimp only [E]
    rw [← Real.exp_add,Real.exp_le_exp,Nat.cast_mul,Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hroot (show 0≤c*Real.sqrt g by positivity)]
  have co : 0≤colorOrder g := by
    have hr : (1:ℝ)≤g := by exact_mod_cast hg
    unfold colorOrder
    linarith
  have hp : 0≤partitionPart g (f q) := by unfold partitionPart; positivity
  have he : 0≤E := (Real.exp_pos _).le
  have hn : N ≤ g*q := (show N≤q by omega).trans (Nat.le_mul_of_pos_left _ hg)
  apply le_of_mul_le_mul_right _ pos
  calc
    _ ≤ partitionPart g (f q) * (f q:ℝ)^colorOrder g * f q :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq1 hf co) hp)
          hf hq1 (by positivity)
    _ ≤ U*Real.exp (c*Real.sqrt ((g:ℝ)*(f q:ℝ))) := hM _ (by omega)
    _ ≤ U*(E*(L*((g*q:ℕ):ℝ)*partitionPart 1 (g*q))) :=
        mul_le_mul_of_nonneg_left (hexp.trans (mul_le_mul_of_nonneg_left (hN _ hn) he)) hU
    _ = _ := by push_cast; ring

theorem shift_compare {c : ℝ} (growth : Growth c) {g : ℕ} (hg : 0<g)
    (f : ℕ → ℕ) (A : ℝ) (ha : 0≤A)
    (bounds : ∀ q : ℕ, 1≤q → q≤f q ∧ (f q:ℝ) ≤ q+A*Real.sqrt q) :
    ∃ D : ℝ, 0≤D ∧ ∀ᶠ q : ℕ in atTop,
      partitionPart g (f q) * (q:ℝ)^colorOrder g ≤ D * partitionPart 1 (g*q) := by
  exact window_of_bounds growth.nonneg hg growth.lower (growth.upper g hg) f A ha bounds

theorem argument_window (b q : ℕ) (hq : 1≤q) :
    q ≤ argument b q ∧ (argument b q:ℝ) ≤ q +
      ((b:ℝ)+(b+1)*(b+1)+((b/2+1:ℕ):ℝ)*b)*Real.sqrt q := by
  have hs : (Nat.sqrt q:ℝ)≤Real.sqrt q := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' q
  have one : 1≤Real.sqrt q := by
    exact Real.one_le_sqrt.mpr (by exact_mod_cast hq)
  unfold argument shiftedSize
  split
  · constructor
    · omega
    · push_cast
      have hh := mul_le_mul_of_nonneg_left one (show 0≤(b:ℝ) by positivity)
      nlinarith [mul_nonneg (by positivity : (0:ℝ)≤(b+1:ℝ)*(b+1)) (Real.sqrt_nonneg (q:ℝ)),
        mul_nonneg (by positivity : (0:ℝ)≤((b/2+1:ℕ):ℝ)*b) (Real.sqrt_nonneg (q:ℝ))]
  · constructor
    · omega
    · have hfixed := mul_le_mul_of_nonneg_left one
        (show (0:ℝ)≤(b:ℝ)+(b+1)*(b+1) by positivity)
      have hmul := mul_le_mul_of_nonneg_right hs
        (show (0:ℝ)≤((b/2+1:ℕ):ℝ)*b by positivity)
      push_cast at *
      linarith

theorem fixed_from_growth {c : ℝ} (growth : Growth c) {g b : ℕ} (hg : 0<g)
    (drop : 9≤quarterCost g b) : defectTerm g b =O[atTop] remainderScale :=
  fixed_omission hg drop (shift_compare growth hg (argument b) _ (by positivity)
    (argument_window b))

theorem finite_omissions {c : ℝ} (growth : Growth c) (S : Finset (ℕ × ℕ))
    (drop : ∀ p ∈ S, 0<p.1 ∧ 9≤quarterCost p.1 p.2) :
    (fun n => ∑ p∈S, defectTerm p.1 p.2 n) =O[atTop] remainderScale :=
  IsBigO.sum (fun p hp => fixed_from_growth growth (drop p hp).1 (drop p hp).2)

theorem shifts_of_window {g : ℕ} (win : WindowGrowth g) (hg : 0<g) (s : ℕ) :
    ∃ D : ℝ, 0≤D ∧ ∀ᶠ m : ℕ in atTop,
      partitionPart g (m+s) ≤ D*partitionPart 1 (g*m) / ((g*m:ℕ):ℝ)^(colorOrder g) := by
  have hwin (m : ℕ) (hm : 1≤m) :
      m ≤ m+s ∧ ((m+s:ℕ):ℝ) ≤ (m:ℝ)+(s:ℝ)*Real.sqrt m := by
    refine ⟨Nat.le_add_right _ _,?_⟩
    have hroot := Real.one_le_sqrt.mpr (show (1:ℝ)≤m by exact_mod_cast hm)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hroot (show 0≤(s:ℝ) by positivity)]
  obtain ⟨D,hD,hb⟩ := win (fun m => m+s) s (by positivity) hwin
  have rg : (0:ℝ)<g := by exact_mod_cast hg
  refine ⟨(g:ℝ)^colorOrder g*D,by positivity,?_⟩
  filter_upwards [hb,eventually_ge_atTop (1:ℕ)] with m h hm
  have rm : (0:ℝ)<m := by exact_mod_cast hm
  rw [le_div_iff₀ (by positivity), Nat.cast_mul,Real.mul_rpow rg.le rm.le]
  convert mul_le_mul_of_nonneg_left h (show 0≤(g:ℝ)^colorOrder g by positivity) using 1 <;> ring

theorem positive_shifts {c : ℝ} (growth : Growth c) {g : ℕ} (hg : 0<g) (s : ℕ) :
    ∃ D : ℝ, 0≤D ∧ ∀ᶠ m : ℕ in atTop,
      partitionPart g (m+s) ≤ D*partitionPart 1 (g*m) / ((g*m:ℕ):ℝ)^(colorOrder g) := by
  exact shifts_of_window (window_of_bounds growth.nonneg hg growth.lower (growth.upper g hg)) hg s

theorem colored_of_growth {c : ℝ} (growth : Growth c)
    (trunc : ∀ g ∈ rows, ∃ C : ℝ, 0≤C ∧ ∀ᶠ m : ℕ in atTop,
      |partitionPart g m - elementaryPart g m| ≤
        C * partitionPart g m / (m:ℝ)^(omittedOrder g)) : ColoredAsymptotics :=
  ⟨trunc,fun _ hg s _ => positive_shifts growth (Finset.mem_Icc.mp hg).1 s⟩

end
end A002956.LiftedParts
