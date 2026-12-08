import A002956.Elementary
import A002956.Tail

namespace A002956.Elementary
open Filter Topology LiftedParts Asymptotics
noncomputable section

def Truncation : Prop := ∀ g ∈ rows, ∃ C : ℝ, 0≤C ∧ ∀ᶠ m : ℕ in atTop,
  |partitionPart g m - elementaryPart g m| ≤
      C * partitionPart g m / (m:ℝ)^(omittedOrder g)

def mainExp (g m : ℕ) := Real.exp (c * Real.sqrt ((g:ℝ)*m))
def normMass (g m : ℕ) (y : ℝ) := y * (m:ℝ)^colorOrder g * m

theorem main_comparison {g : ℕ} (hg : 0<g) :
    ∃ l u : ℝ, 0<l ∧ 0<u ∧ ∀ᶠ m : ℕ in atTop,
      l*mainExp g m ≤ normMass g m (elementaryPart g m) ∧
      normMass g m (elementaryPart g m) ≤ u*mainExp g m := by
  have hp : (0:ℝ)<g := by exact_mod_cast hg
  have hl : 0<lead g := by unfold lead H; positivity
  have hb : 0 ≤ B g := by unfold B colorOrder; linarith
  let L := lead g * (1/24:ℝ)^B g * (1/2) / Real.exp (Real.pi*g/6)
  refine ⟨L,lead g*2,by unfold L; positivity,by positivity,?_⟩
  have hlim := (series_limit g).comp (X_limit hg)
  filter_upwards [eventually_ge_atTop g,hlim.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
    hlim.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with m hm h1 h2
  change 1/2 < series g (X g m) at h1
  change series g (X g m) < 2 at h2
  have hmg : (g:ℝ)≤m := by exact_mod_cast hm
  have ht : 0<T g m := by unfold T; linarith
  have hx : (1:ℝ)/24 ≤ (m:ℝ)/T g m := by rw [le_div_iff₀ ht]; unfold T; linarith
  have hy : (m:ℝ)/T g m ≤ 1 := by rw [div_le_iff₀ ht]; unfold T; linarith
  have hpow := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1/24) hx hb
  have hpow' := Real.rpow_le_rpow (by positivity : (0:ℝ)≤m/T g m) hy hb
  rw [Real.one_rpow] at hpow'
  have he := exp_window hg hm
  have hex : mainExp g m / Real.exp (Real.pi*g/6) ≤ Real.exp (X g m) := by
    rw [mainExp,← Real.exp_sub,Real.exp_le_exp]; linarith [he.2]
  have hu : Real.exp (X g m) ≤ mainExp g m := Real.exp_le_exp.mpr he.1
  have sp : 0 < series g (X g m) := by linarith
  have me : 0 < mainExp g m := Real.exp_pos _
  unfold normMass
  rw [normal hg hm]
  constructor
  · calc
      _ = lead g*(1/24:ℝ)^B g*(1/2)*(mainExp g m/Real.exp (Real.pi*g/6)) := by unfold L; ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ lead g*1*2*mainExp g m := by gcongr
      _ = _ := by ring

theorem close (h : Truncation) {g : ℕ} (hg : g∈rows) :
    ∀ᶠ m : ℕ in atTop, partitionPart g m ≤ 2*elementaryPart g m ∧
      elementaryPart g m ≤ 2*partitionPart g m := by
  obtain ⟨C,hC,hb⟩ := h g hg
  have lim := (tendsto_rpow_atTop (show 0 < omittedOrder g by unfold omittedOrder; positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hb,lim.eventually (eventually_gt_atTop (2*C))] with m hm he
  change 2*C < (m:ℝ)^omittedOrder g at he
  have hp : (0:ℝ)<(m:ℝ)^omittedOrder g := by linarith
  have pn : 0≤partitionPart g m := Nat.cast_nonneg _
  have hh : C*partitionPart g m / (m:ℝ)^omittedOrder g ≤ partitionPart g m/2 := by
    rw [div_le_div_iff₀ hp (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_le_mul_of_nonneg_left he.le pn]
  obtain ⟨lo,hi⟩ := abs_le.mp (hm.trans hh)
  constructor <;> linarith

theorem partition_comparison (h : Truncation) {g : ℕ} (hg : g∈rows) :
    ∃ l u : ℝ, 0<l ∧ 0<u ∧ ∀ᶠ m : ℕ in atTop,
      l*mainExp g m ≤ normMass g m (partitionPart g m) ∧
      normMass g m (partitionPart g m) ≤ u*mainExp g m := by
  obtain ⟨l,u,hl,hu,hx⟩ := main_comparison (Finset.mem_Icc.mp hg).1
  refine ⟨l/2,2*u,by positivity,by positivity,?_⟩
  filter_upwards [hx,close h hg] with m hm hc
  have h1 := mul_le_mul_of_nonneg_right hc.1 (show 0≤(m:ℝ)^colorOrder g*m by positivity)
  have h2 := mul_le_mul_of_nonneg_right hc.2 (show 0≤(m:ℝ)^colorOrder g*m by positivity)
  unfold normMass at *
  constructor <;> linarith [hm.1,hm.2]

theorem window (h : Truncation) {g : ℕ} (hg : g∈rows) : WindowGrowth g := by
  apply window_of_bounds (show 0≤c by unfold c; positivity) (Finset.mem_Icc.mp hg).1
  · obtain ⟨l,_,hl,_,hx⟩ := partition_comparison h (show 1∈rows by decide)
    refine ⟨1/l,by positivity,?_⟩
    filter_upwards [hx] with m hm
    have hh := hm.1
    simp [normMass,colorOrder,mainExp] at hh
    apply le_of_mul_le_mul_left _ hl
    convert hh using 1
    field_simp
    ring
  · obtain ⟨_,u,_,hu,hx⟩ := partition_comparison h hg
    exact ⟨u,hu.le,hx.mono fun _ hm => hm.2⟩

theorem colored (h : Truncation) : ColoredAsymptotics :=
  ⟨h,fun _ hg s _ => shifts_of_window (window h hg) (Finset.mem_Icc.mp hg).1 s⟩

theorem tails (h : Truncation) (g : ℕ) (hg : g∈rows) :
    tailRow g =O[atTop] remainderScale := Differences.tail_rate hg (window h hg)

/-- Only the pointwise partition error is an analytic input. All finite
difference tails and shifted comparisons follow from it. -/
theorem targets (h : Truncation)
    (localization : (fun n => actual n-total localRow n) =O[atTop] remainderScale)
    (raw : ∀ g ∈ rows, (fun n => localRow g n - rawRow g n) =O[atTop] remainderScale) :
    Target E ∧ Target F :=
  targets_of_estimates ⟨localization,fun g hg =>
    row_bound_of_numerator g hg (raw g hg) (tails h g hg),weighted_replacement (colored h)⟩

end
end A002956.Elementary
