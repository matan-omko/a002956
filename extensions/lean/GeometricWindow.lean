import GeometricSieve

namespace A002956.GeometricSieve
open Finset Filter Asymptotics Real Elementary Descent Records
noncomputable section

/-- The sum of all oriented records with g(1+b) ≤ δ√n. -/
def windowCount (δ : ℝ) (n : ℕ) : ℕ :=
  ∑ g ∈ n.divisors, (n/g).totient * ∑ b ∈ range (height δ n g), localCount g b (n/g)

theorem mem_window {δ : ℝ} {n g b : ℕ} (hg : 0<g) :
    b ∈ range (height δ n g) ↔ (g:ℝ)*(1+b) ≤ δ*√n := by
  rw [mem_range, Nat.lt_iff_add_one_le, height, Nat.le_div_iff_mul_le hg,
    Nat.le_floor_iff' (by positivity)]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,width,add_comm,mul_comm]

abbrev Packet (δ : ℝ) (n : ℕ) := Deep.Omitted 0 (height δ n) n

def project {δ : ℝ} {n : ℕ} [NeZero n] (r : Packet δ n) : Atom n :=
  Deep.projectOmitted r

theorem packet_count (δ : ℝ) (n : ℕ) :
    Nat.card (Packet δ n) = windowCount δ n := by
  rw [Packet,Deep.count_extra]
  simp [Deep.extraCount,Deep.dropped,windowCount]

variable {ε δ : ℝ} {n : ℕ} [NeZero n]

theorem coverage (he : 0<ε) (hed : 6*ε ≤ δ) :
    missing (@project δ n _) ≤ Majorant.noCore n (Near.K (height ε n)) := by
  classical
  rw [Majorant.noCore,dif_neg (NeZero.ne n)]
  have lift (a : Atom n) (h : CoreFound (Near.K (height ε n)) a) :
      ∃ p : Packet δ n, project p = a := by
    obtain ⟨⟨g,i,b,r⟩,eq⟩ := Deep.omitted_of_core (L:=0) h (by
      rintro ⟨⟨d,_⟩,_⟩
      have := mem_Icc.mp (mem_filter.mp d.property).1
      omega)
    have hg := Nat.pos_of_mem_divisors g.property
    have hb : b.val < 6*height ε n g.val := mem_range.mp (mem_filter.mp b.property).1
    have hb' : (g.val:ℝ)*(1+b.val) ≤ δ*√n := by
      have hl : (1:ℝ)+b.val ≤ 6*height ε n g.val := by
        exact_mod_cast (show 1+b.val ≤ 6*height ε n g.val by omega)
      have hr := (height_range he hg n).1
      unfold width at hr
      linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg g.val : (0:ℝ)≤g.val),
        mul_le_mul_of_nonneg_right hed (sqrt_nonneg (n:ℝ))]
    exact ⟨⟨g,i,⟨b.val,mem_filter.mpr ⟨(mem_window hg).mpr hb',Nat.zero_le _⟩⟩,r⟩,eq⟩
  exact Nat.card_le_card_of_injective
    (fun a => ⟨a.val,fun h => a.property (lift a.val h)⟩)
    (fun _ _ e => Subtype.ext (congrArg (fun x : {a : Atom n // ¬CoreFound (Near.K (height ε n)) a} => x.val) e))

def repetitions (δ : ℝ) (n : ℕ) :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    excess (@project δ n _)

theorem balance (δ : ℝ) (n : ℕ) [NeZero n] :
    a n + repetitions δ n = windowCount δ n + missing (@project δ n _) := by
  rw [repetitions,dif_neg (NeZero.ne n),← packet_count]
  exact incidence_balance (@project δ n _)

/-- Exact cutoff from §3 with multiplicities removed. The only remaining
term for the unweighted incidence formula is the repetition count. -/
theorem deduplicated_localization (hd : 0<δ) :
    ∃ η : ℝ, 0<η ∧
      (fun n => actual n + repetitions δ n - windowCount δ n) =O[atTop]
        (fun n : ℕ => Z n * exp (-(η*√n))) := by
  obtain ⟨ε₀,hε₀⟩ := exists_admissible
  let ε := min ε₀ (δ/6)
  have hep : 0<ε := lt_min hε₀.1 (by positivity)
  have he : admissible ε := by
    have hc := c_pos
    exact ⟨hep,(mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans hε₀.2⟩
  have hed : 6*ε ≤ δ := by linarith [show ε ≤ δ/6 from min_le_right _ _]
  obtain ⟨η,hη,ho⟩ := noCore_exponential he
  refine ⟨η,hη,IsBigO.trans (isBigO_iff.mpr ⟨1,?_⟩) ho⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  letI : NeZero n := ⟨hn.ne'⟩
  have eq : actual n + repetitions δ n = (windowCount δ n:ℝ) + missing (@project δ n _) := by
    unfold actual
    exact_mod_cast balance δ n
  rw [eq,add_sub_cancel_left,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
  exact_mod_cast coverage (n:=n) hep hed

end
end A002956.GeometricSieve
