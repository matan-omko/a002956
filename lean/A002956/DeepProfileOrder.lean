import A002956.ProfileRowCheck
import A002956.DeepNewton
import A002956.DeepBalance
import A002956.DeepDifference

namespace A002956.DeepProfile
open Filter Transfer
noncomputable section

/-- The dense coefficient of degree i acts at shift b-i. -/
def descending (s : ℤ) : List ℤ → List (ℤ × ℤ)
  | [] => []
  | a::p => (s,a) :: descending (s-1) p

/-- No target precision or ambient order enters the Laurent polynomial. -/
def stencil (g b : ℕ) : List (ℤ × ℤ) := descending b (rowPoly g b)

theorem descending_apply (f : ℕ → ℝ) (q : ℕ) (p : List ℤ)
    {s : ℤ} {n : ℕ} (hn : (q:ℤ)+s=n) (hp : p.length ≤ n) :
    evalPoly f n p = DeepNewton.apply (descending s p) f q := by
  induction p generalizing s n with
  | nil => simp [evalPoly,descending,DeepNewton.apply]
  | cons a p ih =>
    cases n with
    | zero => simp at hp
    | succ n =>
      have he := ih (s:=s-1) (n:=n) (by omega) (by simpa using hp)
      rw [evalPoly,he]
      simp [descending,DeepNewton.apply,hn]

theorem exact_stencil {g b q : ℕ} (hg : 0 < g) (room : 2*b < q)
    (hp : (rowPoly g b).length ≤ q+b) :
    (ProfileRow.count g b q : ℝ) = DeepNewton.apply (stencil g b) (partitionPart g) q :=
  (ProfileRow.defect_count hg room).trans
    (descending_apply _ _ _ (by push_cast; rfl) hp)

theorem eventually_stencil {g : ℕ} (hg : 0 < g) (b : ℕ) :
    ∀ᶠ q : ℕ in atTop, (ProfileRow.count g b q : ℝ) =
      DeepNewton.apply (stencil g b) (partitionPart g) q := by
  filter_upwards [eventually_gt_atTop (2*b),eventually_ge_atTop (rowPoly g b).length]
    with q hq hp using exact_stencil hg hq (by omega)

end
end A002956.DeepProfile

namespace A002956.DeepProfile
open Filter Asymptotics Balance LiftedParts Finset Euler Elementary Descent Real ProfileRow
noncomputable section
variable {g b q : ℕ}

theorem long_bound (hg : 0<g) (hq : 3≤q) (hb : b≤q) :
    ((longList g b q).card : ℝ) ≤
      (2*(g:ℝ)*q*exp (-(c/6*√(q:ℝ))))*(Z (g*q)*SieveRates.excess g b) := by
  have hq' : 0<q := by omega
  have hn := Nat.mul_pos hg hq'
  have ht := t_pos hn hg
  obtain ⟨h0,h1⟩ := radius_mem hn hg
  let r := radius (g*q) g
  let L := ∑ i ∈ longTypes (g*(q+b)) (q+b) (q/2), r^size (q+b) i
  have hs := Sieve.large_parts (@size (g*(q+b)) (q+b))
    (fun i => (size_bounds (show 0<q+b by omega) i).1)
    (q+b) (longTypes (g*(q+b)) (q+b) (q/2)) h0 h1
  have hs' : ((longList g b q).card:ℝ) ≤ L*(productAt g (q+b) (t (g*q) g) / r^(q+b)) := by
    rw [← mul_div_assoc,le_div_iff₀ (pow_pos h0 _)]
    exact hs
  have hl : L ≤ 2*(g:ℝ)*q*exp (-(c/6*√(q:ℝ))) := by
    apply (SieveRates.long ht).trans
    refine mul_le_mul ?_ (exp_le_exp.mpr (neg_le_neg ?_)) (by positivity) (by positivity)
    · exact_mod_cast (show g*(q+b)≤2*g*q by nlinarith)
    · apply le_trans _ (large_weight hg hq)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (by exact_mod_cast Nat.le_mul_of_pos_left q hg)) (by have := c_pos; positivity)
  apply hs'.trans
  exact mul_le_mul hl (shifted_product hg hq' b)
    (div_pos (product_pos (by omega) ht) (pow_pos h0 _)).le (by positivity)

def tailConstant (g b : ℕ) : ℝ :=
  2*g*Nat.card (Ledger g b)*SieveRates.excess g b

/-- Admitting positive parts longer than half the quotient costs an
exponentially small fraction of the exponential scale. -/
theorem exponential (hg : 0<g) (hq : 3≤q) (hb : b≤q) :
    |(freeCount g b q:ℝ) - ProfileRow.count g b q| ≤
      tailConstant g b * Z (g*q) * (q:ℝ) * exp (-(c/6*√(q:ℝ))) := by
  obtain ⟨h0,h1⟩ := tail_card hg (show 0<q by omega) b
  have hh : |(freeCount g b q:ℝ)-ProfileRow.count g b q| ≤
      (Nat.card (Ledger g b):ℝ)*(longList g b q).card := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h0)),sub_le_iff_le_add']
    exact_mod_cast h1
  exact (hh.trans (mul_le_mul_of_nonneg_left (long_bound hg hq hb) (Nat.cast_nonneg _))).trans_eq
    (by unfold tailConstant; ring)

theorem gap (k : ℕ) :
    ∀ᶠ q : ℕ in atTop, (q:ℝ)*exp (-(c/6*√(q:ℝ))) ≤ 1/(q:ℝ)^k := by
  have hc := c_pos
  filter_upwards [SieveRates.log_gap (by norm_num : (0:ℝ)<1/2)
    (show 0<(c/6)/(↑(k+1:ℕ):ℝ) by positivity),eventually_gt_atTop (0:ℕ)] with q hl hq
  rw [← sqrt_eq_rpow,div_mul_eq_mul_div] at hl
  have hu : (↑(k+1:ℕ):ℝ)*log q ≤ c/6*√(q:ℝ) := by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hl
  have he := exp_le_exp.mpr hu
  rw [exp_nat_mul,exp_log (by positivity),pow_succ] at he
  rw [exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity),one_mul,mul_comm]
  exact he

theorem unweighted (hg : 0<g) (b k : ℕ) :
    (fun q : ℕ => (freeCount g b q : ℝ) -
      DeepNewton.apply (stencil g b) (partitionPart g) q) =O[atTop]
      (fun q : ℕ => Z (g*q)/(q:ℝ)^k) := by
  refine Asymptotics.IsBigO.of_bound (tailConstant g b) ?_
  filter_upwards [eventually_stencil hg b,gap k,eventually_ge_atTop (3+b)] with q hs hq h
  have hp := zpos (g*q)
  have hc : 0≤tailConstant g b := by unfold tailConstant SieveRates.excess; positivity
  rw [←hs,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0≤Z (g*q)/(q:ℝ)^k)]
  apply (exponential hg (show 3≤q by omega) (show b≤q by omega)).trans
  rw [mul_assoc (tailConstant g b * Z (g*q))]
  exact (mul_le_mul_of_nonneg_left hq (mul_nonneg hc hp.le)).trans_eq (by ring)

end
end A002956.DeepProfile

namespace A002956.DeepProfile
open Filter Asymptotics Balance Descent
noncomputable section
variable {g : ℕ}

/-- Uniformly in the ambient order, including nonmultiples of g, a
fixed profile has a Laurent formula to any polynomial precision. -/
theorem weighted (hg : 0<g) (b k : ℕ) :
    (fun n : ℕ => if g∣n then ((n/g).totient:ℝ)/g *
      ((freeCount g b (n/g):ℝ) - DeepNewton.apply (stencil g b) (partitionPart g) (n/g))
      else 0) =O[atTop] (fun n : ℕ => Z n/(n:ℝ)^k) := by
  have h := (DeepBalance.weight hg (unweighted hg b (k+1))).const_mul_left (g:ℝ)⁻¹
  refine Asymptotics.IsBigO.congr_left h ?_
  intro n
  split <;> ring

theorem local_unweighted (hg : 0<g) (b k : ℕ) :
    (fun q : ℕ => (localCount g b q:ℝ) -
      DeepNewton.apply (stencil g b) (partitionPart g) q/(g:ℝ)) =O[atTop]
    (fun q : ℕ => Z (g*q)/(q:ℝ)^k) := by
  have h := (DeepBalance.local_estimate hg b k).add
    ((unweighted hg b k).const_mul_left (g:ℝ)⁻¹)
  refine Asymptotics.IsBigO.congr_left h ?_
  intro q
  simp only [Pi.add_apply,Balance.error]
  ring

theorem local_weighted (hg : 0<g) (b k : ℕ) :
    (fun n : ℕ => if g∣n then ((n/g).totient:ℝ) *
      ((localCount g b (n/g):ℝ) -
        DeepNewton.apply (stencil g b) (partitionPart g) (n/g)/(g:ℝ))
      else 0) =O[atTop] (fun n : ℕ => Z n/(n:ℝ)^k) :=
  DeepBalance.weight hg (local_unweighted hg b (k+1))

end
end A002956.DeepProfile

namespace A002956.DeepProfile
open Filter Asymptotics LiftedParts Descent Deep
noncomputable section
variable {g : ℕ}

/-- The combinatorial bound gains one half power per prohibited pattern. -/
theorem local_rate (hg : 0<g) (b : ℕ) :
    (fun q => (localCount g b q:ℝ)) =O[atTop] unitRate g (depth b) := by
  obtain ⟨D,hD,hd⟩ := Deep.window hg (argument b) _ (by positivity) (argument_window b)
  have hp : 0≤price g b := by unfold price; positivity
  refine Asymptotics.IsBigO.of_bound (price g b * D) ?_
  filter_upwards [hd,eventually_gt_atTop (2*b+2)] with q h hq
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hh := half_powers (q:=q) (b:=b) hg (by omega) (by omega)
  rw [unitRate, Real.norm_natCast, Real.norm_of_nonneg (by unfold partitionPart; positivity),
    ← mul_div_assoc, le_div_iff₀ (by positivity),Real.rpow_add qp,
    mul_comm ((q:ℝ)^colorOrder g),← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0≤(q:ℝ)^colorOrder g)).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left h hp

/-- Any desired profile scale can absorb an error at sufficiently high
inverse-power precision on the elementary exponential scale. -/
theorem z_unit (hg : 0<g) (k : ℕ) :
    (fun q : ℕ => Z (g*q) / (q:ℝ)^(g+k+1)) =O[atTop] unitRate g k := by
  obtain ⟨l,_,hl,_,hu⟩ := ordinary Circle.truncation
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  refine Asymptotics.IsBigO.of_bound ((g:ℝ)/l) ?_
  filter_upwards [eventually_ge_atTop (N+1)] with q hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have qp : (0:ℝ)<q := by linarith
  have h := (hN (g*q) ((show N≤q by omega).trans (Nat.le_mul_of_pos_left q hg))).1
  have hz := zpos (g*q)
  have he : (q:ℝ)^(colorOrder g + (k:ℝ)/2) ≤ (q:ℝ)^(g+k) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hq1
    unfold colorOrder
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) g,Nat.cast_nonneg (α:=ℝ) k]
  have hb : Z (g*q) ≤ ((g:ℝ)/l) * partitionPart 1 (g*q) * q := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hl]
    rw [Nat.cast_mul] at h
    convert h using 1 <;> ring
  rw [unitRate,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by unfold partitionPart; positivity), ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),pow_succ]
  exact ((mul_le_mul_of_nonneg_left he hz.le).trans
    (mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ)≤(q:ℝ)^(g+k)))).trans_eq (by ring)

/-- The Laurent action inherits the full depth of the local obstruction. -/
theorem order (hg : 0<g) (b : ℕ) :
    DeepNewton.apply (stencil g b) (partitionPart g) =O[atTop] unitRate g (depth b) := by
  have hr := (local_unweighted hg b (g+depth b+1)).trans (z_unit hg (depth b))
  have ho := ((local_rate hg b).sub hr).const_mul_left (g:ℝ)
  refine Asymptotics.IsBigO.congr_left ho ?_
  intro q
  simp only [Pi.sub_apply,sub_sub_cancel]
  exact mul_div_cancel₀ _ (by positivity : (g:ℝ)≠0)

end
end A002956.DeepProfile
