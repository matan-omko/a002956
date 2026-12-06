import A002956.Diagonal
import A002956.PowerOptimal

/-!
# Current-input truncation by comparison with lower-order partition sums

At each input the test uses only the proposed approximations, never the
unknown count. The cutoff need not be monotone. Its asymptotic guarantee
does not certify that the error at an individual input is below one half.
-/
namespace A002956.Adaptive
open Filter Asymptotics Topology Finset Diagonal Power
noncomputable section

def Pass (F : ℕ → ℕ → ℝ) (n k : ℕ) : Prop :=
  ∀ r ∈ range (k/4+1), |F k n - partition (4*r) n| ≤ scale n * (1 / (n:ℝ)^r)

def Expansion (F : ℕ → ℕ → ℝ) : Prop :=
  ∀ k, (fun n => actual n - F k n) =O[atTop] Deep.err (k+1)

theorem part : Expansion partition := fun k => (Deep.expansion (k+1) (by omega)).1
theorem elem : Expansion elementary := fun k => (Deep.expansion (k+1) (by omega)).2

theorem poly {c : ℕ → ℕ → ℝ} (hc : Good normalized c) : Expansion (periodic c) := by
  have hm : Leading.main =O[atTop] scale := by
    apply IsBigO.of_bound 2
    filter_upwards [eventually_gt_atTop (0:ℕ), (Leading.partition_limit Circle.truncation).eventually
      (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with n hn h
    have hp := Nat.totient_pos.mpr hn
    have ht : 0 < Leading.main n := by unfold Leading.main; positivity
    rw [Real.norm_of_nonneg ht.le,Real.norm_of_nonneg (by unfold scale; positivity)]
    linarith [(lt_div_iff₀ ht).mp h]
  intro k
  apply (hm.mul (hc k)).congr' _ (Eventually.of_forall fun n => by simp only [x_pow,Deep.err])
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp := Nat.totient_pos.mpr hn
  have ht : 0 < Leading.main n := by unfold Leading.main; positivity
  rw [normalized, mul_sub, mul_div_cancel₀ _ ht.ne',periodic]

private theorem slack {r k : ℕ} (h : 4*r ≤ k) : Deep.err (k+1) =o[atTop] Deep.err (4*r) :=
  (isBigO_refl scale atTop).mul_isLittleO
    (Power.faster (L:=4*r) (α:=((k+1:ℕ):ℝ)/4) (by
      have : (↑(4*r:ℕ):ℝ) < ↑(k+1:ℕ) := by exact_mod_cast Nat.lt_succ_of_le h
      linarith))

private theorem err_eq (r n : ℕ) : Deep.err (4*r) n = scale n * (1 / (n:ℝ)^r) := by
  rw [Deep.err,show (↑(4*r:ℕ):ℝ)/4 = r by push_cast; ring,Real.rpow_natCast]

theorem fixed {F : ℕ → ℕ → ℝ} (hF : Expansion F) (k : ℕ) :
    ∀ᶠ n in atTop, Pass F n k := by
  unfold Pass
  refine (Finset.eventually_all _).mpr fun r hr => ?_
  have h := mem_range.mp hr
  have he := ((part (4*r)).trans_isLittleO (slack (le_refl (4*r)))).sub
    ((hF k).trans_isLittleO (slack (r:=r) (by omega)))
  filter_upwards [he.bound (show (0:ℝ)<1 by norm_num)] with n hn
  rw [sub_sub_sub_cancel_left,one_mul,err_eq,Real.norm_eq_abs,
    Real.norm_of_nonneg (by unfold scale; positivity)] at hn
  exact hn

theorem finite_bound {F : ℕ → ℕ → ℝ} {k n r : ℕ} (hp : Pass F n k) (hr : 4*r ≤ k) :
    |actual n - F k n| ≤ |actual n - partition (4*r) n| + scale n * (1 / (n:ℝ)^r) := by
  apply (abs_sub_le _ (partition (4*r) n) _).trans
  rw [abs_sub_comm (partition (4*r) n)]
  exact add_le_add_left (hp r (mem_range.mpr (by omega))) _

theorem sound {F : ℕ → ℕ → ℝ} {J : ℕ → ℕ} (hJ : Tendsto J atTop atTop)
    (hp : ∀ᶠ n in atTop, Pass F n (J n)) : Superalgebraic (fun n => F (J n) n) := by
  intro α
  obtain ⟨r,hr⟩ := exists_nat_gt α
  have hd : (fun n => partition (4*r) n - F (J n) n) =O[atTop] Deep.err (4*r) := by
    apply IsBigO.of_bound 1
    filter_upwards [hp,tendsto_atTop.mp hJ (4*r)] with n hn hk
    rw [Real.norm_eq_abs,abs_sub_comm,one_mul,err_eq,Real.norm_of_nonneg (by unfold scale; positivity)]
    exact hn r (mem_range.mpr (by omega))
  have he := ((part (4*r)).trans_isLittleO (slack (le_refl (4*r)))).isBigO.add hd
  have hx : (fun n => actual n - F (J n) n) =O[atTop] Deep.err (4*r) :=
    he.congr_left fun _ => sub_add_sub_cancel _ _ _
  apply (Deep.relative (f:=fun n => F (J n) n) hx).trans_isLittleO
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    intro h
    exact (by positivity : (0:ℝ)<1/(n:ℝ)^α).ne' h |>.elim
  have ht := ((tendsto_rpow_atTop (sub_pos.mpr hr)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop (1:ℝ)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  simp only [Function.comp_apply,Real.rpow_sub hn',one_div,inv_div_inv,inv_div,
    show (↑(4*r:ℕ):ℝ)/4 = r by push_cast; ring]

end
end A002956.Adaptive

namespace A002956.Adaptive
open Filter Asymptotics Topology Finset Diagonal Power

/-- Stop at the first rejected order. If order zero fails use zero anyway. -/
def accepts (test : ℕ → ℕ → Prop) [DecidableRel test] (n k : ℕ) : Bool :=
  (List.range (k+1)).all fun i => decide (test n i)

theorem accepts_iff {test : ℕ → ℕ → Prop} [DecidableRel test] (n k : ℕ) :
    accepts test n k = true ↔ ∀ i ∈ range (k+1), test n i := by
  simp [accepts]

def select (test : ℕ → ℕ → Prop) [DecidableRel test] (cap : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => accepts test n k = true) (cap n)

theorem selection {test : ℕ → ℕ → Prop} [DecidableRel test] {cap : ℕ → ℕ}
    (hcap : Tendsto cap atTop atTop) (ht : ∀ k, ∀ᶠ n in atTop, test n k) :
    Tendsto (select test cap) atTop atTop ∧ (∀ n, select test cap n ≤ cap n) ∧
    ∀ᶠ n in atTop, ∀ i ≤ select test cap n, test n i := by
  have hf (k : ℕ) : ∀ᶠ n in atTop, ∀ i ∈ range (k+1), test n i :=
    (Finset.eventually_all _).mpr fun i _ => ht i
  refine ⟨tendsto_atTop.mpr ?_, fun n => Nat.findGreatest_le _, ?_⟩
  · intro k
    filter_upwards [tendsto_atTop.mp hcap k,hf k] with n hb hh
    exact Nat.le_findGreatest (P:=fun k => accepts test n k = true) hb ((accepts_iff n k).mpr hh)
  · filter_upwards [hf 0] with n h
    have hh := Nat.findGreatest_spec (P:=fun k => accepts test n k = true)
      (Nat.zero_le (cap n)) ((accepts_iff n 0).mpr h)
    exact fun i hi => (accepts_iff n _).mp hh i (mem_range.mpr (Nat.lt_succ_of_le hi))

def ratTest (E : ℕ → ℕ → ℚ) (S : ℕ → ℚ) (n k : ℕ) : Bool :=
  (List.range (k/4+1)).all fun r => decide (|E k n - E (4*r) n| ≤ S n * (1 / (n:ℚ)^r))

def cutoff (E : ℕ → ℕ → ℚ) (S : ℕ → ℚ) (cap : ℕ → ℕ) : ℕ → ℕ :=
  select (fun n k => ratTest E S n k = true) cap

noncomputable section

def diff (f : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, n => f n
  | j+1, n => diff f j (n+1) - diff f j n

def table (k n : ℕ) : ℚ :=
  ∑ g ∈ Icc 1 (k+1), if g ∣ n then ((n/g).totient:ℚ) *
    ∑ j ∈ range ((k+1-g)/2+1), Deep.coeff g j * diff (fun q => partitions g q) j (n/g) else 0

def base (n : ℕ) : ℚ := (n.totient:ℚ) * partitions 1 n

theorem table_cast (k n : ℕ) : (table k n : ℝ) = partition k n := by
  have hd (g j q : ℕ) : (diff (fun q => partitions g q) j q : ℝ) = delta (partitionPart g) j q := by
    induction j generalizing q with
    | zero => simp [diff, delta,partitionPart]
    | succ j ih => simp [diff,delta,ih]
  simp only [table,partition,Deep.series,Deep.row,Deep.weight,Rat.cast_sum,apply_ite
    (fun a : ℚ => (a:ℝ)),Rat.cast_mul,Rat.cast_natCast,Rat.cast_zero,hd]

theorem ratTest_iff (n k : ℕ) : ratTest table base n k = true ↔ Pass partition n k := by
  simp only [ratTest,List.all_eq_true,List.mem_range,decide_eq_true_eq,Pass,mem_range]
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  rw [← Rat.cast_le (K:=ℝ)]
  simp only [Rat.cast_abs,Rat.cast_sub,table_cast,Rat.cast_mul,base,Rat.cast_natCast,
    scale,Rat.cast_div,Rat.cast_pow,Rat.cast_one]

theorem rational {cap : ℕ → ℕ} (hcap : Tendsto cap atTop atTop) :
    Tendsto (cutoff table base cap) atTop atTop ∧ (∀ n, cutoff table base cap n ≤ cap n) ∧
    ∀ J : ℕ → ℕ, Tendsto J atTop atTop → J ≤ᶠ[atTop] cutoff table base cap →
      Superalgebraic (fun n => partition (J n) n) := by
  obtain ⟨ht,hb,hp⟩ := selection (test:=fun n k => ratTest table base n k = true)
    hcap (fun k => (fixed part k).mono fun n h => (ratTest_iff n k).mpr h)
  refine ⟨ht,hb,fun J hj h => sound hj ?_⟩
  filter_upwards [hp,h] with n hn hJ
  exact (ratTest_iff n _).mp (hn _ hJ)

def jointTest (c : ℕ → ℕ → ℝ) (n k : ℕ) :=
  Pass partition n k ∧ Pass elementary n k ∧ Pass (periodic c) n k

open scoped Classical in
theorem joint {c : ℕ → ℕ → ℝ} (hc : Good normalized c) {cap : ℕ → ℕ}
    (hcap : Tendsto cap atTop atTop) :
    Tendsto (select (jointTest c) cap) atTop atTop ∧
    (∀ n, select (jointTest c) cap n ≤ cap n) ∧
    ∀ J : ℕ → ℕ, Tendsto J atTop atTop → J ≤ᶠ[atTop] select (jointTest c) cap →
      Simultaneous c J := by
  obtain ⟨ht,hb,hp⟩ := selection (test:=jointTest c) hcap
    (fun k => (fixed part k).and ((fixed elem k).and (fixed (poly hc) k)))
  refine ⟨ht,hb,fun J hj h => ?_⟩
  have hv : ∀ᶠ n in atTop, jointTest c n (J n) := by
    filter_upwards [hp,h] with n hn hJ
    exact hn _ hJ
  exact ⟨sound hj (hv.mono fun _ h => h.1), sound hj (hv.mono fun _ h => h.2.1),
    sound hj (hv.mono fun _ h => h.2.2)⟩

end
end A002956.Adaptive
