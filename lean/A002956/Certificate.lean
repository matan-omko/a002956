import A002956.Unconditional

/-! Finite two-sided certificates, using only the partition sieve, local counts
and numerical size conditions. No exact count at smaller moduli is an input. -/
namespace A002956.Certificate
open Filter Asymptotics Finset Descent SieveRates Euler Records
noncomputable section

/-- Only scalar tests. The factorization test inside Shape.Ready ranges over divisors. -/
structure Ready (L n : ℕ) : Prop where
  shape : Shape.Ready n
  numeric : ∃ t, Shape.Numerics n t
  positive : 0 < cutoff n
  large : 2 ≤ k n
  size : 100*k n^5 ≤ n
  depth : L ≤ k n
  fits : ∀ g ∈ n.divisors, ∀ b ∈ Deep.dropped L (Near.K (heights n)) g, 2*b < n/g
  shrink : ∀ j ≤ n/2, (n:ℝ)^Deep.exponent n * Z j < Z n / (n:ℝ)^4

theorem ready (L : ℕ) : ∀ᶠ n in atTop, Ready L n := by
  filter_upwards [Shape.ready,Shape.numerics,
    parameters (β:=1/2-3/100000) (by norm_num) (by norm_num),k_lower,k_size,
    large_power (by norm_num : (0:ℝ)<9/50) L, Deep.room L] with n ha ht hs hk hz hl hr
  refine ⟨ha,ht,hs.1,hk.2,hz,Nat.le_floor hl,hr,?_⟩
  intro j hj
  have hn := ha.large
  have np : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have jt : 2*(j:ℝ)≤n := by exact_mod_cast (show 2*j≤n by omega)
  have hsq : Real.sqrt j < 3/4 * Real.sqrt n := by
    nlinarith [Real.sq_sqrt np.le,Real.sq_sqrt (Nat.cast_nonneg j),
      Real.sqrt_nonneg (n:ℝ),Real.sqrt_nonneg (j:ℝ)]
  rw [lt_div_iff₀ (by positivity),mul_right_comm,← pow_add,Z,Z]
  have he : (n:ℝ)^(Deep.exponent n+4) = Real.exp (((Deep.exponent n:ℝ)+4)*Real.log n) := by
    rw [show (Deep.exponent n:ℝ)+4=((Deep.exponent n+4:ℕ):ℝ) by push_cast; rfl,
      Real.exp_nat_mul,Real.exp_log np]
  rw [he,← Real.exp_add,Real.exp_lt_exp]
  have hb : Budget n (Deep.exponent n) := hs.2
  unfold Budget at hb
  linarith [mul_lt_mul_of_pos_left hsq c_pos]

theorem finite_step {L n : ℕ} (h : Ready L n) :
    |actual n - Deep.localSum L n| ≤ Deep.remainder L n +
      (n:ℝ)^Deep.exponent n * previous n := by
  have hn := h.shape.large
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨t,ht⟩ := h.numeric
  have hs : StructureAt n (scrap n) (cutoff n) (rounds n) :=
    fun _ a _ _ _ _ _ => Shape.dichotomy h.shape (Shape.geometry_of_numerics ht) a
  have hw := Deep.window_all h.large h.size h.depth
  have many := Deep.duplicate_bound (radius n) (fun d => (hw d).1) (fun d => (hw d).2)
    (fun d => radius_mem (NeZero.pos n) (mem_Icc.mp (mem_filter.mp d.property).1).1)
  have rare : missing (@Deep.read L n _) ≤ Majorant.noCore n (Near.K (heights n)) +
      Deep.omittedBound L n (Near.K (heights n)) (Deep.choiceM L n) := by
    simp only [Majorant.noCore, dif_neg (NeZero.ne n)]
    exact (Deep.missing_bound _).trans (Nat.add_le_add_left
      (Deep.omitted_le L n _ (Deep.choiceM L n) h.fits) _)
  have split := split_count hn (scrap n) (cutoff n) (rounds n) (heights n)
  rw [no_residual (m:=cutoff n) hn h.positive (rounds_ok n) hs,zero_add] at split
  have rare' := Nat.cast_le (α:=ℝ) |>.mpr (rare.trans (Nat.add_le_add_right split _))
  apply Deep.incidence.trans
  unfold Deep.remainder Deep.omitted Deep.exponent
  push_cast at rare'
  linarith

private theorem trivial_bound (m : ℕ) : a m ≤ (m+1)^m := by
  let encode (v : {v : Counts m // IsAtom v}) (i : Fin m) : Fin (m+1) :=
    ⟨v.val i,Nat.lt_succ_of_le (atom_entry_le v.property i)⟩
  have hi : Function.Injective encode := fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))
  have h := Nat.card_le_card_of_injective encode hi
  simpa only [Nat.card_fun,Nat.card_eq_fintype_card (α:=Fin _),Fintype.card_fin,a] using h

/-- At a small modulus a box suffices. At larger ones use the one-row bound. -/
def Check (C m : ℕ) : Prop :=
  (m+1)^m ≤ C ∨ (Ready 1 m ∧
    2 * (Deep.localSum 1 m + Deep.remainder 1 m) < (C:ℝ)*Z m)

def Prior (C n : ℕ) : Prop := ∀ m ≤ n/2, Check C m

private theorem descend {C L n : ℕ} (h : Ready L n)
    (ih : ∀ j ≤ n/2, actual j ≤ (C:ℝ)*Z j) :
    (n:ℝ)^Deep.exponent n * previous n ≤ C * (Z n / (n:ℝ)^4) := by
  obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup (range (n/2+1)) (by simp) a
  have hj' : j ≤ n/2 := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [previous,eq]
  apply (mul_le_mul_of_nonneg_left (ih j hj') (by positivity : 0≤(n:ℝ)^Deep.exponent n)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.shrink j hj').le (by positivity)

theorem envelope {C n : ℕ} (prior : Prior C n) :
    ∀ m ≤ n/2, actual m ≤ (C:ℝ)*Z m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    rcases prior m hm with h|⟨h,hb⟩
    · have hz : 1≤Z m := Real.one_le_exp (mul_nonneg c_pos.le (Real.sqrt_nonneg _))
      exact le_trans (show actual m ≤ C by unfold actual; exact_mod_cast (trivial_bound m).trans h)
        (le_mul_of_one_le_right (by positivity) hz)
    have hn := h.shape.large
    have hd := descend (C:=C) h (fun j hj => ih j (by omega) (by omega))
    have h2 : (2:ℝ)≤(m:ℝ)^4 := by
      have hr : (2:ℝ) ≤ m := by exact_mod_cast hn
      exact hr.trans (le_self_pow₀ (by linarith) (by decide))
    have half := hd.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (zpos m).le (by norm_num : (0:ℝ)<2) h2) (by positivity))
    linarith [finite_step h,le_abs_self (actual m-Deep.localSum 1 m)]

def radiusAt (C L n : ℕ) := Deep.remainder L n + (C:ℝ)*(Z n/(n:ℝ)^4)

theorem enclosure {C L n : ℕ} (h : Ready L n) (prior : Prior C n) :
    |actual n - Deep.localSum L n| ≤ radiusAt C L n :=
  (finite_step h).trans (add_le_add le_rfl (descend h (envelope prior)))

/-- A single integer works for all finite prefixes, without an oracle for a. -/
theorem uniform : ∃ C : ℕ, ∀ m, Check C m := by
  have hF := Deep.coarse.add ((Deep.remainder_rate 1).trans Deep.coarse_err)
  obtain ⟨B,hB,hb⟩ := isBigO_iff'.mp hF
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((ready 1).and hb)
  obtain ⟨D,hD⟩ := exists_nat_gt (2*B)
  refine ⟨max D ((N+1)^N),fun m => ?_⟩
  by_cases h : m<N
  · left
    apply le_trans _ (le_max_right _ _)
    exact (Nat.pow_le_pow_left (by omega : m+1 ≤ N+1) _).trans
      (Nat.pow_le_pow_right (by omega) h.le)
  obtain ⟨ha,hh⟩ := hN m (by omega)
  refine Or.inr ⟨ha,?_⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (zpos m)] at hh
  have hc : 2*B < (↑(max D ((N+1)^N)):ℝ) := hD.trans_le (by exact_mod_cast le_max_left _ _)
  linarith [mul_lt_mul_of_pos_right hc (zpos m),le_abs_self (Deep.localSum 1 m + Deep.remainder 1 m)]

end
end A002956.Certificate
