import SmallMesh

namespace A002956.Power.Gevrey
open EvenStep Elementary Real Finset Filter Asymptotics

/-- Uniform elementary Taylor estimate in the entire range 0 < gh ≤ 3m. -/
theorem wide_tail {a : ℕ → ℕ → ℝ} (ha : Local a) {g q m d h : ℕ}
    (hg : 0 < g) (hd : g + 2*d ≤ m) (hq : g ≤ q)
    (hp : 0 < h) (hh : g*h ≤ 3*m) (hx : 2*(1/Real.sqrt q) ≤ radius g m) :
    |meshLocal g d h q - ∑ i ∈ range (d+1), a g i * (1/Real.sqrt q)^i| ≤
      2 * (exp (13*(m:ℝ)) * (|lead g| * 18^m)) * ((1/Real.sqrt q) / radius g m)^(d+1) := by
  have mp : 0 < m := by omega
  have hb : ∀ z : ℂ, ‖z‖ ≤ radius g m →
      ‖meshGerm g d h z‖ ≤ exp (13*(m:ℝ)) * (|lead g| * 18^m) := by
    rcases le_total m (g*h) with hl | hl
    · exact mesh_bound hg hd hl hh
    · exact small_mesh_bound hg hd hp hl
  have hr : 0 < radius g m := by unfold radius; positivity
  let M := exp (13*(m:ℝ)) * (|lead g| * 18^m)
  obtain ⟨b,_,ht⟩ := complexGermTail hr (show 0 ≤ M by unfold M; positivity)
    (mesh_diff hg hd hh) hb d
  have hfit : Fit (meshLocal g d h) b d := by
    refine isBigO_iff.mpr ⟨2*M / (radius g m)^(d+1), ?_⟩
    filter_upwards [eventually_ge_atTop g, parameter_limit.eventually (eventually_lt_nhds
      (show 0<radius g m/2 by linarith))] with n hn he
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity),←mesh_eq hg hn]
    refine (ht _ (by positivity) (by linarith)).trans_eq ?_
    rw [div_pow]
    ring
  have eq : ∑ i ∈ range (d+1), a g i * (1/Real.sqrt q)^i =
      ∑ i ∈ range (d+1), b i * (1/Real.sqrt q)^i := by
    refine sum_congr rfl fun i hi => ?_
    rw [(mesh_fit ha hg d hp).unique hfit (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [eq,←mesh_eq hg hq]
  exact ht _ (by positivity) hx

theorem wide_band {a : ℕ → ℕ → ℝ} (ha : Local a) {m g q h B : ℕ}
    (hg : 0 < g) (hm : g ≤ m) (hq : g ≤ q) (hp : 0 < h) (hB : 0 < B)
    (hh : g*h ≤ 3*(B*m)) (hx : 2*(1/Real.sqrt q) ≤ radius g (B*m)) :
    |meshLocal g ((m-g)/2) h q -
      ∑ i ∈ range ((m-g)/2+1), a g i * (1/Real.sqrt q)^i| ≤
      2 * (|lead g| * ((exp 13 * 18)^B * (B:ℝ))^m) *
        ((1/Real.sqrt q) / radius g m)^((m-g)/2+1) := by
  have hL : m ≤ B*m := Nat.le_mul_of_pos_left m hB
  have he : (1/Real.sqrt q) / radius g (B*m) =
      (B:ℝ)*((1/Real.sqrt q) / radius g m) := by
    rw [radius,radius,Nat.cast_mul,div_div_eq_mul_div,div_div_eq_mul_div]
    ring
  have hb := wide_tail (d:=(m-g)/2) ha hg (by omega : g+2*((m-g)/2) ≤ B*m) hq hp hh hx
  rw [he,mul_pow (B:ℝ),show exp (13*((B*m:ℕ):ℝ)) * (|lead g| * 18^(B*m)) =
      |lead g| * ((exp 13 * 18)^B)^m by
    rw [← pow_mul,mul_pow,←exp_nat_mul,mul_comm ((B*m:ℕ):ℝ) 13,mul_left_comm]] at hb
  apply hb.trans
  rw [mul_pow _ (B:ℝ),←mul_assoc (2*_),(mul_assoc (2:ℝ) _ ((B:ℝ)^_)),mul_assoc |lead g|]
  have h1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hr : 0 < radius g m := by have : 0 < m := by omega
                                 unfold radius
                                 positivity
  have hpow := pow_le_pow_right₀ h1 (show (m-g)/2+1 ≤ m by omega)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)) (by positivity)) (by positivity)

end A002956.Power.Gevrey
