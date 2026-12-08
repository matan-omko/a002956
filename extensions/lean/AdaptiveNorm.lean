import ScaledHeight
import EvenRounded

/-! Uniform stability of the actual arithmetic expansion at a moving depth.
The proof bypasses Lagrange coordinates. The row-sensitive Newton heights
keep each jet within scale m*h*u when g*h*u ≥ m. On the rounded mesh u=1,
giving amplification at most exp(14 m), including summation over g. -/

namespace A002956.EvenStep
open Finset Real
noncomputable section

variable {m g h i j n u : ℕ}

private theorem base_height (hg : 0 < g) (hh : m ≤ g*(h*u)) (hi : g+2*i ≤ m) :
    |(jet h (Deep.coeff g) 0 i : ℝ)| ≤ (2000:ℝ)^m * (m*(h*u):ℝ)^i := by
  have hmg : (m:ℝ) / g ≤ h*u := (div_le_iff₀ (by positivity : (0:ℝ)<g)).mpr
    (by rw [mul_comm]; exact_mod_cast hh)
  have hm : 0 < m := by omega
  have hcoeff : |(Deep.coeff g i : ℝ)| ≤ (2000:ℝ)^m * (m/g:ℝ)^i := by
    have e := Deep.scaled_height hg hi
    rw [show ((g:ℝ)/m)^i = ((m/g:ℝ)^i)⁻¹ by rw [←inv_pow, inv_div],← div_eq_mul_inv] at e
    exact (div_le_iff₀ (by positivity : (0:ℝ)<((m:ℝ)/g)^i)).mp e
  have hf : (i.factorial:ℝ) ≤ (m:ℝ)^i := by
    exact_mod_cast (Nat.factorial_le_pow i).trans (Nat.pow_le_pow_left (show i ≤ m by omega) i)
  rw [jet,Rat.cast_mul,Rat.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg i.factorial)]
  apply (mul_le_mul hf hcoeff (abs_nonneg _) (by positivity)).trans
  rw [mul_pow (m:ℝ) (h*u:ℝ), mul_left_comm ((m:ℝ)^i)]
  gcongr

theorem jet_height (hg : 0 < g) (hh : m ≤ g*(h*u)) (hi : g+2*(i+j) ≤ m) :
    |(jet h (Deep.coeff g) j i : ℝ)| ≤
      (2000:ℝ)^m * (m*(h*u):ℝ)^i * (2*m*(h*u):ℝ)^j := by
  induction j generalizing i with
  | zero => simpa using base_height hg hh hi
  | succ j ih =>
    have hp : 1 ≤ h*u := by by_contra! he; simp [show h*u=0 by omega] at hh; omega
    have him : (i:ℝ) ≤ (m:ℝ)*(h*u) := by
      exact_mod_cast (show i ≤ m by omega).trans (Nat.le_mul_of_pos_right m hp)
    have hjm : (j:ℝ)*h ≤ (m:ℝ)*(h*u) := by
      have hh' : h ≤ h*u := Nat.le_mul_of_pos_right h (Nat.pos_of_mul_pos_left hp)
      gcongr
      omega
      exact_mod_cast hh'
    have hsub : |(i:ℝ)-j*h| ≤ (m:ℝ)*(h*u) := abs_le.mpr
      ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i], by linarith [show (0:ℝ) ≤ j*h by positivity]⟩
    rw [jet]
    push_cast
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    apply (add_le_add (ih (i:=i+1) (by omega)) (mul_le_mul hsub (ih (i:=i) (by omega)) (abs_nonneg _)
      (by positivity))).trans_eq
    rw [pow_succ,pow_succ]
    ring

theorem node_diff_bound (j q : ℕ) (f : ℕ → ℝ) {D : ℝ}
    (hp : ∀ i ≤ j, |f (q+i*h)| ≤ D) :
    |((act (W h))^j) f q| ≤ (2/(h:ℝ))^j * D := by
  induction j generalizing q with
  | zero => simpa using hp 0 (by omega)
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,act_W,abs_div,abs_of_nonneg (Nat.cast_nonneg h : (0:ℝ) ≤ h)]
    have h1 := ih q (fun i hi => hp i (by omega))
    have h2 := ih (q+h) (fun i hi => by
      rw [show q+h+i*h = q+(i+1)*h by ring]
      exact hp (i+1) (by omega))
    apply (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h2 h1))
      (Nat.cast_nonneg h)).trans_eq
    rw [pow_succ]
    ring

private theorem cost (m : ℕ) : (2000:ℝ)^m ≤ exp (8*(m:ℝ)) := by
  have h : (2000:ℝ) ≤ exp 8 := by
    rw [show (8:ℝ) = ((8:ℕ):ℝ)*1 by norm_num, exp_nat_mul]
    exact (by norm_num : (2000:ℝ) ≤ (2.7:ℝ)^8).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 8)
  rw [mul_comm, exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) h _

theorem coeff_amplification (hg : 0 < g) (hh : m ≤ g*(h*u)) (hj : g+2*j ≤ m) :
    |(coeff h (Deep.coeff g) j : ℝ)| * (2/(h*u:ℝ))^j ≤ exp (12*(m:ℝ)) := by
  have hp : 0 < h*u := by by_contra! he; simp [show h*u=0 by omega] at hh; omega
  have hpu : (0:ℝ) < h*u := by exact_mod_cast hp
  have hb := jet_height (i:=0) (j:=j) hg hh (by omega)
  rw [pow_zero,mul_one] at hb
  rw [coeff,scaled,Rat.cast_div,Rat.cast_natCast,abs_div,abs_of_nonneg (Nat.cast_nonneg j.factorial : (0:ℝ) ≤ j.factorial)]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb
    (by positivity : (0:ℝ) ≤ j.factorial)) (by positivity : (0:ℝ) ≤ (2/(h*u:ℝ))^j)).trans
  calc
    _ = (2000:ℝ)^m * ((4*(m:ℝ))^j / j.factorial) := by
      rw [div_mul_eq_mul_div, mul_assoc,←mul_pow,
        show 2*(m:ℝ)*(h*u)*(2/(h*u))=4*m by rw [mul_assoc,mul_div_cancel₀ _ hpu.ne']; ring,mul_div_assoc]
    _ ≤ exp (8*(m:ℝ)) * exp (4*(m:ℝ)) :=
      mul_le_mul (cost m) (pow_div_factorial_le_exp _ (by positivity) _) (by positivity) (by positivity)
    _ = _ := by rw [←exp_add]; congr 1; ring

theorem stencil_norm (hg : 0 < g) (hg' : g ≤ m) (hh : m ≤ g*(h*u)) (f : ℕ → ℝ)
    (q : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hp : ∀ i, g+2*i ≤ m → |f (q+i*h)| ≤ D) :
    |act (stencil h (Deep.coeff g) ((m-g)/2)) f q| ≤ exp (13*(m:ℝ))*((u:ℝ)^(m/2)*D) := by
  rw [act_stencil]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ (exp (12*(m:ℝ))*((u:ℝ)^(m/2)*D)) ?_).trans
  · rw [card_range,nsmul_eq_mul]
    have hc : (((m-g)/2+1:ℕ):ℝ) ≤ exp (m:ℝ) := le_trans
      (by exact_mod_cast (show (m-g)/2+1 ≤ m+1 by omega)) (Real.add_one_le_exp _)
    apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq
    rw [←mul_assoc,←exp_add]
    congr 2
    ring
  · intro j hj
    rw [mem_range] at hj
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (node_diff_bound (h:=h) j q f (D:=D)
      (fun i hi => hp i (by omega))) (abs_nonneg _)).trans
    rw [←mul_assoc]
    have hu : 0 < u := by by_contra! he; simp [show u=0 by omega] at hh; omega
    have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
    have h1 := coeff_amplification (j:=j) hg hh (by omega)
    have h2 := pow_le_pow_right₀ hu' (show j ≤ m/2 by omega)
    rw [←mul_assoc]
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (by positivity) (by positivity)) hD)
    rw [mul_assoc _ ((2/(h*u:ℝ))^j),←mul_pow,show 2/(h*u:ℝ)*u=2/h by
      rw [←div_div,div_mul_cancel₀ _ (by positivity)]]

/-- No upper bound or parity restriction on the spacings is needed for stability. -/
theorem mesh_norm (hn : 0 < n) {t : ℕ → ℕ} (ht : ∀ g, 0 < g → g ≤ m → m ≤ g * (t g * u))
    {D : ℝ} (hD : 0 ≤ D) {P Q : ℕ → ℕ → ℝ}
    (hp : ∀ g, 0 < g → g ≤ m → g ∣ n → ∀ i, g+2*i ≤ m →
      |P g (n/g+i*t g)-Q g (n/g+i*t g)| ≤ D) :
    |series t m P n - series t m Q n| ≤ (n.totient:ℝ) * exp (14*(m:ℝ))*((u:ℝ)^(m/2)*D) := by
  rw [series,series,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ ((n.totient:ℝ) * (exp (13*(m:ℝ))*((u:ℝ)^(m/2)*D))) ?_).trans
  · rw [Nat.card_Icc, Nat.add_sub_cancel,nsmul_eq_mul]
    have hc : (m:ℝ) ≤ exp (m:ℝ) := by linarith [Real.add_one_le_exp (m:ℝ)]
    apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq
    rw [mul_left_comm, ←mul_assoc (exp _), ←exp_add, show (m:ℝ)+13*m=14*m by ring,mul_assoc]
  · intro g hgm
    obtain ⟨hg,hm⟩ := mem_Icc.mp hgm
    simp only [row,Deep.weight]
    by_cases hd : g ∣ n
    · rw [if_pos hd,if_pos hd,←mul_sub,abs_mul,abs_of_nonneg
        (Nat.cast_nonneg (n/g).totient : (0:ℝ) ≤ (n/g).totient)]
      have htot : ((n/g).totient:ℝ) ≤ n.totient := by
        exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hn)
          (Nat.totient_dvd_of_dvd (Nat.div_dvd_of_dvd hd))
      have hb := stencil_norm hg hm (ht g hg hm) (P g - Q g) (n/g) hD (hp g hg hm hd)
      rw [map_sub,Pi.sub_apply] at hb
      exact mul_le_mul htot hb (abs_nonneg _) (by positivity)
    · rw [if_neg hd,if_neg hd,sub_zero,abs_zero]
      positivity

/-- The distortion factor is one when all row mass spacings exceed m. -/
theorem series_norm (hn : 0 < n) {t : ℕ → ℕ} (ht : ∀ g, 0 < g → g ≤ m → m ≤ g * t g)
    {D : ℝ} (hD : 0 ≤ D) {P Q : ℕ → ℕ → ℝ}
    (hp : ∀ g, 0 < g → g ≤ m → g ∣ n → ∀ i, g+2*i ≤ m →
      |P g (n/g+i*t g)-Q g (n/g+i*t g)| ≤ D) :
    |series t m P n - series t m Q n| ≤ (n.totient:ℝ) * exp (14*(m:ℝ))*D := by
  simpa using mesh_norm (u:=1) hn (by simpa using ht) hD hp

/-- A fixed positive spacing incurs a loss of at most m to the floor(m/2). -/
theorem fixed_norm (hn : 0 < n) (hh : 0 < h)
    {D : ℝ} (hD : 0 ≤ D) {P Q : ℕ → ℕ → ℝ}
    (hp : ∀ g, 0 < g → g ≤ m → g ∣ n → ∀ i, g+2*i ≤ m →
      |P g (n/g+i*h)-Q g (n/g+i*h)| ≤ D) :
    |series (fun _ => h) m P n - series (fun _ => h) m Q n| ≤
      (n.totient:ℝ) * exp (14*(m:ℝ))*((m:ℝ)^(m/2)*D) :=
  mesh_norm hn (fun _ hg _ => (Nat.le_mul_of_pos_left m hh).trans
    (Nat.le_mul_of_pos_left _ hg)) hD hp

/-- Transfer a uniform bound on the actual rounded nodes, allowing variable m. -/
theorem rounded_series_norm (hn : 0 < n) {D : ℝ} (hD : 0 ≤ D) {P Q : ℕ → ℕ → ℝ}
    (hp : ∀ g, 0 < g → g ≤ m → g ∣ n → ∀ i, g+2*i ≤ m →
      |P g (n/g+i*rounded m g)-Q g (n/g+i*rounded m g)| ≤ D) :
    |series (rounded m) m P n - series (rounded m) m Q n| ≤
       (n.totient:ℝ) * exp (14*(m:ℝ))*D :=
  series_norm hn (fun _ hg _ => rounded_lower m hg) hD hp

/-- An exponentially small node error survives all row and divisor sums. -/
theorem rounded_savings (hn : 0 < n) {H B R ξ : ℝ} (hH : 0 ≤ H)
    (hR : (B+14)*m ≤ ξ*R/2) {P Q : ℕ → ℕ → ℝ}
    (hp : ∀ g, 0 < g → g ≤ m → g ∣ n → ∀ i, g+2*i ≤ m →
      |P g (n/g+i*rounded m g)-Q g (n/g+i*rounded m g)| ≤ H * exp (-ξ*R+B*m)) :
    |series (rounded m) m P n - series (rounded m) m Q n| ≤
       (n.totient:ℝ) * H * exp (-ξ*R/2) := by
  apply (rounded_series_norm hn (D := H * exp (-ξ*R+B*m)) (by positivity) hp).trans
  rw [mul_mul_mul_comm,←exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

/-- The logarithmic loss for a common positive spacing is explicit. -/
theorem fixed_savings (hn : 0 < n) (hm : 0 < m) (hh : 0 < h) {H B R ξ : ℝ} (hH : 0 ≤ H)
    (hR : (B+14)*m + m*log m/2 ≤ ξ*R/2) {P Q : ℕ → ℕ → ℝ}
    (hp : ∀ g, 0 < g → g ≤ m → g ∣ n → ∀ i, g+2*i ≤ m →
      |P g (n/g+i*h)-Q g (n/g+i*h)| ≤ H * exp (-ξ*R+B*m)) :
    |series (fun _ => h) m P n - series (fun _ => h) m Q n| ≤
       (n.totient:ℝ) * H * exp (-ξ*R/2) := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (2:ℝ)*((m/2:ℕ):ℝ) ≤ m := by exact_mod_cast (show 2*(m/2) ≤ m by omega)
  have h3 := mul_le_mul_of_nonneg_right h2 (log_nonneg h1)
  apply (fixed_norm hn hh (D := H * exp (-ξ*R+B*m)) (by positivity) hp).trans
  rw [show (m:ℝ)^(m/2) = exp (((m/2:ℕ):ℝ) * log m) by
    rw [exp_nat_mul,exp_log (by positivity)]]
  rw [mul_left_comm (exp _) H,mul_mul_mul_comm,←exp_add,←exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

end
end A002956.EvenStep
