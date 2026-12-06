import A002956.CoreParameters

namespace A002956.SieveRates
open Filter Asymptotics Finset Elementary Descent Euler LiftedParts Real
noncomputable section

/-- For large pairs we use a single marking parameter across all colors. -/
def marksFor (n : ℕ) := Sparse.cutoff (1/800000) n

def largeArg (q b M : ℕ) := if b=0 then q else shiftedSize q b M

theorem large_marker {g q b : ℕ} (spare : b+2<q) (M : ℕ) :
    Majorant.partBound g q b M * (M+1)^depth b ≤
      4^g * partitions g b * partitions g (largeArg q b M) := by
  have hk := Nat.mul_le_mul_right (partitions g (largeArg q b M))
    (Nat.mul_le_mul_right (partitions g b) (kernel_card g))
  apply le_trans _ hk
  by_cases hb : b=0
  · simp [Majorant.partBound,depth,largeArg,hb]
  simp only [Majorant.partBound,depth,largeArg,if_neg hb,if_neg
    (show ¬(b=0 ∨ q≤b+2) from not_or.mpr ⟨hb,not_le.mpr spare⟩)]
  exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)

structure LargeReady (n : ℕ) : Prop where
  base : Ready n
  room : 18*c*R n*(n:ℝ)^(1/800000:ℝ) ≤ √n
  absorb : log 4 + c + 1 ≤ (1/3200000:ℝ)*log n

theorem large_ready : ∀ᶠ n : ℕ in atTop, LargeReady n := by
  have ln : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ready,power_gap (by norm_num : (1/2-1/400000:ℝ)+1/800000<1/2) (18*c),
    ln.eventually (eventually_ge_atTop (3200000*(log 4+c+1)))] with n hr h hl
  have hn := hr.pos
  rw [rpow_add (by positivity),← sqrt_eq_rpow,← mul_assoc] at h
  exact ⟨hr,h,by linarith⟩

theorem small_tilt {n g b : ℕ} (h : LargeReady n) (hg : 0<g) (hb : b<6*heights n g) :
    6*(n:ℝ)^(1/800000:ℝ)*(b+1)*t n g ≤ 1 := by
  have hc := c_pos
  have hn := h.base.pos
  have hi : (g:ℝ)*((b:ℝ)+1) ≤ 6*R n := by
    have he : (g:ℝ)*((b:ℝ)+1) ≤ g*(6*(heights n g:ℝ)) := by
      exact_mod_cast Nat.mul_le_mul_left g (show b+1 ≤ 6*heights n g from hb)
    linarith [(height_range hg n).1]
  rw [t,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  apply le_trans _ h.room
  convert mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ)≤3*c*(n:ℝ)^(1/800000:ℝ))
    using 1 <;> ring

theorem tilt_saving {n g b : ℕ} (h : LargeReady n) (hg : 0<g) (hb : b<6*heights n g) :
    (1/800000:ℝ)*log n ≤ log (1+2/t n g) := by
  have hn := h.base.pos
  have ht := t_pos hn hg
  have hx := small_tilt h hg hb
  rw [← log_rpow (by positivity : (0:ℝ)<n)]
  apply log_le_log (by positivity)
  apply le_trans _ (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤1))
  rw [le_div_iff₀ ht]
  linarith [show 0≤(n:ℝ)^(1/800000:ℝ)*b*t n g by positivity]

theorem mark_saving {n : ℕ} (hn : 0<n) :
    (1/800000:ℝ)*log n ≤ log ((marksFor n:ℝ)+1) := by
  rw [← log_rpow (by positivity : (0:ℝ)<n)]
  exact log_le_log (by positivity) (Nat.lt_floor_add_one _).le

theorem large_arg_bound {n q b : ℕ} (hn : 0<n) :
    (largeArg q b (marksFor n):ℝ)-q ≤ 6*(n:ℝ)^(1/800000:ℝ)*(b+1)*b := by
  by_cases hb : b=0
  · simp [largeArg,hb]
  have hx := one_le_rpow (show (1:ℝ)≤n by exact_mod_cast hn) (by norm_num : (0:ℝ)≤1/800000)
  have hM : (marksFor n:ℝ) ≤ (n:ℝ)^(1/800000:ℝ) := Nat.floor_le (by positivity)
  have h1 : (1:ℝ)≤b := by exact_mod_cast (Nat.pos_of_ne_zero hb)
  have h2 : ((b/2:ℕ):ℝ)+1 ≤ b := by exact_mod_cast (show b/2+1 ≤ b by omega)
  rw [largeArg,if_neg hb,shiftedSize]
  push_cast
  have hm := mul_le_mul hM (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg b))
    (by positivity) (by positivity)
  have hh : (b:ℝ)+(b+1)*(b+1) ≤ 5*((b:ℝ)*b) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right hx (by positivity : 0≤(b:ℝ)*b)
  linarith [show 0≤(n:ℝ)^(1/800000:ℝ)*b by positivity]

theorem large_shift {n g b : ℕ} (h : LargeReady n) (hg : 0<g) (hb : b<6*heights n g)
    (q : ℕ) : ((largeArg q b (marksFor n):ℝ)-q)*t n g ≤ b := by
  have hn := h.base.pos
  apply (mul_le_mul_of_nonneg_right (large_arg_bound hn) (t_pos hn hg).le).trans
  simpa only [mul_right_comm _ (b:ℝ) (t n g),one_mul] using
    (mul_le_mul_of_nonneg_right (small_tilt h hg hb) (Nat.cast_nonneg b))

end
end A002956.SieveRates
