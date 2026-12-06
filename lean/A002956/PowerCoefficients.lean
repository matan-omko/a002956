import A002956.PowerPolynomial
import A002956.PowerLocal
import A002956.PowerPeriod
import A002956.PowerArithmetic
import A002956.DeepFirst
import A002956.DeepRecovery
import A002956.BandsArithmetic

namespace A002956.Power
open Finset
noncomputable section

def Local (a : ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0<g → ∀ d, Fit (localValue g d) (a g) d

theorem exists_local : ∃ a, Local a := by
  have h (g : ℕ) : ∃ b, 0<g → ∀ d, Fit (localValue g d) b d := by
    by_cases hg : 0<g
    · obtain ⟨b,hb⟩ := local_expansion hg
      exact ⟨b,fun _ => hb⟩
    · exact ⟨fun _ => 0,fun hp => (hg hp).elim⟩
  choose a ha using h
  exact ⟨a,ha⟩

/-- A common period of all possible contributors to order k.
Each active divisor has the same parity as k+1. -/
def period (k : ℕ) :=
  ((Icc 1 (k+1)).filter (fun g => (k+1-g)%2=0)).lcm (fun g => g*rad g)

theorem period_pos (k : ℕ) : 0 < period k := by
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨g,hg,he⟩ := Finset.lcm_eq_zero_iff.mp h
  have gp : 0<g := (mem_Icc.mp (mem_filter.mp hg).1).1
  exact (Nat.mul_pos gp (rad_pos g)).ne' he

theorem C_periodic (a : ℕ → ℕ → ℝ) (k : ℕ) :
    Function.Periodic (C a k) (period k) := by
  intro n
  apply sum_congr rfl
  intro g hg
  by_cases hp : (k+1-g)%2=0
  · have hd : g*rad g ∣ period k := Finset.dvd_lcm (f:=fun g => g*rad g)
      (mem_filter.mpr ⟨hg,hp⟩)
    rw [((w_periodic_iff (mem_Icc.mp hg).1).mpr hd) n]
  · simp only [weight,if_neg hp,zero_mul]

variable {a : ℕ → ℕ → ℝ}

theorem Local.diagonal (ha : Local a) (k : ℕ) :
    weight a k (k+1) = factor (k+1) * ((Deep.coeff (k+1) 0:ℝ)*Leading.amplitude (k+1)) := by
  simp only [weight,Nat.sub_self,Nat.zero_mod,if_true,Nat.zero_div,amplitude,pow_zero,mul_one]
  rw [local_constant (Nat.succ_pos k) (ha _ (Nat.succ_pos k))]

/-- The empty zero-sum-free vector gives every newly appearing divisor a
strictly positive coefficient. -/
theorem Local.diagonal_pos (ha : Local a) (k : ℕ) : 0 < weight a k (k+1) := by
  have gp := Nat.succ_pos k
  have hv : ZeroFree (0 : Counts (k+1)) := fun w hw _ =>
    le_antisymm hw (fun _ => Nat.zero_le _)
  haveI : Nonempty {v : Counts (k+1) // ZeroFree v} := ⟨⟨0,hv⟩⟩
  haveI : Finite {v : Counts (k+1) // ZeroFree v} := ProfileRow.kernel_finite gp
  have hc : 0 < Nat.card {v : Counts (k+1) // ZeroFree v} := Nat.card_pos
  have hcoeff : 0 < Deep.coeff (k+1) 0 := by
    rw [Deep.constant_coeff gp]
    positivity
  rw [ha.diagonal]
  unfold factor Leading.K Leading.amplitude Elementary.lead Elementary.H
  positivity

/-- No choice of lower-divisor coefficients can replace the new divisor
at order K. Testing the positive arguments of C suffices. -/
theorem Local.top_exclusion (ha : Local a) (K : ℕ) (b : ℕ → ℕ → ℝ)
    (hb : b (K+1) 0 = 0) : C a K ≠ C b K := by
  intro h
  have hz (n : ℕ) (_hn : 0<n) :
      (∑ g ∈ Icc 1 (K+1), (weight a K g - weight b K g)*w g n) = 0 := by
    simp only [sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun h n)
  have htop := independent (fun g => weight a K g - weight b K g) hz
    (show K+1 ∈ Icc 1 (K+1) from mem_Icc.mpr ⟨by omega,le_rfl⟩)
  have he : weight b K (K+1) = 0 := by
    simp [weight,amplitude,hb]
  simp only [he,sub_zero] at htop
  exact (ha.diagonal_pos K).ne' htop

theorem Local.nonconstant (ha : Local a) {k : ℕ} (hk : 0<k) (r : ℝ) :
    ¬ ∀ n : ℕ, 0<n → C a k n = r := by
  intro h
  let u (g : ℕ) := weight a k g - if g=1 then r else 0
  have hz (n : ℕ) (hn : 0<n) : (∑ g ∈ Icc 1 (k+1), u g * w g n) = 0 := by
    have h1 : 1 ∈ Icc 1 (k+1) := mem_Icc.mpr ⟨le_rfl,by omega⟩
    simp only [u,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',if_pos h1,w_one,mul_one]
    exact sub_eq_zero.mpr (h n hn)
  have he := independent u hz (show k+1 ∈ Icc 1 (k+1) from mem_Icc.mpr ⟨by omega,le_rfl⟩)
  simp only [u,if_neg (by omega : k+1≠1),sub_zero] at he
  exact (ha.diagonal_pos k).ne' he

theorem Local.C_zero (ha : Local a) (n : ℕ) : C a 0 n = 1 := by
  have he : Deep.coeff 1 0 = 1 := by
    rw [Deep.coeff_nine (by decide) (by decide)]
    norm_num [moments]
  have hp : 0<Leading.K := by unfold Leading.K; positivity
  rw [C,show Icc 1 (0+1) = ({1} : Finset ℕ) by decide,sum_singleton,w_one,mul_one,
    ha.diagonal 0]
  norm_num [factor,Leading.amplitude_one,he,hp.ne']

theorem Local.C_one (ha : Local a) {n : ℕ} (hn : 0<n) :
    C a 1 n = SecondOrder.oscillation n := by
  have he : (Deep.coeff 2 0:ℝ) = Leading.coeff 2 0 := by
    rw [Deep.coeff_nine (by decide) (by decide)]
    rfl
  have hc : weight a 1 2 = (32/3:ℝ)^(1/4:ℝ) := by
    rw [ha.diagonal 1,←Leading.second_constant]
    change factor 2 * ((Deep.coeff 2 0:ℝ)*Leading.amplitude 2) = _
    rw [factor,he,show colorOrder 2 + 1 = (5:ℝ)/4 by norm_num [colorOrder],Nat.cast_ofNat]
    ring
  have hz : weight a 1 1 = 0 := if_neg (by decide)
  rw [C,show Icc 1 (1+1) = ({1,2} : Finset ℕ) by decide,sum_insert (by decide),
    sum_singleton,hz,zero_mul,zero_add,hc,w_pos_arg _ hn,SecondOrder.oscillation]
  split <;> ring

end
end A002956.Power

namespace A002956.Power
open Finset
noncomputable section

/-- The actual least period uses exactly the nonzero weights. -/
def exactPeriod (a : ℕ → ℕ → ℝ) (k : ℕ) :=
  ((Icc 1 (k+1)).filter (fun g => weight a k g ≠ 0)).lcm (fun g => g*rad g)

theorem C_periodic_iff (a : ℕ → ℕ → ℝ) (k p : ℕ) :
    Function.Periodic (C a k) p ↔ exactPeriod a k ∣ p := by
  rw [exactPeriod,Finset.lcm_dvd_iff]
  simpa only [mem_filter,and_imp] using
    (periodic_sum_iff (Icc 1 (k+1)) (weight a k) (fun _ h => (mem_Icc.mp h).1) (p:=p))

theorem exactPeriod_dvd (a : ℕ → ℕ → ℝ) (k : ℕ) : exactPeriod a k ∣ period k :=
  (C_periodic_iff a k _).mp (C_periodic a k)

theorem exactPeriod_pos (a : ℕ → ℕ → ℝ) (k : ℕ) : 0 < exactPeriod a k :=
  Nat.pos_of_dvd_of_pos (exactPeriod_dvd a k) (period_pos k)

variable {a : ℕ → ℕ → ℝ}

theorem Local.dvd_period (ha : Local a) {k p : ℕ} (hp : Function.Periodic (C a k) p) :
    (k+1)*rad (k+1) ∣ p :=
  top_period (Nat.succ_pos k) (weight a k) (ha.diagonal_pos k).ne' hp

/-- For the whole expansion through order K, no test for vanishing weights
is needed. Every divisor up to K+1 enters on a positive diagonal. -/
theorem Local.common_period_iff (ha : Local a) (K p : ℕ) :
    (∀ k ≤ K, Function.Periodic (C a k) p) ↔
      (Icc 1 (K+1)).lcm (fun g => g*rad g) ∣ p := by
  rw [Finset.lcm_dvd_iff]
  constructor
  · intro h g hg
    obtain ⟨hl,hu⟩ := mem_Icc.mp hg
    obtain _|k := g
    · omega
    exact ha.dvd_period (h k (by omega))
  · intro h k hk
    apply (periodic_sum_iff (Icc 1 (k+1)) (weight a k) (fun _ hi => (mem_Icc.mp hi).1)).mpr
    intro g hg _
    exact h g (mem_Icc.mpr ⟨(mem_Icc.mp hg).1, (mem_Icc.mp hg).2.trans (by omega)⟩)

end
end A002956.Power
