import EvenRates
import A002956.PowerMain

namespace A002956.EvenStep
open Power Filter Topology Asymptotics Finset
noncomputable section

def source (b : Bool) (K : ℕ) : ℕ → ℕ → ℝ :=
  if b then Deep.elementary (K+1) else partitionPart

def approx (h : ℕ → ℕ) (b : Bool) (K : ℕ) := series h (K+1) (source b K)

def factorRow (g : ℕ) := Power.factor g * Leading.amplitude g

def term (h : ℕ → ℕ) (b : Bool) (g j : ℕ) :=
  factorRow g * ((EvenStep.coeff (h g) (Deep.coeff g) j:ℝ) * (Elementary.c * g / 2)^j +
    if b = true ∧ 0 < j then (Deep.coeff g 0:ℝ) * Watson.coefficient g j / Elementary.c^j else 0)

def profileCoeff (h : ℕ → ℕ) (b : Bool) (K g : ℕ) :=
  if (K+2-g)%2=0 then term h b g ((K+2-g)/2) else 0

def profile (h : ℕ → ℕ) (b : Bool) (K n : ℕ) :=
  ∑ g ∈ Icc 1 (K+2), profileCoeff h b K g * w g n

def ProfileLaw (h : ℕ → ℕ) (b : Bool) (K : ℕ) : Prop :=
    (fun n => normalized n - approx h b K n / Leading.main n -
      profile h b K n * x n^(K+1)) =O[atTop] (fun n => x n^(K+2))

/-- At an even cutoff and odd argument no divisor can enter the next diagonal. -/
theorem skip (h : ℕ → ℕ) (b : Bool) {K n : ℕ} (hk : Even K) (hn : Odd n) :
    approx h b K n = approx h b (K+1) n := by
  have ho (g : ℕ) (hd : g ∣ n) : ¬Even g := fun hg => (Nat.not_even_iff_odd.mpr hn) (hg.trans_dvd hd)
  have ht : ¬K+2 ∣ n := fun hd => ho _ hd (hk.add (by decide : Even 2))
  rw [approx,approx,series,series,
    ←Nat.Icc_insert_succ_right (show 1 ≤ K+1+1 by omega),sum_insert (by simp),
    show row h (K+1+1) (source b (K+1)) (K+1+1) n = 0 by
      simp only [row,Deep.weight,if_neg ht],zero_add]
  apply sum_congr rfl
  intro g hg
  by_cases hd : g ∣ n
  · have he := ho g hd
    have hu := (mem_Icc.mp hg).2
    rw [Nat.even_iff] at hk he
    have hj : (K+1+1-g)/2 = (K+1-g)/2 := by omega
    cases b <;> simp [row,source,Deep.elementary,hj]
  · simp [row,Deep.weight,hd]

end
end A002956.EvenStep
