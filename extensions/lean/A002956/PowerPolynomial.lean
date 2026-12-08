import A002956.PowerPeriod
import A002956.PowerLocal

namespace A002956.Power
open Finset
noncomputable section

def x (n : ℕ) : ℝ := 1 / (n:ℝ)^(1/4:ℝ)

theorem x_pow (n L : ℕ) : x n ^ L = 1 / (n:ℝ)^((L:ℝ)/4) := by
  rw [x,div_pow,one_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg n),
    show (1:ℝ)/4*L=(L:ℝ)/4 by ring]

def factor (g : ℕ) := (g:ℝ)^(colorOrder g+1) / Leading.K

def amplitude (a : ℕ → ℕ → ℝ) (g j : ℕ) :=
  factor g * a g j * (Real.sqrt g)^j

def weight (a : ℕ → ℕ → ℝ) (k g : ℕ) :=
  if (k+1-g)%2=0 then amplitude a g ((k+1-g)/2) else 0

def C (a : ℕ → ℕ → ℝ) (k n : ℕ) :=
  ∑ g ∈ Icc 1 (k+1), weight a k g * w g n

def trunc (c : ℕ → ℕ → ℝ) (K n : ℕ) :=
  ∑ k ∈ range (K+1), c k n * x n ^ k

def piece (a : ℕ → ℕ → ℝ) (K g n : ℕ) :=
  ∑ j ∈ range ((K+1-g)/2+1), amplitude a g j * w g n * x n^(g-1+2*j)

def normalized (n : ℕ) := actual n / Leading.main n

end
end A002956.Power

namespace A002956.Power
open Finset
noncomputable section

/-- Reindex the quarter-power expansion by color. For fixed g, the
admissible exponents k are exactly g−1+2j up to the cutoff K. -/
theorem reindex (a : ℕ → ℕ → ℝ) (K n : ℕ) :
    trunc (C a) K n = ∑ g ∈ Icc 1 (K+1), piece a K g n := by
  let P (k g : ℕ) := g≤k+1 ∧ (k+1-g)%2=0
  let v (k g : ℕ) := amplitude a g ((k+1-g)/2) * w g n * x n ^ k
  have pad (k : ℕ) (hk : k∈range (K+1)) :
      C a k n * x n ^ k =
        ∑ g∈Icc 1 (K+1), if P k g then v k g else 0 := by
    rw [C,sum_mul]
    have h := mem_range.mp hk
    calc
      _ = ∑ g∈Icc 1 (k+1), if P k g then v k g else 0 := by
        apply sum_congr rfl
        intro g hg
        simp only [P,v,weight,(mem_Icc.mp hg).2,true_and,ite_mul,zero_mul]
      _ = _ := by
        apply sum_subset
        · intro g hg
          obtain ⟨h1,h2⟩ := mem_Icc.mp hg
          exact mem_Icc.mpr ⟨h1,by omega⟩
        · intro g hg hh
          exact if_neg (fun hp => hh (mem_Icc.mpr ⟨(mem_Icc.mp hg).1,hp.1⟩))
  rw [trunc,sum_congr rfl pad,sum_comm]
  apply sum_congr rfl
  intro g hg
  obtain ⟨gp,gk⟩ := mem_Icc.mp hg
  rw [←sum_filter,piece]
  symm
  refine sum_bij (fun j _ => g-1+2*j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_range] at hj
    rw [mem_filter,mem_range]
    dsimp only [P]
    omega
  · intro i _ j _ he
    dsimp only at he
    omega
  · intro k hk
    rw [mem_filter,mem_range] at hk
    unfold P at hk
    exact ⟨(k+1-g)/2,mem_range.mpr (by omega),by dsimp only; omega⟩
  · intro j _
    unfold v
    rw [show (g-1+2*j+1-g)/2=j by omega]

end
end A002956.Power
