import A002956.CircleArcDefs

namespace A002956.CircleArc
open Real Finset
noncomputable section

def ch : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, u => u
  | k+2, u => 2*u*ch (k+1) u - ch k u

theorem ch_cos (n : ℕ) (a : ℝ) : ch n (cos a) = cos (n*a) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [ch]
  | one => simp [ch]
  | more k ih ih' =>
    rw [ch,ih,ih']
    push_cast
    have h := cos_add_cos (((k:ℝ)+2)*a) (k*a)
    rw [show (((k:ℝ)+2)*a+k*a)/2=(k+1)*a by ring,
      show (((k:ℝ)+2)*a-k*a)/2=a by ring] at h
    linarith

theorem ch_continuous (n : ℕ) : Continuous (ch n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_id
  | more k h h' => exact ((continuous_const.mul continuous_id).mul h').sub h

def amp (g : ℕ) (z : ℝ) : ℝ :=
  let u := √(max (1-z) (1/2))
  ch (g+2) u / u

theorem amp_continuous (g : ℕ) : Continuous (amp g) := by
  have hc : Continuous (fun z : ℝ => √(max (1-z) (1/2))) := by fun_prop
  exact ((ch_continuous _).comp hc).div hc (fun z => by
    dsimp
    exact (sqrt_pos.mpr (lt_max_of_lt_right (by norm_num : (0:ℝ)<1/2))).ne')

def coeff (g : ℕ) : ℕ → ℝ
  | 0 => 1
  | h+1 => coeff g h * ((2*h+1)^2-((g:ℝ)+2)^2) / ((2*h+1)*(2*h+2))

def cut (g : ℕ) (z : ℝ) := if z≤1/2 then amp g z else 0

end
end A002956.CircleArc
