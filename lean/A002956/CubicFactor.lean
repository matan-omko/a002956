import A002956.CubicBand
import A002956.NewtonSignWeight

namespace A002956.Cubic
open Finset
open scoped Classical
noncomputable section
variable {R : Type*} [CommRing R] {b s t d : ℕ}

def keep (s t d : ℕ) (i : Fin b) (k : ℕ) : Prop :=
  ((i.val+1)%3=3-s ∨ ((i.val+1)%3=s ∧ i.val+1≤3*t+s)) →
    k = if i.val+1=d then 1 else 0

theorem split_band (z : R) (b s t d : ℕ) :
    (∑ x : Pos b, if band s t d x then ∏ i, wt z i (x i).val else 0) =
    ∏ i : Fin b, ∑ k : Fin (b/(i.val+1)+1), if keep s t d i k.val then wt z i k.val else 0 := by
  rw [Fintype.prod_sum (fun i : Fin b => fun k : Fin (b/(i.val+1)+1) =>
    if keep s t d i k.val then wt z i k.val else 0)]
  apply sum_congr rfl
  intro x _
  by_cases h : band s t d x
  · rw [if_pos h]
    exact prod_congr rfl fun i _ => (if_pos (show keep s t d i (x i).val from h i)).symm
  rw [if_neg h]
  change ¬∀ i, keep s t d i (x i).val at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

private theorem residue_pow (z : R) (hz : z^3=1) (i : ℕ) : z^i = z^(i%3) := by
  calc
    z^i = z^(i%3+3*(i/3)) := congrArg (z^·) (Nat.mod_add_div i 3).symm
    _ = _ := by rw [pow_add,pow_mul,hz,one_pow,mul_one]

theorem select_wt (z : R) (hz : z^3=1) (_hs : s=1 ∨ s=2)
    (hd : d=0 ∨ (d%3=s ∧ d≤3*t+s ∧ 2*d≤b)) (i : Fin b) :
    (∑ k : Fin (b/(i.val+1)+1), if keep s t d i k.val then wt z i k.val else 0) =
      (if (i.val+1)%3=3-s then 1-z^(3-s) else 1) *
      (if (i.val+1)%3=s ∧ i.val+1≤3*t+s then 1-z^s else 1) *
      (if i.val+1=d then z^d else 1) := by
  by_cases h : (i.val+1)%3=3-s ∨ ((i.val+1)%3=s ∧ i.val+1≤3*t+s)
  · let k := if i.val+1=d then 1 else 0
    have he : k < b/(i.val+1) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < i.val+1)).mpr
      unfold k
      split <;> omega
    let u : Fin (b/(i.val+1)+1) := ⟨k,by omega⟩
    rw [sum_eq_single u]
    · rw [if_pos (show keep s t d i u.val from fun _ => rfl),wt,if_pos he]
      change z^((i.val+1)*k) * (1-z^(i.val+1)) = _
      rw [residue_pow z hz (i.val+1)]
      unfold k
      split_ifs <;> first | omega | (simp_all only [mul_zero,zero_mul,mul_one,pow_zero,one_mul,mul_comm])
    · intro j _ hj
      exact if_neg (fun hu => hj (Fin.ext (hu h)))
    · simp
  · have hn : i.val+1 ≠ d := by omega
    simp only [keep, h, false_implies, if_true, if_neg (not_or.mp h).1,
      if_neg (not_or.mp h).2, if_neg hn, mul_one]
    exact wt_sum z i

end
end A002956.Cubic
