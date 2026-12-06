import A002956.Descent
import A002956.MainTerm

namespace A002956.Descent
open Records Near Finset LiftedParts
noncomputable section

def previous (n : ℕ) := (range (n/2+1)).sup a
def cost (m d : ℕ) := 3*(d*d*m*(2*d)+1)+3

/-- Only quotients large enough to leave nonzero weights in the short
interval survive in this count. -/
def wide (n S m d : ℕ) : ℕ :=
  if h : n=0 then 0 else
    letI : NeZero n := ⟨h⟩
    ∑ g∈n.divisors, if m≤d*(n/g) then
      (n/g).totient * Nat.card (Hard n S m d (n/g)) else 0

theorem hard_bound {n : ℕ} (hn : 1<n) (S m d : ℕ) :
    hardCount n S m d ≤ wide n S m d + n^(cost m d)*previous n := by
  classical
  letI : NeZero n := ⟨by omega⟩
  let t := 3*(d*d*m*(2*d)+1)
  let Z := n * (previous n * n * n^t)
  have hZ : n.divisors.card * Z ≤ n^(cost m d)*previous n := by
    apply (Nat.mul_le_mul_right Z (Nat.card_divisors_le_self n)).trans_eq
    change n*(n*(previous n*n*n^t)) = n^(t+3)*previous n
    rw [pow_add]; ring
  simp only [hardCount,wide,dif_neg (NeZero.ne n)]
  apply le_trans _ (Nat.add_le_add_left hZ _)
  rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro g hg
  split
  · exact Nat.le_add_right _ _
  · next short =>
    rw [zero_add]
    have hd := Nat.dvd_of_mem_divisors hg
    have hm := Nat.mul_div_cancel' hd
    have hq : 0<n/g := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (Nat.pos_of_mem_divisors hg)
    by_cases big : 1<n/g
    · have half : g≤n/2 := (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
        ((Nat.mul_le_mul_left _ big).trans_eq hm)
      have hmax : a g ≤ previous n := le_sup (mem_range.mpr (by omega : g<n/2+1))
      have hb := hard_small hm.symm hn (Nat.pos_of_mem_divisors hg) hq (lt_of_not_ge short) S
      exact Nat.mul_le_mul ((Nat.totient_le _).trans (Nat.div_le_self _ _))
        (hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hmax (by omega))))
    · haveI : IsEmpty (Hard n S m d (n/g)) := ⟨fun b => big b.property.1⟩
      simp

def baseBound (n k S m d : ℕ) (H : ℕ → ℕ) (M : ℕ → ℕ → ℕ) (x : ℕ → ℝ) : ℝ :=
  ((wide n S m d + failCount n S H + Majorant.omittedBound n (K H) M:ℕ):ℝ) +
    duplicateBound n (4*k^2) (k^3) (k^2) x

theorem recursive_bound {n k S m d : ℕ} {H : ℕ → ℕ} {M : ℕ → ℕ → ℕ} {x : ℕ → ℝ}
    (hn : 1<n) (hm : 0<m) (hd : n<2^d) (ok : Majorant.Admissible n k (K H) x) :
    |actual n-total localRow n| ≤ baseBound n k S m d H M x + (n:ℝ)^cost m d*previous n := by
  apply (Majorant.discrepancy_bound ok M).trans
  have h : Majorant.noCore n (K H) ≤ wide n S m d + n^(cost m d)*previous n + failCount n S H :=
    (noCore_bound hn hm hd S H).trans (Nat.add_le_add_right (hard_bound hn S m d) _)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr h
  unfold Majorant.bound baseBound
  push_cast at hc ⊢
  linarith

end
end A002956.Descent
