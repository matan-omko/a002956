import A002956.Localization
import A002956.BadRecords

open Filter Asymptotics
namespace A002956
namespace Majorant
open Records LiftedParts
noncomputable section

/-- For a fixed defect the marking range can be chosen independently in each
term. Take the better of the elementary bound and the packet bound. -/
def partBound (g q b M : ℕ) : ℕ :=
  let raw := Nat.card (KernelCode g) * partitions g b * partitions g (q+b)
  if b=0 ∨ q≤b+2 then raw else
    min raw (Nat.card (KernelCode g) * partitions g b * partitions g (shiftedSize q b M) / (M+1)^(b/2+1))

theorem local_le {g q b : ℕ} (hg : 0<g) (room : 2*b<q) (M : ℕ) :
    localCount g b q ≤ partBound g q b M := by
  have crude := local_crude hg room
  unfold partBound
  dsimp only
  split
  · exact crude
  · next h =>
    exact le_min crude ((Nat.le_div_iff_mul_le (by positivity)).mpr
      (local_bound hg (by omega) room (by omega) M))

def omittedBound (n : ℕ) (K : ℕ → ℕ) (M : ℕ → ℕ → ℕ) : ℕ :=
  ∑ g ∈ n.divisors, (n/g).totient * ∑ b ∈ dropped K g, partBound g (n/g) b (M g b)

theorem omitted_le (n : ℕ) (K : ℕ → ℕ) (M : ℕ → ℕ → ℕ)
    (room : ∀ g ∈ n.divisors, ∀ b ∈ dropped K g, 2*b<n/g) :
    extraCount K n ≤ omittedBound n K M :=
  Finset.sum_le_sum fun g hg => Nat.mul_le_mul_left _ (Finset.sum_le_sum fun b hb =>
    local_le (Nat.pos_of_mem_divisors hg) (room g hg b hb) _)

def noCore (n : ℕ) (K : ℕ → ℕ) : ℕ :=
  if h : n=0 then 0 else
    letI : NeZero n := ⟨h⟩
    Nat.card {a : Atom n // ¬CoreFound K a}

/-- All three terms have finite definitions. Only the first quantifies over
arbitrary atoms. The other two contain just partitions and finite products. -/
def bound (n k : ℕ) (K : ℕ → ℕ) (M : ℕ → ℕ → ℕ) (x : ℕ → ℝ) : ℝ :=
  ((noCore n K + omittedBound n K M : ℕ) : ℝ) + duplicateBound n (4*k^2) (k^3) (k^2) x

structure Admissible (n k : ℕ) (K : ℕ → ℕ) (x : ℕ → ℝ) : Prop where
  kmin : 2≤k
  size : 100*k^5≤n
  room : ∀ g ∈ n.divisors, ∀ b ∈ dropped K g, 2*b<n/g
  radius : ∀ g : divisors n, 0<x g.val ∧ x g.val<1

theorem exceptional_bound {n k : ℕ} {K : ℕ → ℕ} {x : ℕ → ℝ}
    (h : Admissible n k K x) (M : ℕ → ℕ → ℕ) :
    exceptional n ≤ bound n k K M x := by
  have hk := h.kmin
  have hn : 0<n := lt_of_lt_of_le (by positivity) h.size
  letI : NeZero n := ⟨hn.ne'⟩
  simp only [exceptional,bound,noCore,dif_neg hn.ne']
  apply add_le_add _ (duplicate_bound_all hk h.size x h.radius)
  exact Nat.cast_le.mpr ((missing_bound K).trans
    (Nat.add_le_add_left (omitted_le n K M h.room) _))

theorem discrepancy_bound {n k : ℕ} {K : ℕ → ℕ} {x : ℕ → ℝ}
    (h : Admissible n k K x) (M : ℕ → ℕ → ℕ) :
    |actual n - total localRow n| ≤ bound n k K M x := by
  have hk := h.kmin
  have hn : 0<n := lt_of_lt_of_le (by positivity) h.size
  exact (discrepancy_le hn).trans (exceptional_bound h M)

theorem localization {k : ℕ → ℕ} {K : ℕ → ℕ → ℕ} {x : ℕ → ℕ → ℝ} {M : ℕ → ℕ → ℕ → ℕ}
    (ok : ∀ᶠ n in atTop, Admissible n (k n) (K n) (x n))
    (hb : (fun n => bound n (k n) (K n) (M n) (x n)) =O[atTop] remainderScale) :
    (fun n => actual n-total localRow n) =O[atTop] remainderScale := by
  apply IsBigO.trans _ hb
  apply isBigO_iff.mpr
  refine ⟨1,?_⟩
  filter_upwards [ok] with n hn
  rw [Real.norm_eq_abs,one_mul,Real.norm_eq_abs]
  exact (discrepancy_bound hn (M n)).trans (le_abs_self _)

theorem targets {k : ℕ → ℕ} {K : ℕ → ℕ → ℕ} {x : ℕ → ℕ → ℝ} {M : ℕ → ℕ → ℕ → ℕ}
    (ok : ∀ᶠ n in atTop, Admissible n (k n) (K n) (x n))
    (hb : (fun n => bound n (k n) (K n) (M n) (x n)) =O[atTop] remainderScale)
    (rowsBound : ∀ g ∈ rows, (fun n => localRow g n - rawRow g n) =O[atTop] remainderScale)
    (tails : ∀ g ∈ rows, tailRow g =O[atTop] remainderScale)
    (analytic : ColoredAsymptotics) : Target E ∧ Target F :=
  targets_of_estimates ⟨localization ok hb,
    fun g hg => row_bound_of_numerator g hg (rowsBound g hg) (tails g hg),
    weighted_replacement analytic⟩

end
end Majorant
end A002956
