import A002956.FastExact

/-!
# Comparing invocation counts

`scan` is the invocation count for the original `DeepExact.walk`.
Its weight and maximum arguments can be dropped as they play no role
in the branches taken. The scan has at least one unary node for every
leaf, since label zero is always blocked. The legal-label traversal
eliminates all unary nodes.
-/

namespace A002956.FastExact
open KernelCount (Tail)

def scan (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | _+1, 0, _ => 1
  | k+1, r+1, B =>
    1 + scan n k r B +
      if B.testBit r then 0 else scan n k (r+1) (DeepExact.step n r B)

def scanInvocations (n : ℕ) := scan n (2*n) n 1

variable {n : ℕ}

theorem scan_lower (hn : 0<n) (k r : ℕ) (v : Counts n) (B : ℕ)
    (hr : r≤n) (hv : ZeroFree v) (hb : DeepExact.Mask v B)
    (fuel : n+r≤k+∑ j, v j) :
    3 * Nat.card (Tail v r) ≤ scan n k r B + 1 + (if r=0 then 1 else 0) := by
  induction k generalizing r v B with
  | zero =>
    have hl := DeepPointed.length_lt hn hv
    omega
  | succ k ih =>
    cases r with
    | zero => simp [scan,KernelCount.empty v hv]
    | succ r =>
      let i : Fin n := ⟨r,hr⟩
      have hs := ih r v B (by omega) hv hb (by omega)
      have he : Nat.card (Tail v (r+1)) =
          Nat.card (Tail v r) + Nat.card (Tail (v+oneCopy i) (r+1)) :=
        KernelCount.recursive v i
      rw [scan,he,if_neg (Nat.succ_ne_zero r)]
      by_cases ht : B.testBit r = true
      · rw [if_pos ht,KernelCount.no_branch hv i ((hb r).mp ht).2]
        split at hs <;> omega
      · have hr0 : r ≠ 0 := by
          intro e
          exact ht ((hb r).mpr ⟨hr,0,fun _ => Nat.zero_le _,by simp [weight,e]⟩)
        have hv' : ZeroFree (v+oneCopy i) := (zeroFree_insert hv i).mpr
          (fun h => ht ((hb r).mpr ⟨hr,h⟩))
        have hu := ih (r+1) (v+oneCopy i) (DeepExact.step n r B)
          hr hv' (DeepExact.mask_step hb i) (by rw [DeepExact.length_insert]; omega)
        rw [if_neg ht]
        rw [if_neg hr0] at hs
        rw [if_neg (Nat.succ_ne_zero r)] at hu
        omega

theorem scanInvocations_lower (hn : 0<n) :
    3 * Nat.card {v : Counts n // ZeroFree v} ≤ scanInvocations n + 1 := by
  have hv : ZeroFree (0 : Counts n) := fun w hw _ =>
    le_antisymm hw (fun _ => Nat.zero_le _)
  have h := scan_lower hn (2*n) n 0 1 le_rfl hv (DeepExact.initial_mask hn) (by simp; omega)
  have eq : Tail (0 : Counts n) n = {v : Counts n // ZeroFree v} := by
    unfold Tail
    congr 1
    funext w
    simp [show ∀ i : Fin n, ¬(n ≤ i.val) from fun i => not_le.mpr i.isLt]
  simpa only [eq,if_neg hn.ne',add_zero,scanInvocations] using h

/-- At least one third of the original calls are eliminated, for every n > 0. -/
theorem fewer_calls (hn : 0<n) : 3 * invocations n < 2 * scanInvocations n := by
  have ha := invocations_eq hn
  have hb := scanInvocations_lower hn
  omega

end A002956.FastExact
