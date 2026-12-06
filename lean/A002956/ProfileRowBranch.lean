import A002956.ProfileRowTable

namespace A002956.ProfileRow
open Transfer
variable {g b : ℕ}

theorem combine_congr (j a : ℕ) {p q : ℕ → List ℤ}
    (h : ∀ k ≤ a, p k = q k) : combine j p a = combine j q a := by
  induction a with
  | zero => exact h 0 le_rfl
  | succ a ih =>
    rw [combine,combine,ih (fun k hk => h k (by omega)),h a (by omega),h (a+1) le_rfl]

/-- Break the proof of a large closed row computation into independently
checked subtrees. -/
theorem certify_branch (i : Fin b × Fin g) (L : List (Fin b × Fin g))
    (X : ℕ → ℕ → Bool) (cap : ℕ) (ps : List (List ℤ)) (dst : List ℤ)
    (hw : b/(i.1.val+1)=cap)
    (hn : ¬(0<b ∧ fullBool g b X = true))
    (hd : combine (i.1.val+1) (fun k => ps[k]?.getD []) cap = dst)
    (ha : ∀ k ≤ cap, rowRun g b L ((stepBool g b (i.1.val+1) i.2.val)^[k] X) =
      ps[k]?.getD []) : rowRun g b (i::L) X = dst := by
  rw [rowRun,if_neg hn,hw,chain_spec]
  exact (combine_congr _ _ ha).trans hd

end A002956.ProfileRow
