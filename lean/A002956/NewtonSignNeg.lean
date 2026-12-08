import A002956.NewtonSignNegBase

namespace A002956.Cubic
open Finset Balance ProfileRow ProfileRow.LedgerEval
noncomputable section
open scoped Classical
variable {b m s : ℕ}

private theorem safe_cell (x : Pos b) {a : ℕ} (ha : a≤b) :
    safe (reach x) (cell b a) ↔ ¬reach x a 0 := by
  have h : safe (reach x) (0 : NegVec b) := fun u hu hn => (hn
    (le_antisymm hu (fun _ => Nat.zero_le _))).elim
  rw [cell,←zero_add (Pi.single _ _),safe_add h,bad_zero]
  simp [LedgerEval.wt,idx,ha,reach]

private theorem safe_duo (x : Pos b) (hb : b=3*m+2*s) {j : ℕ} (hj : j ∈ range (m/2+1)) :
    safe (reach x) (duo b m s j) ↔
      ¬reach x b 0 ∧ ¬reach x (3*j+s) 0 ∧ ¬reach x (3*(m-j)+s) 0 := by
  have h := mem_range.mp hj
  have ha : 3*j+s ≤ b := by omega
  have hc : 3*(m-j)+s ≤ b := by omega
  by_cases hs : safe (reach x) (cell b (3*j+s))
  · change safe (reach x) (cell b (3*j+s) + Pi.single (idx b (3*(m-j)+s)) 1) ↔ _
    rw [safe_add hs,cell,← zero_add (Pi.single _ _),
      bad_add,bad_zero,bad_zero]
    have hn := (safe_cell x ha).mp hs
    simp only [LedgerEval.wt,idx,min_eq_left ha,min_eq_left hc,
      show 3*(m-j)+s+(3*j+s)=b by omega]
    rw [not_or]
    exact ⟨fun h => ⟨h.2,hn,h.1⟩,fun h => ⟨h.2.2,h.1⟩⟩
  · exact iff_of_false
      (fun hv => hs (fun u hu => hv u (hu.trans le_self_add)))
      (fun h => hs ((safe_cell x ha).mpr h.2.1))

private theorem duo_inj (hb : b=3*m+2*s) :
    Set.InjOn (duo b m s) ↑(range (m/2+1)) := by
  intro i hi j hj e
  simp only [mem_coe,mem_range] at hi hj
  by_contra hn
  have ne (k : ℕ) (hk : k≤m) (hne : i≠k) : idx b (3*i+s) ≠ idx b (3*k+s) := by
    intro he
    have eq := congrArg (fun y : Slot 1 b => y.1.val) he
    simp only [idx,min_eq_left (show 3*i+s≤b by omega),min_eq_left (show 3*k+s≤b by omega)] at eq
    omega
  have he := congrFun e (idx b (3*i+s))
  simp only [duo,cell,Pi.add_apply,Pi.single_eq_same,
    Pi.single_eq_of_ne (ne j (by omega) hn),Pi.single_eq_of_ne (ne (m-j) (by omega) (by omega))] at he
  omega

private theorem cell_le (b a : ℕ) (i : Slot 1 b) : cell b a i ≤ 1 := by
  by_cases h : i=idx b a
  · subst i; rw [cell,Pi.single_eq_same]
  · rw [cell,Pi.single_eq_of_ne h]; norm_num

/-- Saturated multiples of three force the negative part to be a singleton
or an unordered pair of the same nonzero residue. The midpoint is counted once. -/
theorem ledger_count {b m s : ℕ} (x : Pos b) (hs : s = 1 ∨ s = 2) (hb : b = 3*m+2*s)
    (hc : ∀ i : Fin b, (i.val+1)%3=0 → (x i).val=b/(i.val+1)) :
    Nat.card {v : Ledger 1 b // Admissible (reach x) v} =
      (if ¬reach x b 0 then 1 else 0) +
      ∑ j ∈ range (m/2+1), if ¬reach x b 0 ∧ ¬reach x (3*j+s) 0 ∧
        ¬reach x (3*(m-j)+s) 0 then 1 else 0 := by
  let D := (range (m/2+1)).image (duo b m s)
  let C := insert (cell b b) D
  have hout : cell b b ∉ D := by
    intro h
    obtain ⟨j,_,he⟩ := mem_image.mp h
    have ht := congrArg (fun v : NegVec b => ∑ i, v i) he
    simp [duo,cell,sum_add_distrib] at ht
  have hcard : Nat.card {v : Ledger 1 b // Admissible (reach x) v} =
      (C.filter (safe (reach x))).card := by
    rw [Nat.card_eq_fintype_card,← card_univ]
    apply card_bij (fun v _ => unpack v.val)
    · intro v _
      obtain ⟨hv,hm⟩ := (valid_iff v.val).mp v.property
      exact mem_filter.mpr ⟨mem_insert.mpr ((neg_shape x hs hb hc _ hv hm).imp_right
        (fun h => mem_image.mpr h)),hv⟩
    · intro v _ w _ he
      exact Subtype.ext (funext fun i => Fin.ext (congrFun he i))
    · intro v hv
      obtain ⟨hmem,hv⟩ := mem_filter.mp hv
      have h : LedgerEval.mass v = b ∧ ∀ i, v i ≤ 1+b := by
        rcases mem_insert.mp hmem with rfl|h
        · exact ⟨cell_mass le_rfl,fun i => (cell_le b b i).trans (by omega)⟩
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        have := mem_range.mp hj
        rw [duo,mass_join,cell_mass (by omega),cell_mass (by omega)]
        refine ⟨by omega,fun i => ?_⟩
        exact (Nat.add_le_add (cell_le _ _ i) (cell_le _ _ i)).trans (by omega)
      let u : Ledger 1 b := fun i => ⟨v i,Nat.lt_succ_of_le (h.2 i)⟩
      exact ⟨⟨u,(valid_iff u).mpr ⟨hv,h.1⟩⟩,mem_univ _,rfl⟩
  rw [hcard,Finset.card_filter,show C = insert (cell b b) D from rfl,sum_insert hout,
    safe_cell x le_rfl]
  refine congrArg₂ (· + ·) ?_ ?_
  · split <;> simp_all only [if_true,if_false,not_true_eq_false,not_false_eq_true]
  unfold D
  rw [sum_image (duo_inj hb)]
  apply sum_congr rfl
  intro j hj
  simp only [safe_duo x hb hj]

end
end A002956.Cubic
