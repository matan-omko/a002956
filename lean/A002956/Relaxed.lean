import A002956.LiftedParts

namespace A002956.Balance
open LiftedParts Records Finset
noncomputable section
variable {n g q b : ℕ}

/-- Remove the final congruence while retaining every signed-zero test. -/
structure Eligible (q b : ℕ) (v : Counts n) : Prop where
  total : signedTotal q v = q
  negative : negativeMass q v = b
  safe : ∀ w : Counts n, w ≤ v → w ≠ 0 → n ∣ weight w → signedTotal q w ≠ 0

abbrev Pool (g b q : ℕ) := {v : Counts (g*q) // Eligible q b v}
def freeCount (g b q : ℕ) := Nat.card (Pool g b q)

theorem eligible_iff {v : Counts (g*q)} (room : b<q) :
    Eligible q b v ∧ g*q ∣ weight v ↔
    IsAtom v ∧ signedTotal q v=q ∧ negativeMass q v=b := by
  have zero (ht : signedTotal q v=q) : v≠0 := by
    intro e
    simp [signedTotal,e] at ht
    omega
  have test (ht : signedTotal q v=q) (hb : negativeMass q v=b) (h : g*q∣weight v) :=
    local_atom_iff (dvd_mul_left q g) (by omega) (zero ht) h ht (by omega)
  constructor
  · rintro ⟨a,h⟩
    exact ⟨(test a.total a.negative h).mpr a.safe,a.total,a.negative⟩
  · rintro ⟨a,ht,hb⟩
    exact ⟨⟨ht,hb,(test ht hb a.2.1).mp a⟩,a.2.1⟩

theorem local_card (g : ℕ) (room : b<q) :
    localCount g b q = Nat.card {v : Pool g b q // g*q ∣ weight v.val} := by
  let f (a : Local (g*q) q b) : {v : Pool g b q // g*q ∣ weight v.val} :=
    let h := (eligible_iff room).mpr ⟨a.val.property,a.property⟩
    ⟨⟨a.val.val,h.1⟩,h.2⟩
  let k (v : {v : Pool g b q // g*q ∣ weight v.val}) : Local (g*q) q b :=
    let h := (eligible_iff room).mp ⟨v.val.property,v.property⟩
    ⟨⟨v.val.val,h.1⟩,h.2⟩
  exact Nat.card_congr (show Local (g*q) q b ≃ _ from ⟨f,k,fun _ => rfl,fun _ => rfl⟩)

theorem pmass {v : Counts n} (h : Eligible q b v) :
    Packets.mass (size q) (positive q v) = q+b := by
  have e : ((Packets.mass (size q) (positive q v)):ℤ) =
      signedTotal q v + negativeMass q v := by
    unfold Packets.mass signedTotal negativeMass
    rw [Nat.cast_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hp : 0 < rep q i.val
    · simp [positive,hp,pos_size i hp,max_eq_left (neg_nonpos.mpr hp.le)]
    · simp [positive,hp,max_eq_right (neg_nonneg.mpr (le_of_not_gt hp)),neg_mul]
  rw [h.total,h.negative] at e
  exact_mod_cast e

theorem low_test {v w : Counts n} (hb : negativeMass q v=b) (sub : w≤v)
    (hz : signedTotal q w=0) (i : Fin n) (big : (b:ℤ)<rep q i.val) : w i=0 := by
  by_contra h
  let y := w-Pi.single i 1
  have e : y+Pi.single i 1=w := by
    funext j
    apply Nat.sub_add_cancel
    change (Pi.single i 1 : Counts n) j ≤ w j
    by_cases hj : j=i
    · subst j; simpa using Nat.pos_of_ne_zero h
    · simp [Pi.single_eq_of_ne hj]
  have hy := negMass_bound (q:=q) (show y≤v from fun j => (Nat.sub_le _ _).trans (sub j))
  have hs : signedTotal q (Pi.single i 1)=rep q i.val := by
    simp [signedTotal,Pi.single_apply,mul_ite,sum_ite_eq']
  rw [← e,signed_add,hs] at hz
  omega

theorem low_copy {v : Counts (g*q)} (hg : 0<g) (hq : 0<q) (h : Eligible q b v)
    (i : Fin (g*q)) (hi : rep q i.val≤0) (hn : v i≠0) :
    -(b:ℤ)≤rep q i.val ∧ v i < g+b+1 := by
  by_cases z : rep q i.val=0
  · have hm : i.val%q=0 := by
      rw [rep_eq_centered] at z
      have := Nat.mod_lt i.val hq
      split at z <;> omega
    have hlt : v i<g := by
      by_contra! he
      have le : Pi.single i g ≤ v := by
        intro j
        by_cases hj : j=i
        · subst j; simpa
        · simp [Pi.single_eq_of_ne hj]
      have nz : (Pi.single i g : Counts (g*q))≠0 := by
        intro hh
        have := congrFun hh i
        simp [hg.ne'] at this
      apply h.safe _ le nz
      · rw [weight_single,mul_comm i.val]
        exact Nat.mul_dvd_mul_left g (Nat.dvd_of_mod_eq_zero hm)
      · simp [signedTotal,Pi.single_apply,mul_ite,sum_ite_eq',z]
    omega
  have hs := (single_le_sum (s:=univ) (f:=fun j : Fin (g*q) =>
    max 0 (-rep q j.val)*(v j:ℤ)) (fun _ _ => mul_nonneg (le_max_left _ _) (by positivity))
    (mem_univ i)).trans_eq h.negative
  rw [max_eq_right (by omega : 0≤ -rep q i.val)] at hs
  have h1 : (1:ℤ)≤v i := by omega
  have h2 : (1:ℤ)≤ -rep q i.val := by omega
  have := mul_le_mul_of_nonneg_left h1 (by omega : 0≤ -rep q i.val)
  have := mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℤ)≤v i)
  constructor <;> nlinarith

abbrev Ledger (g b : ℕ) := Fin (b+1) × Fin g → Fin (g+b+1)
def ledger (hg : 0<g) (hq : 0<q) (v : Pool g b q) : Ledger g b :=
  fun p =>
    if h : ∃ i : Fin (g*q), rep q i.val = -(p.1.val:ℤ) ∧ i.val/q = p.2.val ∧ v.val i≠0 then
      ⟨v.val h.choose,(low_copy hg hq v.property h.choose
        (by rw [h.choose_spec.1]; omega) h.choose_spec.2.2).2⟩
    else 0

theorem read_ledger (hg : 0<g) (hq : 0<q) (v : Pool g b q) (i : Fin (g*q))
    (hi : rep q i.val≤0) (hl : -(b:ℤ)≤rep q i.val) :
    ((ledger hg hq v (⟨(-rep q i.val).toNat,by omega⟩,
      ⟨i.val/q,(Nat.div_lt_iff_lt_mul hq).mpr i.isLt⟩)).val) = v.val i := by
  unfold ledger
  dsimp only
  split
  · next h =>
    have he : rep q h.choose.val=rep q i.val := by rw [h.choose_spec.1]; omega
    have em : h.choose.val%q=i.val%q := by
      rw [← ZMod.natCast_eq_natCast_iff',← rep_mod,← rep_mod,he]
    have et : h.choose.val/q=i.val/q := h.choose_spec.2.1
    have eq : h.choose=i := by
      apply Fin.ext
      rw [← Nat.mod_add_div h.choose.val q,em,et,Nat.mod_add_div]
    exact congrArg v.val eq
  · next h =>
    change 0=v.val i
    exact Eq.symm (Classical.byContradiction (fun hn => h ⟨i,by omega,rfl,hn⟩))

def encode (hg : 0<g) (hq : 0<q) (v : Pool g b q) :
    Ledger g b × Packets.Level (@size (g*q) q) (q+b) :=
  (ledger hg hq v,⟨positive q v.val,pmass v.property⟩)

theorem encode_inj (hg : 0<g) (hq : 0<q) :
    Function.Injective (encode (b:=b) hg hq) := by
  intro v u e
  have hl : ledger hg hq v = ledger hg hq u := congrArg Prod.fst e
  have hp : positive q v.val = positive q u.val := congrArg (fun z => z.2.val) e
  apply Subtype.ext
  funext i
  by_cases h : 0<rep q i.val
  · simpa [positive,h] using congrFun hp i
  by_cases hi : -(b:ℤ) ≤ rep q i.val
  · rw [← read_ledger hg hq v i (by omega) hi,hl,read_ledger hg hq u i (by omega) hi]
  · have none (w : Pool g b q) : w.val i=0 := by
      exact Classical.byContradiction (fun hn => hi (low_copy hg hq w.property i (by omega) hn).1)
    rw [none,none]

theorem finite_pool (hg : 0<g) (hq : 0<q) (b : ℕ) : Finite (Pool g b q) := by
  letI := Packets.finite_level (fun i : Fin (g*q) => (size_bounds hq i).1) (q+b)
  exact Finite.of_injective _ (encode_inj (b:=b) hg hq)

end
end A002956.Balance
