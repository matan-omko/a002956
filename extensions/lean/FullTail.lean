import A002956.DeepPointed
import A002956.ProfileRowKernel
import A002956.Profiles

/-! A full record is determined by its short profile and its unrestricted
positive partition. This avoids charging for all formal ledger entries. -/
namespace A002956.GeometricSieve
open ProfileRow Balance LiftedParts
noncomputable section
variable {g b q : ℕ}

private theorem neg_entry (a : Full g b q) (i : Fin (g*q)) :
    max 0 (-rep q i.val) * (a.val.1 i:ℤ) ≤ (b:ℤ) := by
  have le := Finset.single_le_sum (s:=Finset.univ) (f:=fun j : Fin (g*q) =>
    max 0 (-rep q j.val) * (a.val.1 j:ℤ))
    (fun j _ => mul_nonneg (le_max_left _ _) (by positivity)) (Finset.mem_univ i)
  exact le.trans_eq a.property.neg

private theorem index_exists (room : 2*b<q) (a : Full g b q) (i : Fin (g*q))
    (hi : rep q i.val<0) (occ : a.val.1 i≠0) :
    ∃ j : Fin b × Fin g, negIndex room j=i := by
  have h := neg_entry a i
  rw [max_eq_right (by omega : 0 ≤ -rep q i.val)] at h
  have lo : (1:ℤ)≤a.val.1 i := by omega
  have le : -rep q i.val ≤ (b:ℤ) := by
    nlinarith [mul_le_mul_of_nonneg_left lo (by omega : 0≤ -rep q i.val)]
  have hq : 0<q := by omega
  let d := q-i.val%q
  have hm := Nat.mod_lt i.val hq
  have hd : 1≤d ∧ d≤b := by
    dsimp [d]
    rw [rep_eq_centered] at hi le
    split at hi <;> split at le <;> omega
  let j : Fin b := ⟨if d=b then 0 else d,by split <;> omega⟩
  have hj : partSize j = d := by
    dsimp only [j,partSize]
    split_ifs <;> omega
  let k : Fin g := ⟨i.val/q,(Nat.div_lt_iff_lt_mul hq).mpr i.isLt⟩
  refine ⟨(j,k),Fin.ext ?_⟩
  change i.val/q*q+(q-partSize j) = i.val
  rw [hj, Nat.sub_sub_self hm.le, mul_comm, Nat.add_comm, Nat.mod_add_div]

private def negParts (room : 2*b<q) (a : Full g b q) : Colored g b :=
  fun i => ⟨a.val.1 (negIndex room i),by
    have h := neg_entry a (negIndex room i)
    rw [neg_weight,neg_neg,max_eq_right (by positivity)] at h
    have hp : (1:ℤ)≤partSize i.1 := by exact_mod_cast size_pos i.1
    have hm := mul_le_mul_of_nonneg_right hp
      (show (0:ℤ)≤a.val.1 (negIndex room i) by positivity)
    omega⟩

private theorem neg_parts_weight (room : 2*b<q) (a : Full g b q) :
    partWeight (negParts room a)=b := by
  classical
  let f (i : Fin (g*q)) := max 0 (-rep q i.val) * (a.val.1 i:ℤ)
  have total : (∑ i ∈ Finset.univ.image (negIndex (g:=g) room), f i) = (b:ℤ) := by
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ _) ?_) a.property.neg
    intro i _ hi
    by_cases h : a.val.1 i=0
    · simp [f,h]
    have hpos : 0≤rep q i.val := by
      by_contra! hn
      obtain ⟨j,hj⟩ := index_exists room a i hn h
      exact hi (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩)
    simp [f,max_eq_left (neg_nonpos.mpr hpos)]
  rw [Finset.sum_image (neg_inj room).injOn] at total
  have he : (partWeight (negParts room a):ℤ)=(b:ℤ) := by
    refine Eq.trans ?_ total
    unfold partWeight
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [f,neg_weight,negParts]
  exact_mod_cast he


def fullProfile (hg : 0<g) (room : 2*b<q) (a : Full g b q) : Profile g b :=
  let hq : 0<q := by omega
  (⟨readsKernel hq a.val.1,DeepPointed.length_lt hg (safe_kernel hq a)⟩,
    ⟨negParts room a,neg_parts_weight room a⟩)

theorem fullProfile_rest (hg : 0<g) (room : 2*b<q) {a c : Full g b q}
    (e : fullProfile hg room a = fullProfile hg room c) :
    rest q a.val.1 = rest q c.val.1 := by
  have hq : 0<q := by omega
  funext i
  by_cases hp : 0<rep q i.val
  · simp [rest,hp]
  simp only [rest,if_neg hp]
  by_cases hz : rep q i.val=0
  · have hmod : i.val%q=0 := by
      have := Nat.mod_lt i.val hq
      rw [rep_eq_centered] at hz
      split at hz <;> omega
    let k : Fin g := ⟨i.val/q,(Nat.div_lt_iff_lt_mul hq).mpr i.isLt⟩
    have hk : kern hq k=i := by
      apply Fin.ext
      change i.val/q*q=i.val
      exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    have he : a.val.1 (kern hq k) = c.val.1 (kern hq k) :=
      congrFun (congrArg (fun p : Profile g b => p.1.val) e) k
    rwa [hk] at he
  · have hh : rep q i.val<0 := by omega
    by_cases hi : ∃ j : Fin b × Fin g, negIndex room j=i
    · obtain ⟨j,rfl⟩ := hi
      exact congrArg Fin.val (congrFun (congrArg (fun p : Profile g b => p.2.val) e) j)
    · have za : a.val.1 i=0 := by by_contra h; exact hi (index_exists room a i hh h)
      have zc : c.val.1 i=0 := by by_contra h; exact hi (index_exists room c i hh h)
      rw [za,zc]

def poolProfile (hg : 0<g) (room : 2*b<q) (v : Pool g b q) : Profile g b :=
  fullProfile hg room ⟨(v.val,ProfileRow.expand (by omega) b v.val),actual_checks hg (by omega) v⟩

theorem poolProfile_rest (hg : 0<g) (room : 2*b<q) {v w : Pool g b q}
    (h : poolProfile hg room v = poolProfile hg room w) :
    rest q v.val = rest q w.val :=
  fullProfile_rest hg room (a:=⟨(v.val,ProfileRow.expand (by omega) b v.val),actual_checks hg (by omega) v⟩)
    (c:=⟨(w.val,ProfileRow.expand (by omega) b w.val),actual_checks hg (by omega) w⟩) h

theorem full_tail_card (hg : 0<g) (room : 2*b<q) :
    freeCount g b q ≤ count g b q ∧
    count g b q ≤ freeCount g b q + Nat.card (Profile g b)*(longList g b q).card := by
  classical
  have hq : 0<q := by omega
  let Tail := {x : Full g b q // ¬IsShort x}
  let enc (x : Tail) : Profile g b × ↥(longList g b q) :=
    (fullProfile hg room x.val,⟨x.val.val.2,tail_member hq x.val x.property⟩)
  have inj : Function.Injective enc := by
    intro x y he
    have hp : x.val.val.2 = y.val.val.2 := congrArg (fun z => z.2.val) he
    have hr := fullProfile_rest hg room (a:=x.val) (c:=y.val) (congrArg Prod.fst he)
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ hp))
    funext i
    by_cases hi : 0<rep q i.val
    · rw [← x.val.property.matchPos hq i hi,hp,y.val.property.matchPos hq i hi]
    · simpa only [rest,if_neg hi] using congrFun hr i
  letI : Finite Tail := Finite.of_injective _ inj
  letI : Finite (Pool g b q) := finite_pool hg hq b
  letI : Finite {x : Full g b q // IsShort x} := Finite.of_equiv _ (shortEquiv hg hq b)
  have he : count g b q=freeCount g b q+Nat.card Tail := by
    rw [count,freeCount,Nat.card_congr (shortEquiv hg hq b),← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl IsShort)).symm
  have hc := Nat.card_le_card_of_injective enc inj
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=↥(longList g b q)),Fintype.card_coe] at hc
  rw [he]
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left hc _⟩

end
end A002956.GeometricSieve
