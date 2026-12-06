import A002956.Local
import Mathlib.Data.ZMod.Basic

namespace A002956
namespace Restoration

/-- Removing or adding one term at a time finds a subcollection crossing D
with overshoot less than D, provided every term is less than D. -/
theorem first_cross {ι : Type*} (X : Finset ι) (w : ι → ℤ) {D : ℤ}
    (hD : 0 < D) (small : ∀ i ∈ X, w i < D)
    (enough : D ≤ ∑ i ∈ X, w i) :
    ∃ U ⊆ X, D ≤ ∑ i ∈ U, w i ∧ (∑ i ∈ U, w i) < 2*D := by
  classical
  induction X using Finset.induction_on with
  | empty => simp at enough; omega
  | insert a X ha ih =>
    by_cases h : D ≤ ∑ i ∈ X, w i
    · obtain ⟨U,hu,h1,h2⟩ := ih (fun i hi => small i (Finset.mem_insert_of_mem hi)) h
      exact ⟨U,hu.trans (Finset.subset_insert _ _),h1,h2⟩
    · refine ⟨_,Finset.Subset.rfl,enough,?_⟩
      have hh := small a (Finset.mem_insert_self _ _)
      rw [Finset.sum_insert ha]
      omega

/-- The core realizes every group element above every weight in [K,s-K].
An outside subcollection cannot have the inverse label of such a weight. -/
theorem screen {ι G : Type*} [Fintype ι] [AddCommGroup G] {q : ℕ}
    (C : Finset ι) (label : ι → G) (w : ι → ℤ) (proj : G →+ ZMod q)
    {K s : ℤ} (hK : 0<K) (hs : ∑ i ∈ C, w i = s)
    (compat : ∀ i, proj (label i) = (w i : ZMod q))
    (minimal : ∀ U : Finset ι, (∑ i ∈ U, label i)=0 → U=∅ ∨ U=Finset.univ)
    (layers : ∀ t : ℤ, K≤t → t≤s-K → ∀ x : G, proj x = (t : ZMod q) →
      ∃ T ⊆ C, (∑ i ∈ T, w i)=t ∧ (∑ i ∈ T, label i)=x)
    (U : Finset ι) (out : Disjoint U C) {t : ℤ} (ht : K≤t) (ht' : t≤s-K) :
    ¬ (t + ∑ i ∈ U, w i) ≡ 0 [ZMOD (q:ℤ)] := by
  classical
  intro h
  have hcast : ((t : ZMod q) + ∑ i ∈ U, (w i : ZMod q)) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (Int.modEq_zero_iff_dvd.mp h)
  have hp : proj (-(∑ i ∈ U, label i)) = (t : ZMod q) := by
    rw [map_neg, map_sum]
    simp only [compat]
    exact (eq_neg_of_add_eq_zero_left hcast).symm
  obtain ⟨T,hT,hw,hl⟩ := layers _ ht ht' _ hp
  have dis : Disjoint U T := out.mono_right hT
  have hz : (∑ i ∈ U ∪ T, label i) = 0 := by rw [Finset.sum_union dis, hl, add_neg_cancel]
  obtain he | he := minimal _ hz
  · have hT0 : T=∅ := (Finset.union_eq_empty.mp he).2
    simp [hT0] at hw
    omega
  · have hCT : C ⊆ T := by
      intro i hi
      have ha : i ∈ U ∪ T := he ▸ Finset.mem_univ i
      exact (Finset.mem_union.mp ha).resolve_left (fun hu => (Finset.disjoint_left.mp out hu hi).elim)
    rw [Finset.Subset.antisymm hT hCT,hs] at hw
    omega

/-- Positive and negative masses of the extra terms in a screened atom.
All inequalities are finite, including the endpoint conventions. -/
theorem restore {ι : Type*} (P N : Finset ι) (p b : ι → ℤ) {q K s : ℤ}
    (hK : 0<K) (hs : s≤q) (width : 3*K≤s)
    (room : 2*(q-s+K)≤q-K)
    (pcap : ∀ i ∈ P, 0≤p i ∧ p i≤q-K)
    (bcap : ∀ i ∈ N, 0≤b i ∧ b i≤s-K)
    (pscreen : ∀ U ⊆ P, ∀ t : ℤ, K≤t → t≤s-K →
      ¬ (t + ∑ i ∈ U, p i) ≡ 0 [ZMOD q])
    (nscreen : ∀ U ⊆ N, ∀ t : ℤ, K≤t → t≤s-K →
      ¬ (t - ∑ i ∈ U, b i) ≡ 0 [ZMOD q])
    (total : q ∣ s + (∑ i ∈ P, p i) - ∑ i ∈ N, b i) :
    (∑ i ∈ N, b i) < K ∧ (∑ i ∈ P, p i) < q-s+K ∧
      s+(∑ i ∈ P, p i)-(∑ i ∈ N, b i) = q := by
  classical
  have ps (i : ι) (hi : i∈P) : p i < q-s+K := by
    by_contra! h
    have hh := pscreen {i} (Finset.singleton_subset_iff.mpr hi) (q-p i)
      (by have := (pcap i hi).2; omega) (by omega)
    apply hh
    simp [Int.modEq_zero_iff_dvd]
  have ns (i : ι) (hi : i∈N) : b i < K := by
    by_contra! h
    have hh := nscreen {i} (Finset.singleton_subset_iff.mpr hi) (b i) h (bcap i hi).2
    exact hh (by simp [Int.ModEq])
  have nt : (∑ i ∈ N, b i)<K := by
    by_contra! h
    obtain ⟨U,hu,hlo,hhi⟩ := first_cross N b hK ns h
    exact nscreen U hu _ hlo (by omega) (by simp [Int.ModEq])
  have pt : (∑ i ∈ P, p i)<q-s+K := by
    by_contra! h
    obtain ⟨U,hu,hlo,hhi⟩ := first_cross P p (show 0<q-s+K by omega) ps h
    have hh := pscreen U hu (q-∑ i ∈ U, p i) (by omega) (by omega)
    exact hh (by simp [Int.modEq_zero_iff_dvd])
  refine ⟨nt,pt,?_⟩
  obtain ⟨m,hm⟩ := total
  have hp0 := Finset.sum_nonneg (fun i hi => (pcap i hi).1)
  have hb0 := Finset.sum_nonneg (fun i hi => (bcap i hi).1)
  have hq : 0<q := by omega
  have m1 : 1≤m := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hq.le (show m≤0 by omega)
    omega
  have m2 : m≤1 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show 2≤m by omega) hq.le
    linarith
  simpa [show m=1 by omega] using hm

/-- Given a full core in an actual group-valued atom, the whole signed weight
equals q. The negative defect is less than K. The outside sets may be taken
as the positive and negative occurrences, with zero-weight occurrences omitted. -/
theorem full_core_forces_local {ι G : Type*} [Fintype ι] [AddCommGroup G]
    {q : ℕ} (C P N : Finset ι) (label : ι → G) (w : ι → ℤ) (proj : G →+ ZMod q)
    {K s : ℤ} (hK : 0<K) (hs : s≤q) (width : 3*K≤s)
    (room : 2*((q:ℤ)-s+K)≤q-K)
    (coreSum : ∑ i ∈ C, w i = s)
    (pout : Disjoint P C) (nout : Disjoint N C)
    (pcap : ∀ i ∈ P, 0≤w i ∧ w i≤q-K) (bcap : ∀ i ∈ N, 0≤-w i ∧ -w i≤s-K)
    (compat : ∀ i, proj (label i) = (w i : ZMod q))
    (total : (∑ i, label i)=0)
    (decomp : (∑ i, w i) = s + (∑ i ∈ P, w i) + ∑ i ∈ N, w i)
    (minimal : ∀ U : Finset ι, (∑ i ∈ U, label i)=0 → U=∅ ∨ U=Finset.univ)
    (layers : ∀ t : ℤ, K≤t → t≤s-K → ∀ x : G, proj x = (t : ZMod q) →
      ∃ T ⊆ C, (∑ i ∈ T, w i)=t ∧ (∑ i ∈ T, label i)=x) :
    (∑ i ∈ N, -w i)<K ∧ (∑ i, w i)=(q:ℤ) := by
  classical
  have zero : ((∑ i, w i : ℤ) : ZMod q) = 0 := by
    rw [Int.cast_sum]
    simpa only [map_sum,map_zero,compat] using congrArg proj total
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp zero
  have hr := restore P N w (fun i => -w i) hK hs width room pcap bcap
    (fun U hU t ht ht' => screen C label w proj hK coreSum compat minimal layers
      U (pout.mono_left hU) ht ht')
    (fun U hU t ht ht' => by
      simpa only [Finset.sum_neg_distrib,sub_neg_eq_add] using screen C label w proj hK coreSum
        compat minimal layers U (nout.mono_left hU) ht ht')
    (by simpa only [decomp,Finset.sum_neg_distrib,sub_neg_eq_add] using hd)
  refine ⟨hr.1,?_⟩
  simpa only [decomp,Finset.sum_neg_distrib,sub_neg_eq_add] using hr.2.2

end Restoration
end A002956
