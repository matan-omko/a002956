import A002956.Boundary

namespace A002956.Fourier
open Finset Records
noncomputable section
variable {n m d : ℕ} [NeZero n]

def score (n b : ℕ) : ℝ := (b:ℝ)/((n:ℝ)-b)

theorem grow {N b c t A : ℕ} (ha : 0<A) (h : b*(N-b) ≤ N*A*t)
    (ht : b+t ≤ c) (hc : c<N) :
    score N b * (1+1/(A:ℝ)) ≤ score N c := by
  have hp : (0:ℝ)<A := by exact_mod_cast ha
  have h1 : (b:ℝ)+t ≤ c := by exact_mod_cast ht
  have h2 : (c:ℝ)<N := by exact_mod_cast hc
  have h3 : (b:ℝ)<N := by exact_mod_cast (show b<N by omega)
  have h4 : (b:ℝ)*(N-b : ℝ) ≤ (N:ℝ)*A*t := by
    rw [← Nat.cast_sub (by omega : b≤N)]
    exact_mod_cast h
  have h5 : (b:ℝ)*((N:ℝ)-c) ≤ (N:ℝ)*A*((c:ℝ)-b) := by
    apply le_trans _ (h4.trans _)
    · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold score
  have hx := sub_pos.mpr h2
  have hy := sub_pos.mpr h3
  field_simp
  rw [div_le_div_iff₀ (mul_pos hy hp) hx]
  linarith

theorem not_full (a : Atom n) (P : Finset (Occ a))
    (h : 1 < (univ \ P).card) : (sums (label a) P).card < n := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp h
  have miss : -label a i ∉ sums (label a) P := by
    intro he
    obtain ⟨s,hs,hsum⟩ := mem_image.mp he
    have sub := mem_powerset.mp hs
    have hi' : i∉s := fun e => (mem_sdiff.mp hi).2 (sub e)
    have hj' : j∉s := fun e => (mem_sdiff.mp hj).2 (sub e)
    have hh := occurrence_minimal a (insert i s) (by rw [sum_insert hi',hsum,add_neg_cancel])
    rcases hh with he'|he'
    · exact (insert_nonempty i s).ne_empty he'
    · have has : j∈insert i s := he'.symm ▸ mem_univ j
      simp [hj',Ne.symm hij] at has
  have lt := card_lt_card (show sums (label a) P ⊂ univ from
    ⟨subset_univ _,fun e => miss (e (mem_univ _))⟩)
  simpa [ZMod.card] using lt

/-- The parameter m sets the width. At most 2 d³ m + 1 individual copies
are discarded, even when some residues have high multiplicity. -/
theorem concentration (a : Atom n) (hn : 1<n) (hm : 0<m) (hd : n<2^d) :
    ∃ P : Finset (Occ a), P.card ≤ d*d*m*(2*d)+1 ∧
      Narrow ((univ \ P).image (label a)) m d := by
  classical
  haveI : Fact (1<n) := ⟨hn⟩
  let A := d*d*m
  let L := A*(2*d)
  have dp : 0<d := Nat.pos_of_ne_zero (by intro h; simp [h] at hd; omega)
  have ap : 0<A := by unfold A; positivity
  have ap' : (0:ℝ)<A := by exact_mod_cast ap
  let r := 1+1/(A:ℝ)
  have rp : 0<r := by unfold r; positivity
  by_contra! no
  have large : L+1 < Fintype.card (Occ a) := by
    by_contra! he
    have he' := no univ (by simpa [L,A] using he)
    apply he'
    refine ⟨1,one_ne_zero,?_⟩
    simp
  have proper (P : Finset (Occ a)) (hP : P.card≤L) :
      (sums (label a) P).card < n := by
    apply not_full
    rw [card_sdiff (subset_univ _),card_univ]
    omega
  have step (i : ℕ) (hi : i≤L) : ∃ P : Finset (Occ a), P.card=i ∧
      r^i ≤ (n:ℝ)*score n (sums (label a) P).card := by
    induction i with
    | zero =>
      refine ⟨∅,rfl,?_⟩
      have hh : (1:ℝ)<n := by exact_mod_cast hn
      simp [sums,score]
      rw [← div_eq_mul_inv,le_div_iff₀ (by linarith)]
      linarith
    | succ i ih =>
      obtain ⟨P,hP,hg⟩ := ih (by omega)
      have hp : 0 < (sums (label a) P).card :=
        card_pos.mpr ⟨0,mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),sum_empty⟩⟩
      obtain ⟨x,hx,hb⟩ := big_jump _ _ hm hd (no P (by change P.card≤L+1; omega))
        hp (proper P (by omega))
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      have hj' := (mem_sdiff.mp hj).2
      have hnew : (insert j P).card=i+1 := by rw [card_insert_of_not_mem hj',hP]
      refine ⟨insert j P,hnew,?_⟩
      rw [pow_succ]
      apply (mul_le_mul_of_nonneg_right hg rp.le).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (grow ap hb (extend _ _ j hj') (proper _ (by omega))) (by positivity)
  obtain ⟨P,hP,hg⟩ := step L le_rfl
  have up : score n (sums (label a) P).card ≤ (n:ℝ) := by
    have lt := proper P hP.le
    have h1 : ((sums (label a) P).card:ℝ)+1 ≤ n := by exact_mod_cast lt
    unfold score
    apply le_trans (div_le_self (by positivity) (by linarith))
    linarith
  have low : (2:ℝ) ≤ r^A := by
    have hh := one_add_mul_le_pow (a:=(1:ℝ)/A) (by linarith [show (0:ℝ)<1/A by positivity]) A
    rw [mul_one_div_cancel (ne_of_gt ap')] at hh
    exact (by norm_num : (2:ℝ)≤1+1).trans hh
  have high := hg.trans (mul_le_mul_of_nonneg_left up (by positivity))
  have hlarge : (n:ℝ) < 2^d := by exact_mod_cast hd
  have hpow := pow_lt_pow_left₀ hlarge (by positivity) (show (2:ℕ)≠0 by decide)
  apply (not_lt_of_ge high)
  rw [← sq]
  apply hpow.trans_le
  rw [← pow_mul,mul_comm d 2,show L=A*(2*d) from rfl,pow_mul r]
  exact pow_le_pow_left₀ (by norm_num) low _

end
end A002956.Fourier
