import A002956.VerticalJump

namespace A002956.Vertical
open Finset
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def larger (B : Finset G) (x : G) := B ∪ B.image (fun y => y+x)

theorem larger_card (B : Finset G) (x : G) :
    B.card + delta B x ≤ (larger B x).card := by
  let U := univ.filter (fun y => y ∈ B ∧ y+x∉B)
  let F (y : G) := y+x
  have hd : Disjoint B (U.image F) := by
    rw [disjoint_left]
    rintro z hz hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp hy).2.2 hz
  have hsub : B ∪ U.image F ⊆ larger B x := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact mem_union_left _ h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mp hy).2.1)
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd,card_image_of_injective _ (show Function.Injective F from
    fun _ _ e => add_right_cancel e)] at h
  have he : delta B x = U.card := by simp [delta,jump,U,← sum_filter]
  exact (Nat.add_le_add_left he.le _).trans h

/-- Any construction closed under adjoining a nonzero generator-shift
can fill G in at most 6kd steps. -/
theorem saturate {k d : ℕ} (D : Finset G) (span : ∀ x : G, x∈AddSubgroup.closure (D:Set G))
    (large : Fintype.card G < k*D.card) (hd : Fintype.card G < 2^d)
    (P : ℕ → Finset G → Prop) (start : P 0 {0})
    (next : ∀ i < 3*k*(2*d), ∀ B, P i B → ∀ x∈D, x≠0 → P (i+1) (larger B x)) :
    ∃ i≤3*k*(2*d), P i univ := by
  let n := Fintype.card G
  let A := 3*k
  let L := A*(2*d)
  have kp := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt large)
  have ap : 0<A := by unfold A; positivity
  have ap' : (0:ℝ)<A := by exact_mod_cast ap
  let r := 1+1/(A:ℝ)
  have rp : 0<r := by unfold r; positivity
  by_contra! no
  have proper (i : ℕ) (hi : i≤L) (B : Finset G) (hB : P i B) : B.card<n := by
    by_contra! he
    have h : B=univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ];exact he)
    exact no i hi (h ▸ hB)
  have step (i : ℕ) (hi : i≤L) : ∃ B : Finset G, P i B ∧ 0<B.card ∧
      r^i ≤ (n:ℝ)*Fourier.score n B.card := by
    induction i with
    | zero =>
      refine ⟨{0},start,by simp,?_⟩
      have hn : 1<n := by simpa using proper 0 (by omega) _ start
      have hh : (1:ℝ)<n := by exact_mod_cast hn
      simp [Fourier.score]
      rw [← div_eq_mul_inv,le_div_iff₀ (by linarith)]
      linarith
    | succ i ih =>
      obtain ⟨B,hB,hp,hg⟩ := ih (by omega)
      have hb := proper i (by omega) _ hB
      obtain ⟨x,hx,hbig⟩ := grow_direction B D span large
      have hnz : x≠0 := by
        intro e
        have hh : 0 < B.card * (Fintype.card G-B.card) := Nat.mul_pos hp (tsub_pos_of_lt hb)
        have he : delta B x=0 := by simp [e,delta,jump]
        rw [he,mul_zero] at hbig
        omega
      have he := next i (by exact hi) B hB x hx hnz
      have hh := larger_card B x
      refine ⟨larger B x,he,by omega,?_⟩
      rw [pow_succ]
      apply (mul_le_mul_of_nonneg_right hg rp.le).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Fourier.grow ap hbig hh (proper _ hi _ he)) (by positivity)
  obtain ⟨B,hB,_,hg⟩ := step L le_rfl
  have up : Fourier.score n B.card ≤ (n:ℝ) := by
    have lt := proper _ le_rfl _ hB
    have h1 : (B.card:ℝ)+1 ≤ n := by exact_mod_cast lt
    unfold Fourier.score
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
end A002956.Vertical
