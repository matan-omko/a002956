import Triangular
import Nested
import Schedule

/-! # What an optimal design knows about the next profile

Each fiber of a minimum-size design projects onto the ENTIRE set of possible
next profiles conditional on the preceding one, including the endpoint at zero.
The first unresolved coefficient may be an arbitrary function of that profile.
-/

namespace Minimax
open Filter FiberMinimax AsymptoticMinimax Finset
noncomputable section

variable {D : Dictionary} {c : ℕ → ℕ → ℝ} {a : ℕ → ℝ} {N m p e x y : ℕ} {T : Finset ℕ}
namespace Dictionary
variable (D)

/-- Split off one prime component. Periodicity allows the residue zero. -/
private theorem splitAt (hp : p.Prime) (N x : ℕ) :
    ∃ i r : ℕ, p.Coprime r ∧ D.profile N (p^i*r) = D.profile N x := by
  obtain ⟨t,ht,h⟩ := D.observe_periodic (Set.finite_Icc 1 N) (by simp)
  obtain ⟨i,r,hr,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show x+t ≠ 0 by omega) p hp.ne_one
  exact ⟨i,r,hp.coprime_iff_not_dvd.mpr hr,he ▸ h x⟩

/-- Exchange the p-coordinate while leaving every other selected prime unchanged. -/
theorem lift (ht : 0 ∉ T) (hm : IsLeast (Missing T) m) (hc : T.card = Design.cost (m-1))
    (hxy : D.profile (m-1) x = D.profile (m-1) y) :
    ∃ z, D.observe T z = D.observe T y ∧ D.profile m z = D.profile m x := by
  have cov := (Design.covers_iff hm).2 (show m-1 < m by have := first_gt_one hm; omega)
  obtain ⟨p,e,hp,he,hme,hn⟩ := hm.1
  obtain ⟨i,u,hu,hx⟩ := D.splitAt hp m x
  obtain ⟨t,ht',hper⟩ := D.observe_periodic T.finite_toSet ht
  obtain ⟨j,v,hv,hy⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show y+t ≠ 0 by omega) p hp.ne_one
  have keep (k : ℕ) (hk : 0 < k) (hl : p^k ≤ m) : D.w (p^k) (p^i*v) = D.w (p^k) x := by
    have eq := D.observe_eq_iff.mp hx _ ⟨pow_pos hp.pos k,hl⟩
    rw [mul_comm (p^i) v, D.stable (pow_pos hp.pos k) ((hp.coprime_iff_not_dvd.mpr hv).pow_left _)]
    rwa [mul_comm (p^i) u, D.stable (pow_pos hp.pos k) (hu.pow_left _)] at eq
  have hz : D.observe T (p^i*v) = D.observe T y := by
    refine D.observe_eq_iff.mpr fun d hd => ?_
    have hd' := hd
    rw [← Design.pick_image cov hc] at hd'
    obtain ⟨⟨q,k⟩,hs,rfl⟩ := mem_image.mp hd'
    obtain ⟨l,hl,hlk⟩ := Design.pick_exp T q k
    rw [hl] at hd ⊢
    obtain ⟨hq,_,hslot⟩ := Design.mem_slots.mp hs
    by_cases hqp : q = p
    · subst q
      have hlt : l+1 < e := by
        by_contra! hle
        have heq : l+1 ≠ e := fun h => hn (Or.inl (h ▸ hd))
        have hpow := Nat.pow_le_pow_right hp.pos (show e ≤ 2*k by omega)
        have := first_gt_one hm
        omega
      have hlt' : p^(l+1) ≤ m-1 := by
        have := Nat.pow_lt_pow_right hp.one_lt hlt
        omega
      exact (keep _ (by omega) (by omega)).trans
        (D.observe_eq_iff.mp hxy _ ⟨pow_pos hp.pos _,hlt'⟩)
    · have hcop := (Nat.coprime_primes hq hp).mpr hqp
      have eq := D.observe_eq_iff.mp (hper y) _ hd
      rw [hy, D.stable (pow_pos hq.pos _) ((hcop.pow_left _).pow_right _)] at eq
      rwa [D.stable (pow_pos hq.pos _) ((hcop.pow_left _).pow_right _)]
  refine ⟨_,hz,D.observe_eq_iff.mpr fun d hd => ?_⟩
  obtain ⟨hd,hle⟩ := hd
  rcases hle.eq_or_lt with rfl|hl
  · rw [hme]
    exact keep e he hme.ge
  exact (D.info_before hm hd hl hz).trans
    (D.observe_eq_iff.mp hxy _ ⟨hd,by omega⟩).symm

/-- One optimal query fiber realizes every next-profile value compatible with
the previous profile. The codomain and loss function play no role. -/
theorem fiber_image {Y : Type*} {g : ℕ → Y} (ht : 0 ∉ T)
    (hm : IsLeast (Missing T) m) (hc : T.card = Design.cost (m-1))
    (hg : ∀ i j, D.profile m i = D.profile m j → g i = g j) (y : ℕ) :
    g '' {x | D.observe T x = D.observe T y} =
      g '' {x | D.profile (m-1) x = D.profile (m-1) y} := by
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,D.observe_eq_iff.mpr (fun d hd =>
      D.info_before hm hd.1 (by have := first_gt_one hm; have := hd.2; omega) hx),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,hz,hzx⟩ := D.lift ht hm hc hx
    exact ⟨z,hz,hg _ _ hzx⟩
end Dictionary

namespace SameInfo
variable {pwr : ℕ → ℕ → ℝ} {f : ℕ → ℝ}

/-- Complete classification. The last coefficient need only be measurable
with respect to the next finite partition. -/
theorem attainable {b : ℕ} (h : SameInfo D c (m-1)) (hm : 0 < m)
    (hl : Design.cost (m-1) ≤ b) (hr : b < Design.cost m)
    (hnext : Factors (D.profile m) (c (m-1)))
    (hp : Scale atTop pwr (m-1)) (hf : Fits atTop pwr (m-1) f c)
    (h0 : 0 ∉ T) (ht : T.card ≤ b) (r : ℝ) :
    r ∈ Triangular.feasible D T pwr f (m-1) ↔ Design.Covers (m-1) T ∧
      ∀ x y, D.profile (m-1) x = D.profile (m-1) y → |c (m-1) x - c (m-1) y| ≤ 2*r := by
  have per (i : ℕ) (hi : i ≤ m-1) : ∃ t : ℕ, 0 < t ∧ Function.Periodic (c i) t := by
    rcases hi.eq_or_lt with rfl|hi
    · obtain ⟨t,ht,hp⟩ := D.observe_periodic (Set.finite_Icc 1 m) (by simp)
      exact ⟨t,ht,fun x => hnext _ _ (hp x)⟩
    exact h.periodic i hi
  unfold Triangular.feasible
  rw [Set.mem_setOf_eq,periodic_observation_iff hp hf per
    (D.observe_periodic T.finite_toSet h0),h.recovers T.finite_toSet]
  apply and_congr_right
  intro hv
  have hcut := Triangular.at_cut hm hr T ht hv
  have hc : T.card = Design.cost (m-1) :=
    le_antisymm (ht.trans (Design.crossing_iff.mp ⟨hm,hl,hr⟩).2.ge) (Design.cost_le hv)
  constructor
  · intro H x y hxy
    obtain ⟨z,hz,hzx⟩ := D.lift h0 hcut hc hxy
    rw [← hnext z x hzx]
    exact H z y hz
  · exact fun H x y hxy => H x y (D.observe_eq_iff.mpr fun d hd =>
      D.info_before hcut hd.1 (by have := hd.2; omega) hxy)

/-- The optimum for any encoding of the preceding profile and any function
of the next profile is half the largest conditional oscillation. -/
theorem minimax {b : ℕ} (h : SameInfo D c (m-1)) (hm : 0 < m)
    (hl : Design.cost (m-1) ≤ b) (hr : b < Design.cost m)
    (hnext : Factors (D.profile m) (c (m-1)))
    (hp : Scale atTop pwr (m-1)) (hf : Fits atTop pwr (m-1) f c) :
    IsLeast {r | ∃ S : Finset ℕ, 0 ∉ S ∧ S.card ≤ b ∧
        r ∈ Triangular.feasible D S pwr f (m-1)}
      (radius (D.profile (m-1)) (c (m-1))) := by
  obtain ⟨t,ht,ho⟩ := D.observe_periodic (Set.finite_Icc 1 m) (by simp)
  have hper : Function.Periodic (c (m-1)) t := fun x => hnext _ _ (ho x)
  have hmin := FiberMinimax.minimax (D.profile (m-1)) (c (m-1))
    (periodic_bounded_gaps _ ht hper)
  have hs := (Design.card_design (m-1)).le.trans hl
  refine ⟨⟨_,Design.design_pos _,hs,(h.attainable hm hl hr hnext hp hf (Design.design_pos _)
    hs _).mpr ⟨Design.design_covers _,(feasible_iff _ _ _).mp hmin.1⟩⟩,?_⟩
  rintro r ⟨T,h0,ht,he⟩
  exact hmin.2 ((feasible_iff _ _ _).mpr ((h.attainable hm hl hr hnext hp hf h0 ht r).mp he).2)

theorem next_pos (h : SameInfo D c m) (hprev : SameInfo D c (m-1))
    (hT : IsLeast (Missing T) m) :
    0 < radius (D.profile (m-1)) (c (m-1)) := by
  have hm := first_gt_one hT
  obtain ⟨x,y,_,_,he,hgap⟩ := D.info_witness hT
  have hxy : D.profile (m-1) x = D.profile (m-1) y :=
    D.observe_eq_iff.mpr fun _ hd => D.info_before hT hd.1 (by have := hd.2; omega) he
  have hn : c (m-1) x ≠ c (m-1) y := by
    intro e
    have ht := (h x y).mp (fun i hi => by
      by_cases eq : i = m-1
      · rwa [eq]
      exact (hprev x y).mpr hxy _ (by omega))
    rw [D.observe_eq_iff.mp ht m ⟨by omega,le_rfl⟩,sub_self] at hgap
    exact (D.infoGap_pos hT).ne hgap
  obtain ⟨t,ht,hp⟩ := h.periodic (m-1) (by omega)
  exact half_pos (lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hn))
    (le_csSup (periodic_bounded_gaps _ ht hp) ⟨x,y,hxy,rfl⟩))

end SameInfo
end
end Minimax
