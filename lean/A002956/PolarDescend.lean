import A002956.PolarLevel

namespace A002956.Shape
open CoreTypes Records Finset Descent
noncomputable section

variable {n p e : ℕ} [NeZero n] {Y : Finset (Fin n)}

theorem descend (data : CylinderData p e Y) (free : Free Y)
    (esc : ∀ Q : ℕ, 1<Q → Q∣n → e < (Y.filter (fun i => i.val%Q≠0)).card) :
    ∃ (g : n.divisors) (u : (ZMod n)ˣ) (C : Finset (Fin n)) (lo hi : ℕ),
      C ⊆ Y.image (eunit u) ∧ 0<lo ∧ lo≤hi ∧ hi<n/g.val ∧
      lo*g.val≤e^2 ∧ Covers (full_div g) C lo hi ∧
      2*(C ∪ ((Y.image (eunit u)).filter (fun i => (hi:ℤ)-lo+1 < |rep (n/g.val) i.val|))).card
        ≤ e := by
  obtain ⟨s,sa⟩ := positive_strip data free
  have h1 := project_one s.Γ esc s.E (by have := s.few; omega) (fun i hi he => by
    obtain ⟨w,hw,_⟩ := s.lift i hi he
    exact ⟨w,hw⟩)
  obtain ⟨v,Q,hv,hvd,hQ,u,hγ⟩ := cylinder_quotient s.Γ s.pos s.step h1
  have qp := Nat.pos_of_dvd_of_pos hQ (NeZero.pos _)
  have pdiv : p ∣ v*Q := by
    rw [← Int.natCast_dvd_natCast,Int.natCast_mul]
    exact s.kernel _ ((hγ _ _).mpr ⟨Q,rfl,by simp⟩)
  have pq : p ≤ v*Q := Nat.le_of_dvd (Nat.mul_pos hv qp) pdiv
  obtain ⟨lo,hi,hl,lh,hal,hbu,span⟩ :=
    shrink_levels hv (Nat.le_of_dvd s.pos hvd) sa s.wide
  have hk : v*hi≤s.K := by exact_mod_cast hbu.trans s.high
  have ht : hi<Q := Nat.lt_of_mul_lt_mul_left ((hk.trans_lt s.short).trans_le pq)
  let g : n.divisors := ⟨n/Q,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hQ,NeZero.ne n⟩⟩
  have hq : n/g.val=Q := Nat.div_div_self hQ (NeZero.ne n)
  have ng : g.val*Q=n := Nat.div_mul_cancel hQ
  have cost : lo*g.val≤e^2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hv qp)
    calc
      _ = (v*lo)*(g.val*Q) := by ring
      _ = (v*lo)*n := by rw [ng]
      _ ≤ s.K*n := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ lh).trans hk)
      _ ≤ e^2*p := s.cost
      _ ≤ e^2*(v*Q) := Nat.mul_le_mul_left _ pq
      _ = _ := Nat.mul_comm _ _
  let C := s.E.image (eunit u)
  refine ⟨g,u,C,lo,hi,image_subset_image s.sub,hl,lh,hq.symm ▸ ht,cost,?_,?_⟩
  · have cover : Covers hQ C lo hi := by
      intro z hz hz' x hx
      have vp : (0:ℤ)<v := by exact_mod_cast hv
      have lw := hal.trans (mul_le_mul_of_nonneg_left hz vp.le)
      have up := (mul_le_mul_of_nonneg_left hz' vp.le).trans hbu
      let y := (u⁻¹).val*x
      have hy : u.val*y=x := by unfold y; rw [← mul_assoc,Units.mul_inv,one_mul]
      have he := (hγ (v*z) y).mpr ⟨z,rfl,by rw [hy,hx]⟩
      obtain ⟨T,ht,_,hsum⟩ := s.full _ lw up y he
      refine ⟨T.image (eunit u),image_subset_image ht,?_⟩
      rw [sum_image (eunit u).injective.injOn]
      simp_rw [eunit_apply]
      rw [← mul_sum,hsum,hy]
    generalize_proofs
    simpa only [hq] using cover
  · rw [hq]
    have sub : ((Y.image (eunit u)).filter (fun i => (hi:ℤ)-lo+1 < |rep Q i.val|)) ⊆ C := by
      intro i hi'
      obtain ⟨him,hfar⟩ := mem_filter.mp hi'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp him
      refine mem_image_of_mem (eunit u) (show j ∈ s.E from ?_)
      by_contra miss
      obtain ⟨w,hw,hcap⟩ := s.lift j hj miss
      obtain ⟨z,rfl,hz⟩ := (hγ _ _).mp hw
      have hcast : (rep Q (eunit u j).val : ZMod Q) = (z:ZMod Q) := by
        rw [rep_mod,← hz, ← eunit_apply]
        change _ = ZMod.castHom hQ (ZMod Q) _
        rw [map_natCast]
      have hle := Fourier.shortest (centered qp _) hcast
      have vp : (0:ℤ)<v := by exact_mod_cast hv
      rw [abs_mul,abs_of_pos vp] at hcap
      exact (not_lt.mpr (hle.trans (le_of_mul_le_mul_left (hcap.trans span) vp))) hfar
    rw [union_eq_left.mpr sub]
    exact (Nat.mul_le_mul_left _ card_image_le).trans s.few

def Cylinders (n : ℕ) [NeZero n] : Prop :=
  ∀ q : ℕ, 1<q → q∣n → narrow n≤rounds n*q → ∀ Y : Finset (Fin n),
    Free Y → SieveRates.scrap n<2*Y.card →
    (∀ i ∈ Y, i.val%q≠0 ∧ (narrow n:ℤ)*|rep q i.val|≤(rounds n:ℤ)*q) →
    (∀ Q : ℕ, 1<Q → Q∣n → SieveRates.cutoff n < (Y.filter (fun i => i.val%Q≠0)).card) →
    Nonempty (CylinderData q (SieveRates.cutoff n) Y)

theorem geometry_of_cylinders (h : Cylinders n) : Geometry n := by
  intro q hq hd hn Y free large short esc
  obtain ⟨s⟩ := h q hq hd hn Y free large short esc
  exact descend s free esc

end
end A002956.Shape
