import A002956.ShapeGeometry
import Mathlib.GroupTheory.Archimedean

namespace A002956.Shape
open CoreTypes Records Finset
noncomputable section

variable {n : ℕ} [NeZero n]

theorem integer_step (H : AddSubgroup ℤ) :
    ∃ v : ℕ, ∀ z : ℤ, z∈H ↔ (v:ℤ)∣z := by
  obtain ⟨a,ha⟩ := Int.subgroup_cyclic H
  refine ⟨a.natAbs,?_⟩
  intro z
  rw [ha,← AddSubgroup.zmultiples_eq_closure,← Int.zmultiples_natAbs a]
  exact Int.mem_zmultiples_iff

/-- If every proper subgroup misses more labels than the entire exceptional set,
the projection of the cylinder contains the residue one. -/
theorem project_one (Γ : AddSubgroup (ℤ × ZMod n)) {Y : Finset (Fin n)} {e : ℕ}
    (esc : ∀ Q : ℕ, 1<Q → Q∣n → e<(Y.filter (fun i => i.val%Q≠0)).card)
    (E : Finset (Fin n)) (few : E.card≤e)
    (lift : ∀ i ∈ Y, i∉E → ∃ w : ℤ, (w,(i.val:ZMod n))∈Γ) :
    ∃ w : ℤ, (w,1) ∈ Γ := by
  let H := (Γ.map (AddMonoidHom.snd ℤ (ZMod n))).comap (Int.castAddHom (ZMod n))
  obtain ⟨Q,hQ⟩ := integer_step H
  have he (z : ℤ) : (Q:ℤ) ∣ z ↔ ∃ w : ℤ, (w,(z:ZMod n)) ∈ Γ := by
    rw [← hQ]
    change (z:ZMod n) ∈ Γ.map (AddMonoidHom.snd ℤ (ZMod n)) ↔ _
    rw [AddSubgroup.mem_map]
    constructor
    · rintro ⟨⟨w,x⟩,hw,hx⟩
      change x=(z:ZMod n) at hx
      exact ⟨w,hx ▸ hw⟩
    · rintro ⟨w,hw⟩
      exact ⟨_,hw,rfl⟩
  have hd : Q∣n := by
    rw [← Int.natCast_dvd_natCast,he]
    exact ⟨0,by rw [Int.cast_natCast,ZMod.natCast_self]; exact Γ.zero_mem⟩
  have hp := Nat.pos_of_dvd_of_pos hd (NeZero.pos _)
  have h1 : Q=1 := by
    by_contra hn
    have hg := esc Q (by omega) hd
    apply (not_le.mpr hg)
    refine (card_le_card ?_).trans few
    intro i hi
    obtain ⟨hy,hi⟩ := mem_filter.mp hi
    by_contra hiE
    have h := lift i hy hiE
    apply hi (Nat.mod_eq_zero_of_dvd ?_)
    rw [← Int.natCast_dvd_natCast,he,Int.cast_natCast]
    exact h
  have hr := (he 1).mp (by simp [h1])
  simpa using hr

def axis (n v : ℕ) : ℤ →+ ℤ × ZMod n where
  toFun z := (v*z,0)
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]

/-- Diagonalize any cylinder subgroup projecting onto all residues. -/
theorem cylinder_quotient (Γ : AddSubgroup (ℤ × ZMod n)) {d : ℕ} (hd : 0<d)
    (step : ∃ x : ZMod n, ((d:ℤ),x)∈Γ) (one : ∃ w : ℤ, (w,1)∈Γ) :
    ∃ v Q : ℕ, 0<v ∧ v∣d ∧ ∃ hQ : Q∣n, ∃ u : (ZMod n)ˣ,
      ∀ w : ℤ, ∀ x : ZMod n, (w,x)∈Γ ↔
        ∃ k : ℤ, w=v*k ∧ proj hQ (u.val*x)=(k:ZMod Q) := by
  obtain ⟨v,hv⟩ := integer_step (Γ.map (AddMonoidHom.fst ℤ (ZMod n)))
  have hproj (w : ℤ) : (v:ℤ)∣w ↔ ∃ x : ZMod n, (w,x)∈Γ := by
    rw [← hv,AddSubgroup.mem_map]
    constructor
    · rintro ⟨⟨a,x⟩,ha,he⟩
      change a=w at he
      exact ⟨x,he ▸ ha⟩
    · rintro ⟨x,hx⟩
      exact ⟨_,hx,rfl⟩
  have hvd : v∣d := Int.natCast_dvd_natCast.mp ((hproj _).mpr step)
  have vp := Nat.pos_of_dvd_of_pos hvd hd
  obtain ⟨y,hy⟩ := (hproj _).mp (dvd_refl (v:ℤ))
  obtain ⟨Q,hh⟩ := integer_step (Γ.comap (axis n v))
  have he (z : ℤ) : ((v:ℤ)*z,0)∈Γ ↔ (Q:ℤ)∣z := hh z
  have hQ : Q∣n := by
    rw [← Int.natCast_dvd_natCast,← he]
    have hm := Γ.zsmul_mem hy (n:ℤ)
    simpa only [Prod.smul_mk,zsmul_eq_mul,Int.cast_natCast,Int.cast_id,ZMod.natCast_self,zero_mul,
      mul_comm (n:ℤ)] using hm
  obtain ⟨w,hw⟩ := one
  obtain ⟨r,hr⟩ := (hproj w).mpr ⟨1,hw⟩
  rw [hr] at hw
  have hs (k : ℤ) (x : ZMod n) :
      ((v:ℤ)*k,x)∈Γ ↔ (r:ZMod Q)*(x.val:ZMod Q) = (k:ZMod Q) := by
    have hm := Γ.zsmul_mem hw (x.val:ℤ)
    simp only [Prod.smul_mk,zsmul_eq_mul,Int.cast_natCast,Int.cast_id,mul_one,ZMod.natCast_zmod_val] at hm
    have hsub {a b : ℤ × ZMod n} (hb : b∈Γ) : a∈Γ ↔ a-b∈Γ := by
      exact ⟨fun ha => Γ.sub_mem ha hb,fun hab => by simpa using Γ.add_mem hab hb⟩
    rw [hsub hm]
    rw [Prod.mk_sub_mk,sub_self,show (v:ℤ)*k-↑x.val*(v*r)=v*(k-r*↑x.val) by ring,he,
      ← ZMod.intCast_eq_intCast_iff_dvd_sub,Int.cast_mul,Int.cast_natCast]
  have hunit : (r:ZMod Q)*(y.val:ZMod Q)=1 := by
    simpa only [Int.cast_one] using (hs 1 y).mp (by simpa using hy)
  let uq := Units.mkOfMulEqOne _ _ hunit
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective hQ uq
  have hcast (x : ZMod n) : proj hQ (u.val*x) = (r:ZMod Q)*(x.val:ZMod Q) := by
    change ZMod.castHom hQ (ZMod Q) (u.val*x) = _
    have hx : ZMod.castHom hQ (ZMod Q) x=(x.val:ZMod Q) := by
      simpa only [ZMod.natCast_zmod_val] using (map_natCast (ZMod.castHom hQ (ZMod Q)) x.val)
    rw [map_mul,hx]
    change (ZMod.unitsMap hQ u).val * _ = _
    rw [hu]
    rfl
  refine ⟨v,Q,vp,hvd,hQ,u,?_⟩
  intro a x
  simp_rw [hcast,← hs]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (hproj a).mpr ⟨x,h⟩
    exact ⟨k,hk,hk ▸ h⟩
  · rintro ⟨k,rfl,hk⟩
    exact hk

end
end A002956.Shape
