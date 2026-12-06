import A002956.StabilizeGreedy
namespace A002956.Shape
open Finset
noncomputable section
variable {α G : Type*} [DecidableEq α] [AddCommGroup G]
  {w : α → ℤ} {t : α → G} {A B Y : Finset α} {u v : ℤ} {d m L : ℕ} {y z : G}
  {H : AddSubgroup G} {Γ : AddSubgroup (ℤ × G)}

def FullRun (w : α → ℤ) (t : α → G) (H : AddSubgroup G) (A : Finset α)
    (u : ℤ) (z : G) (d m : ℕ) : Prop :=
  ∀ k : ℕ, k≤m → ∀ r : G, r-z ∈ H → ∃ U ⊆ A, U.Nonempty ∧
    (∑ i ∈ U, w i) = u+(d:ℤ)*k ∧ (∑ i ∈ U, t i) = r

theorem lift_run {c : G ⧸ H} (ap : Run w (fun i => QuotientAddGroup.mk' H (t i)) A u c d m)
    (vert : ∀ h ∈ H, ∃ V ⊆ B, (∑ i ∈ V, w i) = v ∧ (∑ i ∈ V, t i) = y+h)
    (apart : Disjoint A B) :
    ∃ z, FullRun w t H (A ∪ B) (u+v) z d m := by
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk'_surjective H c
  refine ⟨a+y,?_⟩
  intro k hk r hr
  obtain ⟨U,hU,ne,hs,ht⟩ := ap k hk
  rw [← map_sum,← ha] at ht
  have hd : (∑ i ∈ U,t i)-a ∈ H := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' H _ = 0
    rw [map_sub,ht,sub_self]
  obtain ⟨V,hV,hv,hh⟩ := vert _ (H.sub_mem hr hd)
  have hu := Disjoint.mono hU hV apart
  refine ⟨U ∪ V,union_subset_union hU hV,ne.mono subset_union_left,?_,?_⟩
  · rw [sum_union hu,hs,hv]; ring
  · rw [sum_union hu,hh]; abel

def cyl (H : AddSubgroup G) (d : ℕ) : ℤ × G →+ ZMod d × (G ⧸ H) where
  toFun p := (p.1,QuotientAddGroup.mk' H p.2)
  map_zero' := by simp
  map_add' := by intro a b; simp

theorem cyl_surj (H : AddSubgroup G) (d : ℕ) : Function.Surjective (cyl H d) := by
  rintro ⟨a,b⟩
  obtain ⟨x,hx⟩ := ZMod.intCast_surjective a
  obtain ⟨y,hy⟩ := QuotientAddGroup.mk'_surjective H b
  exact ⟨(x,y),Prod.ext hx hy⟩

theorem cyl_kernel {a : ℤ} {b : G} :
    cyl H d (a,b) = 0 ↔ (d:ℤ) ∣ a ∧ b ∈ H := by
  change ((a : ZMod d), (b : G ⧸ H)) = ((0 : ZMod d),(0 : G ⧸ H)) ↔ _
  rw [Prod.mk.injEq,ZMod.intCast_zmod_eq_zero_iff_dvd,QuotientAddGroup.eq_zero_iff]

omit [DecidableEq α] in
theorem sum_point (w : α → ℤ) (t : α → G) (V : Finset α) :
    ∑ i ∈ V, (w i,t i) = (∑ i ∈ V,w i, ∑ i ∈ V,t i) :=
  Prod.ext (by rw [Prod.fst_sum]) (by rw [Prod.snd_sum])

omit [DecidableEq α] in
theorem full_in (ap : FullRun w t H A u z d m)
    (points : ∀ i ∈ A, (w i,t i) ∈ Γ) (k : ℕ) (hk : k≤m) (r : G) (hr : r-z∈H) :
    (u+(d:ℤ)*k,r) ∈ Γ := by
  obtain ⟨U,hU,_,he,hf⟩ := ap k hk r hr
  rw [← he,← hf,← sum_point]
  exact Γ.sum_mem (fun i hi => points i (hU hi))

omit [DecidableEq α] in
theorem ker_le (ap : FullRun w t H A u z d m)
    (points : ∀ i ∈ A, (w i,t i) ∈ Γ) (hm : 1≤m) :
    (cyl H d).ker ≤ Γ := by
  have origin : (u,z) ∈ Γ := by
    simpa using full_in ap points 0 (by omega) z (by rw [sub_self]; exact H.zero_mem)
  have next : (u+(d:ℤ),z) ∈ Γ := by
    simpa using full_in ap points 1 hm z (by rw [sub_self]; exact H.zero_mem)
  have horiz : ((d:ℤ),(0:G)) ∈ Γ := by
    simpa [Prod.mk_sub_mk] using Γ.sub_mem next origin
  rintro ⟨x,b⟩ hx
  obtain ⟨⟨k,rfl⟩,hb⟩ := cyl_kernel.mp hx
  have base : (u,b+z) ∈ Γ := by
    simpa using full_in ap points 0 (by omega) (b+z) (by simpa using hb)
  have vert : ((0:ℤ),b) ∈ Γ := by simpa [Prod.mk_sub_mk] using Γ.sub_mem base origin
  simpa [Prod.smul_mk,zsmul_eq_mul,mul_comm] using Γ.add_mem (Γ.zsmul_mem horiz k) vert

end
end A002956.Shape
