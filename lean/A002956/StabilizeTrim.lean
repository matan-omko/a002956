import A002956.StabilizeLift

namespace A002956.Shape
open Finset
noncomputable section

variable {α G : Type*} [DecidableEq α] [AddCommGroup G]
  {w : α → ℤ} {t : α → G} {A B Y : Finset α} {u : ℤ} {d m L : ℕ} {z : G}
  {H : AddSubgroup G} {Γ : AddSubgroup (ℤ × G)}

def Fills (w : α → ℤ) (t : α → G) (C : Finset α)
    (Γ : AddSubgroup (ℤ × G)) (a b : ℤ) : Prop :=
  ∀ x : ℤ, a≤x → x≤b → ∀ r : G, (x,r) ∈ Γ →
    ∃ U ⊆ C, U.Nonempty ∧ (∑ i ∈ U, w i) = x ∧ (∑ i ∈ U, t i) = r

omit [DecidableEq α] in
theorem bounded_coord (w : α → ℤ) (A : Finset α) (L : ℕ)
    (hw : ∀ i ∈ A, |w i| ≤ L) :
    |∑ i ∈ A, w i| ≤ (A.card:ℤ)*L := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s:=A) (f:=fun i => |w i|) (g:=fun _ => (L:ℤ)) hw

omit [DecidableEq α] in
theorem point_trim (ap : FullRun w t H A u z d m) (hd : 0<d)
    (x : ℤ) (hx : u≤x) (hx' : x≤u+(d:ℤ)*m) (r : G)
    (hk : (x,r)-(u,z) ∈ (cyl H d).ker) :
    ∃ U ⊆ A, U.Nonempty ∧ (∑ i ∈ U, w i) = x ∧ (∑ i ∈ U, t i) = r := by
  change cyl H d (x-u,r-z) = 0 at hk
  obtain ⟨⟨k,he⟩,hr⟩ := cyl_kernel.mp hk
  have hd' : (0:ℤ)<d := by exact_mod_cast hd
  have hp : 0≤k := by
    apply le_of_mul_le_mul_left _ hd'
    rw [mul_zero,← he]
    omega
  have hk' : k≤m := by
    apply le_of_mul_le_mul_left _ hd'
    rw [← he]
    omega
  obtain ⟨U,hU,ne,hw,ht⟩ := ap k.toNat (by omega) r hr
  rw [Int.toNat_of_nonneg hp,← he] at hw
  exact ⟨U,hU,ne,by omega,ht⟩

variable {K : AddSubgroup (ZMod d × (G ⧸ H))}

theorem fill_stable (ap : FullRun w t H A u z d m) (hd : 0<d)
    {E : Finset α} (sep : Disjoint A E)
    (small : E.card≤d*H.index) (hw : ∀ i ∈ E, |w i| ≤ L)
    (members : ∀ x ∈ K, ∃ V ⊆ E, ∑ i ∈ V, cyl H d (w i,t i) = x)
    (origin : (u,z)∈K.comap (cyl H d)) :
    Fills w t (A ∪ E) (K.comap (cyl H d))
      (u+↑(d*H.index*L : ℕ)) (u+(d:ℤ)*m-↑(d*H.index*L : ℕ)) := by
  intro x hx hx' r hr
  obtain ⟨V,hV,he⟩ := members _ (K.sub_mem (AddSubgroup.mem_comap.mp hr)
    (AddSubgroup.mem_comap.mp origin))
  rw [← map_sum,← map_sub] at he
  have hi : (x-(∑ i∈V,w i),r-(∑ i∈V,t i))-(u,z) ∈ (cyl H d).ker := by
    rw [show (x-(∑ i∈V,w i),r-(∑ i∈V,t i)) = (x,r)-∑ i∈V,(w i,t i) by
          rw [sum_point]; rfl,sub_right_comm]
    change cyl H d _ = 0
    rw [map_sub,he,sub_self]
  have hb : |∑ i ∈ V, w i| ≤ ↑(d*H.index*L : ℕ) := by
    apply (bounded_coord w V L (fun i h => hw i (hV h))).trans
    exact_mod_cast Nat.mul_le_mul_right L ((card_le_card hV).trans small)
  obtain ⟨_,_⟩ := abs_le.mp hb
  obtain ⟨U,hU,ne,hu,ht⟩ := point_trim ap hd _ (by omega) (by omega) _ hi
  have dis := Disjoint.mono hU hV sep
  exact ⟨U ∪ V,union_subset_union hU hV,ne.mono subset_union_left,
    by rw [sum_union dis,hu,sub_add_cancel],by rw [sum_union dis,ht,sub_add_cancel]⟩

omit [DecidableEq α] in
theorem preimage_le (ap : FullRun w t H A u z d m) (hm : 1≤m)
    {E : Finset α} (pa : ∀ i ∈ A, (w i,t i) ∈ Γ) (pe : ∀ i ∈ E, (w i,t i) ∈ Γ)
    (members : ∀ x ∈ K, ∃ V ⊆ E, ∑ i ∈ V, cyl H d (w i,t i) = x) :
    K.comap (cyl H d) ≤ Γ := by
  intro x hx
  obtain ⟨V,hV,he⟩ := members _ (AddSubgroup.mem_comap.mp hx)
  rw [← map_sum] at he
  have ha : x-∑ i ∈ V,(w i,t i) ∈ (cyl H d).ker := by
    change cyl H d _ = 0
    rw [map_sub,he,sub_self]
  have hs : ∑ i ∈ V,(w i,t i) ∈ Γ := Γ.sum_mem (fun i hi => pe i (hV hi))
  simpa using Γ.add_mem (ker_le ap pa hm ha) hs

theorem cyl_card [Finite G] {d : ℕ} [NeZero d] (H : AddSubgroup G) :
    Nat.card (ZMod d × (G ⧸ H)) = d*H.index := by
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=ZMod d),ZMod.card,H.index_eq_card]

theorem trimmed_width [Finite G] (hd : 0<d) (hm : 10*H.index*(L+1)<m) (u : ℤ) :
    2*((L:ℤ)+1)+2*d < (u+(d:ℤ)*m-↑(d*H.index*L : ℕ)) - (u+↑(d*H.index*L : ℕ)) := by
  have hi : 1≤H.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have h1 : 1≤d*H.index := Nat.mul_pos hd hi
  have h2 := Nat.mul_le_mul_right L h1
  have h3 := Nat.le_mul_of_pos_right d hi
  have h4 := Nat.mul_lt_mul_of_pos_left hm hd
  have eq : d*(10*H.index*(L+1))=10*(d*H.index*L)+10*(d*H.index) := by ring
  rw [eq] at h4
  rw [← Nat.cast_mul d m]
  omega

end
end A002956.Shape
