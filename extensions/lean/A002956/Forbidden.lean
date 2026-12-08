import A002956.LiftedParts

namespace A002956.LiftedParts
open Records
noncomputable section

variable {n q b : ℕ}

/-- An inverse residue of the fixed nonpositive part of an atom. -/
structure Aim (n q b : ℕ) where
  t : Fin n
  residue : t.val % q = b
  pos : 0 < b
  room : b+2 < q

namespace Aim
variable (z : Aim n q b)
abbrev Idx (b : ℕ) := Fin (b/2+1)
theorem lower : b ≤ z.t.val := by
  simpa only [z.residue] using Nat.mod_le z.t.val q

def left (j : Idx b) : Fin n := ⟨j.val,by have := z.lower; have := z.pos; have := z.t.isLt; omega⟩
def right (j : Idx b) : Fin n := ⟨z.t.val-j.val,lt_of_le_of_lt (Nat.sub_le _ _) z.t.isLt⟩

def block (j : Idx b) : Counts n :=
  Pi.single (z.left j) (if j.val=0 then 0 else 1) + Pi.single (z.right j) 1

theorem right_mod (j : Idx b) : (z.right j).val % q = b-j.val := by
  have h := Nat.mod_add_div z.t.val q
  rw [z.residue] at h
  have lo := z.pos
  have hi := z.room
  change (z.t.val-j.val)%q=_
  rw [show z.t.val-j.val = (b-j.val)+q*(z.t.val/q) by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem left_mod (j : Idx b) : (z.left j).val % q = j.val :=
  Nat.mod_eq_of_lt (by have := z.room; dsimp [left]; omega)

theorem block_weight (j : Idx b) : weight (z.block j) = z.t.val := by
  rw [block,weight_add,weight_single,weight_single]
  have := z.lower
  have := z.pos
  dsimp [left,right]
  split <;> simp <;> omega

theorem mass_single (i : Fin n) (d : ℕ) :
    Packets.mass (size q) (Pi.single i d) = size q i * d := by
  simp [Packets.mass,Pi.single_apply,mul_ite,Finset.sum_ite_eq']

theorem block_mass (j : Idx b) : Packets.mass (size q) (z.block j) = b := by
  have add (v w : Counts n) : Packets.mass (size q) (v+w) =
      Packets.mass (size q) v + Packets.mass (size q) w := by
    simp [Packets.mass,mul_add,Finset.sum_add_distrib]
  rw [block,add,mass_single,mass_single]
  have := z.pos
  simp only [size,z.left_mod,z.right_mod]
  split_ifs <;> simp <;> omega

theorem support (j : Idx b) (i : Fin n) (hi : z.block j i ≠ 0) :
    i.val%q = j.val ∨ i.val%q = b-j.val := by
  by_cases hl : i=z.left j
  · exact .inl (hl ▸ z.left_mod j)
  by_cases hr : i=z.right j
  · exact .inr (hr ▸ z.right_mod j)
  simp [block,Pi.single_eq_of_ne hl,Pi.single_eq_of_ne hr] at hi

theorem disjoint (j k : Idx b) (i : Fin n) (hj : j≠k) (hi : z.block j i≠0) :
    z.block k i=0 := by
  by_contra h
  apply hj
  apply Fin.ext
  have := z.support j i hi
  have := z.support k i h
  omega

theorem free (j : Idx b) (i : Fin n) (hi : b < i.val%q) : z.block j i=0 := by
  by_contra h
  have := z.support j i h
  omega

theorem avoid {a : Local n q b} (hz : n ∣ weight (rest q a.val.val) + z.t.val) :
    Packets.avoids z.block (positive q a.val.val) := by
  intro j
  by_contra! h
  have le : rest q a.val.val + z.block j ≤ a.val.val :=
    (add_le_add le_rfl (show z.block j ≤ positive q a.val.val from h)).trans_eq (split q a.val.val)
  have nz : rest q a.val.val + z.block j ≠ 0 := by
    intro he
    have hh := congrArg weight he
    rw [weight_add,z.block_weight] at hh
    have w0 : weight (0 : Counts n)=0 := by simp [weight]
    have := z.lower
    have := z.pos
    omega
  have eq := a.val.property.2.2 _ le nz (by rw [weight_add,z.block_weight]; exact hz)
  have same : z.block j = positive q a.val.val := add_left_cancel (eq.trans (split q a.val.val).symm)
  have bad := z.block_mass j
  rw [same,positive_mass a] at bad
  have := z.room
  omega

end Aim

theorem aim_exists (hn : 0<n) (hd : q∣n) (hb : 0<b) (hroom : b+2<q)
    (a : Local n q b) :
    ∃ z : Aim n q b, n ∣ weight (rest q a.val.val) + z.t.val := by
  letI : NeZero n := ⟨hn.ne'⟩
  let m := rest q a.val.val
  let u : ZMod n := -(weight m : ZMod n)
  have eq : (weight m : ZMod q) = -(b:ZMod q) := by
    have hh : signedTotal q m = -(b:ℤ) := rest_signed a
    rw [signed_eq_weight] at hh
    have h := congrArg (fun x : ℤ => (x:ZMod q)) hh
    simpa using h
  have red : (u.val:ZMod q) = (b:ZMod q) := by
    have h := congrArg (ZMod.castHom hd (ZMod q)) (ZMod.natCast_zmod_val u)
    rw [map_natCast] at h
    unfold u at h
    rw [map_neg,map_natCast,eq,neg_neg] at h
    exact h
  have hr : u.val%q = b := by
    simpa only [Nat.mod_eq_of_lt (show b<q by omega)] using
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp red
  refine ⟨⟨⟨u.val,u.val_lt⟩,hr,hb,hroom⟩,?_⟩
  change n ∣ weight m + u.val
  rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,Nat.cast_add,ZMod.natCast_zmod_val]
  exact add_neg_cancel _

abbrev Fiber (q b : ℕ) (m : Counts n) := {a : Local n q b // rest q a.val.val = m}

def shiftedSize (q b M : ℕ) := q+b+(b+1)*(b+1)+M*((b/2+1)*b)

theorem pos_inj {m : Counts n} {x y : Fiber q b m}
    (e : positive q x.val.val.val = positive q y.val.val.val) : x=y := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  have hr := x.property.trans y.property.symm
  exact (split q x.val.val.val).symm.trans ((congrArg₂ (· + ·) hr e).trans (split q y.val.val.val))

/-- For each fixed kernel multiset and negative multiset, the inverse residue
forces 1 + floor(b/2) independent prohibitions on the positive part types. -/
theorem fiber_bound {g : ℕ} (hn : n=g*q) (hg : 0<g) (hb : 0<b) (hroom : b+2<q)
    (m : Counts n) (M : ℕ) :
    Nat.card (Fiber q b m) * (M+1)^(b/2+1) ≤ partitions g (shiftedSize q b M) := by
  classical
  have hq : 0<q := by omega
  have hqn : q≤n := hn.symm ▸ Nat.le_mul_of_pos_left q hg
  have hd : q∣n := hn.symm ▸ dvd_mul_left q g
  by_cases h : Nonempty (Fiber q b m)
  · obtain ⟨a⟩ := h
    obtain ⟨z,hz⟩ := aim_exists (by omega) hd hb hroom a.val
    rw [a.property] at hz
    have key (x : Fiber q b m) : Packets.avoids z.block (positive q x.val.val.val) :=
      z.avoid (a:=x.val) (by rw [x.property]; exact hz)
    let enc (x : Fiber q b m) :
        {v : Packets.Level (@size n q) (q+b) // Packets.avoids z.block v.val} :=
      ⟨⟨positive q x.val.val.val, positive_mass x.val⟩,key x⟩
    have hw (i : Fin n) := (size_bounds hq i).1
    letI := Packets.finite_level hw (q+b)
    have inj : Function.Injective enc := by
      intro x y he
      exact pos_inj (congrArg (fun p => p.val.val) he)
    have hcard := Nat.card_le_card_of_injective enc inj
    let i : Fin n := ⟨b+1,by omega⟩
    let j : Fin n := ⟨b+2,by omega⟩
    have hi : i.val%q=b+1 := Nat.mod_eq_of_lt (by dsimp [i]; omega)
    have hj : j.val%q=b+2 := Nat.mod_eq_of_lt hroom
    have hh := Packets.two_spare_sizes (s:=q+b) (J:=b+1) (M:=M) (size q) hw z.block
      z.disjoint i j (by simp [size,hi]) (by simp [size,hj])
      (fun k => z.free k i (by omega)) (fun k => z.free k j (by omega))
    have hm : (∑ k, Packets.mass (size q) (z.block k)) = (b/2+1)*b := by
      simp [z.block_mass,Aim.Idx]
    rw [hm] at hh
    exact (Nat.mul_le_mul_right _ hcard).trans (hh.trans
      (level_le_partitions hq hn (by omega)))
  · letI : IsEmpty (Fiber q b m) := not_nonempty_iff.mp h
    simp

end
end A002956.LiftedParts
