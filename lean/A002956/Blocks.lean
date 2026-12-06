import A002956.Recolor

namespace A002956.Balance
open Finset
noncomputable section
variable {g q b r : ℕ}

theorem quotient_dvd (v : Pool g b q) : q ∣ weight v.val := by
  have h := v.property.total
  rw [signed_eq_weight] at h
  apply Int.natCast_dvd_natCast.mp
  exact ⟨1+∑ i, (turns q i.val:ℤ)*v.val i,by linarith⟩

namespace Pairs
variable (p : Pairs g q b r)

def Good (v : Pool g b q) := ∃ j, p.Active v.val j
abbrev Full := {v : Pool g b q // p.Good v}
abbrev Valid := {v : p.Full // g*q ∣ weight v.val.val}

def pick (v : p.Full) := Classical.choose v.property

theorem picked (v : p.Full) : p.Active v.val.val (p.pick v) :=
  Classical.choose_spec v.property

def move (v : p.Full) (k : Fin g) : p.Full :=
  ⟨⟨p.paint v.val.val (p.pick v) k,p.paint_ok v.val _ (p.picked v) k⟩,
    by change ∃ j, p.Active (p.paint _ _ _) j
       rw [p.active_paint _ _ (p.picked v)]
       exact v.property⟩

theorem same (v : p.Full) (k : Fin g) : p.pick (p.move v k)=p.pick v := by
  let f (P : {P : Fin r → Prop // ∃ i, P i}) := Classical.choose P.property
  change f ⟨p.Active (p.move v k).val.val,(p.move v k).property⟩ = f ⟨p.Active v.val.val,v.property⟩
  apply congrArg f
  exact Subtype.ext (p.active_paint _ _ (p.picked v) k)

def slot (hg : 0<g) (v : p.Full) : Fin g :=
  ⟨p.tag v.val.val (p.pick v),Nat.mod_lt _ hg⟩

theorem move_slot (hg : 0<g) (v : p.Full) : p.move v (p.slot hg v)=v :=
  Subtype.ext (Subtype.ext (p.reset v.val.val (p.pick v) hg))

theorem slot_move (hg : 0<g) (v : p.Full) (k : Fin g) : p.slot hg (p.move v k)=k := by
  apply Fin.ext
  change p.tag (p.move v k).val.val (p.pick (p.move v k))=k.val
  rw [p.same]
  exact p.tag_paint _ _ _

theorem move_move (v : p.Full) (k l : Fin g) : p.move (p.move v k) l=p.move v l := by
  apply Subtype.ext
  apply Subtype.ext
  change p.paint (p.move v k).val.val (p.pick (p.move v k)) l = _
  rw [p.same]
  exact p.repaint _ _ (p.picked v) k l

theorem unique_slot (hg : 0<g) (hq : 0<q) (v : p.Valid) (k : Fin g)
    (h : g*q ∣ weight (p.move v.val k).val.val) : k=p.slot hg v.val := by
  have e : weight (p.move v.val k).val.val + (p.slot hg v.val).val*q =
      weight v.val.val.val + k.val*q := p.paint_weight _ _ (p.picked v.val) k
  have he : weight (p.move v.val k).val.val ≡ weight v.val.val.val [MOD g*q] :=
    (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr v.property).symm
  have hmod := Nat.ModEq.mul_right_cancel' hq.ne' (he.add_left_cancel (c:=(p.slot hg v.val).val*q) (d:=k.val*q) (by rw [e]))
  exact Fin.ext (hmod.eq_of_lt_of_lt (p.slot hg v.val).isLt k.isLt).symm

theorem has_slot (hg : 0<g) (v : p.Full) : ∃ k, g*q ∣ weight (p.move v k).val.val := by
  letI : NeZero g := ⟨hg.ne'⟩
  obtain ⟨w,hw⟩ := quotient_dvd v.val
  let t := (p.slot hg v).val
  let k := (ZMod.finEquiv g).symm ((t:ZMod g)-w)
  have hk : (k.val:ZMod g)=(t:ZMod g)-w := by
    rw [Records.nat_eq_finEquiv]
    exact (ZMod.finEquiv g).apply_symm_apply _
  have hmod : w+k.val ≡ t [MOD g] := by
    rw [Nat.ModEq,← ZMod.natCast_eq_natCast_iff',Nat.cast_add,hk]
    abel
  have e : weight (p.move v k).val.val + t*q = (w+k.val)*q := by
    apply (p.paint_weight _ _ (p.picked v) k).trans
    rw [hw]
    ring
  refine ⟨k,Nat.modEq_zero_iff_dvd.mp ?_⟩
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n:=g*q) (t*q))
  rw [zero_add,e]
  exact hmod.mul_right' q

theorem full_card (hg : 0<g) (hq : 0<q) :
    Nat.card p.Full = Nat.card p.Valid * g := by
  let f (z : p.Valid × Fin g) := p.move z.1.val z.2
  have hi : Function.Injective f := by
    rintro ⟨v,k⟩ ⟨w,l⟩ he
    change p.move v.val k=p.move w.val l at he
    have ew : p.move v.val (p.slot hg w.val)=w.val := by
      rw [← p.move_move v.val k,he,p.move_move,p.move_slot]
    have eq := p.unique_slot hg hq v (p.slot hg w.val) (by rw [ew]; exact w.property)
    rw [eq,p.move_slot] at ew
    have ek := congrArg (p.slot hg) he
    rw [p.slot_move,p.slot_move] at ek
    exact Prod.ext (Subtype.ext ew) ek
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨k,hk⟩ := p.has_slot hg v
    exact ⟨(⟨p.move v k,hk⟩,p.slot hg v),(p.move_move _ _ _).trans (p.move_slot hg v)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Nat.card_prod,Nat.card_eq_fintype_card (α:=Fin g),Fintype.card_fin]

abbrev Partial := {v : Pool g b q // ¬p.Good v}

theorem discrepancy (hg : 0<g) (room : b<q) :
    |(localCount g b q:ℝ)-(freeCount g b q:ℝ)/g| ≤ Nat.card p.Partial := by
  classical
  have hq : 0<q := by omega
  letI := finite_pool hg hq b
  let L := {v : Pool g b q // g*q∣weight v.val}
  let test (a : L) := p.Good a.val
  let valid : {a : L // test a} ≃ p.Valid :=
    ⟨fun a => ⟨⟨a.val.val,a.property⟩,a.val.property⟩,
     fun v => ⟨⟨v.val.val,v.property⟩,v.val.property⟩,fun _ => rfl,fun _ => rfl⟩
  let f (a : {a : L // ¬test a}) : p.Partial := ⟨a.val.val,a.property⟩
  have few := Nat.card_le_card_of_injective f (show Function.Injective f from
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : p.Partial => z.val) h)))
  have eq : localCount g b q=Nat.card p.Valid+Nat.card {a : L // ¬test a} := by
    rw [local_card _ room,← Nat.card_congr valid,← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl test)).symm
  have e : freeCount g b q=Nat.card p.Valid*g+Nat.card p.Partial := by
    rw [← p.full_card hg hq,← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl p.Good)).symm
  have gp : 0<(g:ℝ) := by exact_mod_cast hg
  have le : (Nat.card {a : L // ¬test a}:ℝ) ≤ Nat.card p.Partial := by exact_mod_cast few
  have small : (Nat.card p.Partial:ℝ)/g ≤ Nat.card p.Partial :=
    div_le_self (by positivity) (by exact_mod_cast hg)
  rw [eq,e]
  push_cast
  rw [add_div,mul_div_cancel_right₀ _ gp.ne']
  apply abs_le.mpr
  constructor
  · linarith [show 0≤(Nat.card {a : L // ¬test a}:ℝ) by positivity]
  · linarith [show 0≤(Nat.card p.Partial:ℝ)/g by positivity]

end Pairs
end
end A002956.Balance
