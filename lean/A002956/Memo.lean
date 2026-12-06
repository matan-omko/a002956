import A002956.Basic
import Mathlib.Data.Multiset.OrderedMonoid
import Mathlib.Data.Multiset.UnionInter
import A002956.Reflect
import Mathlib.GroupTheory.OrderOfElement

namespace A002956.Memo

variable {G : Type*} [AddCommGroup G]

/-- A legal prefix from a state with forbidden sum predicate V. -/
def Avoid (V : G → Prop) (S : Multiset G) :=
  ∀ T : Multiset G, T ≤ S → T ≠ 0 → ¬ V T.sum

/-- The whole completion reaches the target. Only nonempty proper parts
are tested against the forbidden set. -/
def Closes (V : G → Prop) (c : G) (E : Multiset G) :=
  E ≠ 0 ∧ E.sum = c ∧ ∀ T : Multiset G, T < E → T ≠ 0 → ¬ V T.sum

def Free (S : Multiset G) := Avoid (· = 0) S

def Atom (S : Multiset G) := Closes (· = 0) 0 S

/-- Advance the mask by all subset sums of the new prefix. -/
def extend (V : G → Prop) (S : Multiset G) (x : G) :=
  ∃ T : Multiset G, T ≤ S ∧ V (T.sum + x)

end A002956.Memo

namespace A002956.Memo
open Reflect
variable {G : Type*} [AddCommGroup G] {V : G → Prop} {c : G} {S E : Multiset G}

omit [AddCommGroup G] in
theorem split_part {W : Multiset G} (h : W ≤ S+E) :
    ∃ A ≤ S, ∃ B ≤ E, W = A+B := by
  classical
  exact ⟨W-E,Multiset.sub_le_iff_le_add.mpr h,W ∩ E,Multiset.inter_le_right,
    (Multiset.sub_add_inter W E).symm⟩

theorem extend_symm (h : Symm V c) (S : Multiset G) :
    Symm (extend V S) (c-S.sum) := by
  apply symm_of_imp
  rintro x ⟨A,ha,hv⟩
  obtain ⟨B,rfl⟩ := Multiset.le_iff_exists_add.mp ha
  exact ⟨B,le_add_self,by
    rw [Multiset.sum_add,show B.sum+(c-(A.sum+B.sum)-x)=c-(A.sum+x) by abel]
    exact (h _).mp hv⟩

/-- A block of letters may be consumed before a recursive search. Complement
symmetry handles a forbidden part using the entire remaining suffix. -/
theorem split (hv : Symm V c) (he : E ≠ 0) :
    Closes V c (S+E) ↔ Avoid V S ∧ Closes (extend V S) (c-S.sum) E := by
  have ep : 0<E := lt_of_le_of_ne (Multiset.zero_le _) (Ne.symm he)
  constructor
  · rintro ⟨_,hs,h⟩
    rw [Multiset.sum_add] at hs
    refine ⟨fun A ha hn => h A (ha.trans_lt (by simpa using add_lt_add_right ep S)) hn,
      he,by rw [←hs]; abel,?_⟩
    rintro B hb hn ⟨A,ha,hh⟩
    have hp : 0<B := lt_of_le_of_ne (Multiset.zero_le _) (Ne.symm hn)
    exact h (A+B) (add_lt_add_of_le_of_lt ha hb) (hp.trans_le le_add_self).ne'
      (by rwa [Multiset.sum_add])
  · rintro ⟨ha,_,hs,h⟩
    refine ⟨(ep.trans_le le_add_self).ne',by rw [Multiset.sum_add,hs]; abel,?_⟩
    intro W hw hn hit
    obtain ⟨A,hA,B,hB,rfl⟩ := split_part hw.le
    rw [Multiset.sum_add] at hit
    by_cases hb : B=0
    · subst B
      simp only [add_zero,Multiset.sum_zero] at hn hit
      exact ha A hA hn hit
    by_cases be : B=E
    · subst B
      obtain ⟨D,rfl⟩ := Multiset.le_iff_exists_add.mp hA
      have hd : D ≠ 0 := fun e => hw.ne (by rw [e,add_zero])
      apply ha D le_add_self hd
      rw [Multiset.sum_add] at hs
      rw [hs] at hit
      have hh := (hv _).mp hit
      rwa [show c-(A.sum+(c-(A.sum+D.sum)))=D.sum by abel] at hh
    exact h B (lt_of_le_of_ne hB be) hb ⟨A,hA,hit⟩

theorem atom_iff (he : E ≠ 0) :
    Atom (S+E) ↔ Free S ∧ Closes (forbidden S) (-S.sum) E := by
  have heq : extend (fun x : G => x=0) S = forbidden S := by
    funext x
    simp only [extend,forbidden,eq_neg_iff_add_eq_zero]
  have hv : Symm (fun x : G => x=0) 0 := by intro x; simp
  rw [Atom,split hv he,heq,zero_sub]
  rfl

theorem completion_iff (hs : Free S) (he : E ≠ 0) :
    Atom (S+E) ↔ Closes (forbidden S) (-S.sum) E :=
  (atom_iff he).trans (and_iff_right hs)

end A002956.Memo

namespace A002956.Memo
open Reflect

/-- Every part of a mapped multiset lifts, including when labels collide. -/
theorem lift_part {α β : Type*} (f : α → β) {E : Multiset α} {T : Multiset β}
    (h : T ≤ E.map f) : ∃ B ≤ E, B.map f = T := by
  classical
  induction E using Multiset.induction_on generalizing T with
  | empty =>
    rw [Multiset.map_zero,Multiset.le_zero] at h
    exact ⟨0,le_rfl,by simp [h]⟩
  | cons a E ih =>
    rw [Multiset.map_cons] at h
    by_cases hm : f a ∈ T
    · obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem hm
      obtain ⟨B,hB,rfl⟩ := ih ((Multiset.cons_le_cons_iff _).mp h)
      exact ⟨a ::ₘ B,Multiset.cons_le_cons _ hB,Multiset.map_cons _ _ _⟩
    · obtain ⟨B,hB,he⟩ := ih ((Multiset.le_cons_of_not_mem hm).mp h)
      exact ⟨B,hB.trans (Multiset.le_cons_self _ _),he⟩

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
  {V : G → Prop} {c : G} {d : H} {S : Multiset G} {E : Multiset H}

/-- Restrict both mask and target to a subgroup, or any injective additive map. -/
theorem closes_map (f : H →+ G) (hf : Function.Injective f) (hd : f d = c) :
    Closes V c (E.map f) ↔ Closes (fun x => V (f x)) d E := by
  subst c
  simp only [Closes,Ne,Multiset.map_eq_zero,←map_multiset_sum,hf.eq_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro h B hb hn
    rw [map_multiset_sum]
    exact h _ (Multiset.map_lt_map hb) (mt Multiset.map_eq_zero.mp hn)
  · intro h T ht hn
    obtain ⟨B,hb,rfl⟩ := lift_part f ht.le
    rw [←map_multiset_sum]
    exact h B (lt_of_le_of_ne hb (fun he => ht.ne (by rw [he])))
      (fun he => hn (by rw [he,Multiset.map_zero]))

theorem split_map (hv : Symm V c) (f : H →+ G) (hf : Function.Injective f)
    (hd : f d = c-S.sum) (he : E ≠ 0) :
    Closes V c (S + E.map f) ↔ Avoid V S ∧ Closes (fun x => extend V S (f x)) d E := by
  rw [split hv (mt Multiset.map_eq_zero.mp he),closes_map f hf hd]

theorem completion_map (hs : Free S) (f : H →+ G) (hf : Function.Injective f)
    (hd : f d = -S.sum) (he : E ≠ 0) :
    Atom (S + E.map f) ↔ Closes (fun x => forbidden S (f x)) d E := by
  rw [completion_iff hs (mt Multiset.map_eq_zero.mp he),closes_map f hf hd]

/-- The completion language of an alphabet only reads the mask at sums
of its parts. The set of queried sums need not itself be a subgroup. -/
theorem same_reads {A B : Multiset G} (ha : Free A) (hb : Free B) (hc : A.sum=B.sum)
    {F : Multiset G} (hne : F ≠ 0)
    (hm : ∀ T < F, T ≠ 0 → (forbidden A T.sum ↔ forbidden B T.sum)) :
    Atom (A+F) ↔ Atom (B+F) := by
  rw [completion_iff ha hne,completion_iff hb hne,hc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun T => forall_congr' fun ht => forall_congr' fun hn => not_congr (hm T ht hn)

end A002956.Memo

namespace A002956.Memo
open Reflect
noncomputable section
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
  {V : G → Prop} {c : G} {d : H} {S : Multiset G}

/-- P can impose any alphabet, length, or other restriction on the suffix. -/
abbrev Answers (V : G → Prop) (c : G) (P : Multiset G → Prop) :=
  {E : Multiset G // P E ∧ Closes V c E}

def count (V : G → Prop) (c : G) (P : Multiset G → Prop) := Nat.card (Answers V c P)

theorem finite_answers [Finite G] (h0 : V 0) (c : G) (P : Multiset G → Prop) :
    Finite (Answers V c P) := by
  classical
  have bound (E : Answers V c P) (x : G) : E.val.count x ≤ Nat.card G := by
    by_contra! hh
    let T := Multiset.replicate (Nat.card G) x
    have ht : T ≤ E.val := Multiset.le_count_iff_replicate_le.mp hh.le
    have hne : T ≠ E.val := by
      intro e
      rw [←e,show T = _ from rfl,Multiset.count_replicate_self] at hh
      exact lt_irrefl _ hh
    have hn : T ≠ 0 := by
      intro e
      have hc := congrArg Multiset.card e
      simp only [T,Multiset.card_replicate,Multiset.card_zero] at hc
      exact (Nat.card_pos (α:=G)).ne' hc
    exact E.property.2.2.2 T (lt_of_le_of_ne ht hne) hn
      (by simpa only [T,Multiset.sum_replicate,card_nsmul_eq_zero'] using h0)
  let code (E : Answers V c P) (x : G) : Fin (Nat.card G+1) :=
    ⟨E.val.count x,Nat.lt_succ_of_le (bound E x)⟩
  exact Finite.of_injective code fun E F h =>
    Subtype.ext (Multiset.count_injective (funext fun x => congrArg Fin.val (congrFun h x)))

/-- Replacing a whole prefix block by an emitted key is exact for every
subsequent suffix condition P. The prefix need only pass its own tests. -/
theorem split_count (hv : Symm V c) (hs : Avoid V S)
    (f : H →+ G) (hf : Function.Injective f) (hd : f d = c-S.sum)
    (P : Multiset H → Prop) :
    Nat.card {E : Multiset H // P E ∧ E ≠ 0 ∧ Closes V c (S + E.map f)} =
      count (fun x => extend V S (f x)) d P := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro E
  exact and_congr_right fun _ => ⟨fun h => ((split_map hv f hf hd h.1).mp h.2).2,
    fun h => ⟨h.1,(split_map hv f hf hd h.1).mpr ⟨hs,h⟩⟩⟩

theorem completion_count (hs : Free S) (f : H →+ G) (hf : Function.Injective f)
    (hd : f d = -S.sum) (P : Multiset H → Prop) :
    Nat.card {E : Multiset H // P E ∧ E ≠ 0 ∧ Atom (S + E.map f)} =
      count (fun x => forbidden S (f x)) d P := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro E
  exact and_congr_right fun _ => ⟨fun h => (completion_map hs f hf hd h.1).mp h.2,
    fun h => ⟨h.1,(completion_map hs f hf hd h.1).mpr h⟩⟩

/-- Canonicalize by any additive isomorphism, including a unit multiplier.
Restrictions on the alphabet must be transported along with the key. -/
theorem count_equiv (u : H ≃+ G) (hd : u d = c) {U : H → Prop}
    (hm : ∀ x, U x ↔ V (u x)) {P : Multiset H → Prop} {Q : Multiset G → Prop}
    (hp : ∀ E, P E ↔ Q (E.map u)) : count U d P = count V c Q := by
  let e : Multiset H ≃ Multiset G :=
    { toFun := Multiset.map u
      invFun := Multiset.map u.symm
      left_inv := fun E => by simp [Function.comp_def]
      right_inv := fun E => by simp [Function.comp_def] }
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e
  intro E
  change P E ∧ Closes U d E ↔ Q (E.map u) ∧ Closes V c (E.map u.toAddMonoidHom)
  rw [closes_map u.toAddMonoidHom u.injective hd,hp E]
  have h : U = fun x => V (u.toAddMonoidHom x) := funext fun x => propext (hm x)
  rw [h]

/-- Only entries actually queried by proper parts of eligible suffixes matter. -/
theorem count_congr {U : G → Prop} {P : Multiset G → Prop}
    (h : ∀ E, P E → E.sum=c → ∀ T < E, T ≠ 0 → (U T.sum ↔ V T.sum)) :
    count U c P = count V c P := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro E
  exact and_congr_right fun hp => and_congr_right fun _ => and_congr_right fun hs =>
    forall_congr' fun T => forall_congr' fun ht => forall_congr' fun hn =>
      not_congr (h E hp hs T ht hn)

end
end A002956.Memo
