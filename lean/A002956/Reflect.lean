import A002956.Enumeration

/-!
# Complementary subset sums and reflected memo masks

The center is the *negative* of the sum. No zero-free assumption is
needed for reflection. Pullback includes restriction to a subgroup as
well as relabelling by a group isomorphism.
-/

namespace A002956.Reflect
variable {G K : Type*} [AddCommGroup G] [AddCommGroup K]

def forbidden (S : Multiset G) (x : G) : Prop := ∃ T ≤ S, T.sum = -x

def Symm (V : G → Prop) (c : G) : Prop := ∀ x, V x ↔ V (c-x)

def update (V : G → Prop) (b x : G) : Prop := V x ∨ V (x+b)

theorem symm_of_imp {V : G → Prop} {c : G} (h : ∀ x, V x → V (c-x)) : Symm V c :=
  fun x => ⟨h x,fun hx => by simpa only [sub_sub_cancel] using h (c-x) hx⟩

theorem forbidden_symm (S : Multiset G) : Symm (forbidden S) (-S.sum) := by
  apply symm_of_imp
  rintro x ⟨T,hT,ht⟩
  obtain ⟨U,rfl⟩ := exists_add_of_le hT
  exact ⟨U,le_add_self,by rw [Multiset.sum_add,ht]; abel⟩

theorem forbidden_zero (S : Multiset G) : forbidden S 0 :=
  ⟨0,Multiset.zero_le _,by simp⟩

theorem blocked_symm {n : ℕ} (v : Counts n) : Symm (blocked v) (-(weight v : ZMod n)) := by
  apply symm_of_imp
  rintro x ⟨w,hw,ht⟩
  obtain ⟨u,rfl⟩ := exists_add_of_le hw
  exact ⟨u,le_add_self,by rw [weight_add,Nat.cast_add,ht]; abel⟩

variable {V : G → Prop} {c : G}

theorem Symm.center (h : Symm V c) (h0 : V 0) : V c := by
  simpa using (h 0).mp h0

theorem Symm.compl (h : Symm V c) : Symm (fun x => ¬V x) c :=
  fun x => not_congr (h x)

theorem Symm.pullback (h : Symm V c) (f : K →+ G) {d : K} (hd : f d = c) :
    Symm (fun x => V (f x)) d := by
  intro x
  dsimp only
  rw [map_sub,hd]
  exact h _

theorem Symm.restrict (h : Symm V c) (H : AddSubgroup G) (hc : c ∈ H) :
    Symm (fun x : H => V x.val) (⟨c,hc⟩ : H) :=
  h.pullback H.subtype rfl

theorem Symm.update (h : Symm V c) (b : G) : Symm (Reflect.update V b) (c-b) := by
  intro x
  unfold Reflect.update
  rw [h x,h (x+b),show c-b-x+b=c-x by abel,show c-b-x=c-(x+b) by abel,or_comm]

/-- Emit a projected child mask directly from two reads of the projected
parent. Only the *child* center is required to lie in the image of f. -/
theorem Symm.emit (h : Symm V c) (f : K →+ G) {b : G} {d : K}
    (hd : f d = c-b) (x : K) :
    Reflect.update V b (f x) ↔ V (f x) ∨ V (f (d-x)) := by
  rw [Reflect.update,map_sub,hd,h (f x+b),show c-b-f x=c-(f x+b) by abel]

theorem blocked_emit {n : ℕ} (v : Counts n) (i : Fin n) (f : K →+ ZMod n) {d : K}
    (hd : f d = -(weight v : ZMod n) - i.val) (x : K) :
    blocked (v+oneCopy i) (f x) ↔ blocked v (f x) ∨ blocked v (f (d-x)) := by
  rw [blocked_insert]
  exact (blocked_symm v).emit f hd x

end A002956.Reflect

/-!
# Two contiguous slices for the reflection x ↦ c − x

The orbit {0,c} is implicit. The smaller member of each other orbit
is stored, including each fixed point once. All indices below are
zero-based. The center satisfies 0 < c < h, where h is the group order.
-/

namespace A002956.Reflect

def width (h c : ℕ) := c/2 + (h-c)/2

def rep (c i : ℕ) := if i < c/2 then i+1 else c+1+(i-c/2)

def index (c x : ℕ) := if x < c then x-1 else c/2 + (x-c-1)

def mirror (h c x : ℕ) := if x ≤ c then c-x else h+c-x

def reps (h c : ℕ) := (Finset.range (width h c)).image (rep c)

variable {h c x i : ℕ}

theorem width_le (hc : c < h) : width h c ≤ h/2 := by
  unfold width
  omega

theorem rep_injective (c : ℕ) : Function.Injective (rep c) := by
  intro i j he
  unfold rep at he
  split_ifs at he <;> omega

theorem reps_card (h c : ℕ) : (reps h c).card = c/2 + (h-c)/2 := by
  rw [reps,Finset.card_image_of_injective _ (rep_injective c),Finset.card_range]
  rfl

theorem mem_reps (hc : c < h) :
    x ∈ reps h c ↔ x < h ∧ x ≠ 0 ∧ x ≠ c ∧ x ≤ mirror h c x := by
  rw [reps,Finset.mem_image]
  simp only [Finset.mem_range]
  unfold width mirror rep
  constructor
  · rintro ⟨j,hj,he⟩
    split_ifs at * <;> omega
  · intro hx
    refine ⟨index c x,?_⟩
    unfold index
    split_ifs at * <;> omega

theorem canonical (hc : c < h) (hx : x < h) (h0 : x ≠ 0) (hn : x ≠ c) :
    min x (mirror h c x) ∈ reps h c := by
  rw [mem_reps hc]
  unfold mirror
  split_ifs <;> omega

theorem index_rep (c i : ℕ) : index c (rep c i) = i := by
  unfold rep index
  split_ifs <;> omega

theorem rep_index (hr : x ∈ reps h c) :
    index c x < width h c ∧ rep c (index c x) = x := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
  rw [index_rep]
  exact ⟨Finset.mem_range.mp hj,rfl⟩

theorem val_mirror [NeZero h] (a b : ZMod h) :
    (a-b).val = mirror h a.val b.val := by
  unfold mirror
  split
  · next he => exact ZMod.val_sub he
  · next he =>
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    have hl : h+a.val-b.val < h := by omega
    simpa only [Nat.cast_sub (show b.val ≤ h+a.val by omega),Nat.cast_add,
      ZMod.natCast_self,zero_add,ZMod.natCast_zmod_val] using (ZMod.val_natCast_of_lt hl)

theorem Symm.canonical [NeZero h] {V : ZMod h → Prop} {a : ZMod h}
    (hv : Symm V a) (b : ZMod h) :
    V (↑(min b.val (mirror h a.val b.val)) : ZMod h) ↔ V b := by
  rw [← val_mirror]
  rcases le_total b.val (a-b).val with hle|hle
  · rw [min_eq_left hle,ZMod.natCast_zmod_val]
  · rw [min_eq_right hle,ZMod.natCast_zmod_val]
    exact (hv b).symm

end A002956.Reflect
