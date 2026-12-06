import A002956.Reflect
import A002956.Memo

/-!
# Lossless packing of a reflected forbidden mask into a single word

For subgroup order h ≤ 100 the low 50 bits hold the payload. The next
seven bits hold the nonzero closing residue. The ambient modulus,
search mode and other metadata are external to the key. Addition below
combines disjoint bit fields.
-/

namespace A002956.Reflect

def slice (M start len : ℕ) := (M >>> start) % 2^len

def payload (M h c : ℕ) :=
  2^(c/2) * slice M (c+1) ((h-c)/2) + slice M 1 (c/2)

def pack (M h c : ℕ) := 2^50 * c + payload M h c

def get (key h x : ℕ) : Bool :=
  let c := key / 2^50
  if x=0 ∨ x=c then true else key.testBit (index c (min x (mirror h c x)))

def Encodes {h : ℕ} (M : ℕ) (V : ZMod h → Prop) :=
  ∀ x : ZMod h, M.testBit x.val = true ↔ V x

variable {h c i M : ℕ}

theorem slice_lt (M s l : ℕ) : slice M s l < 2^l :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem slice_bit (M s : ℕ) {i l : ℕ} (hi : i < l) :
    (slice M s l).testBit i = M.testBit (s+i) := by
  rw [slice,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [hi]

theorem payload_lt (M h c : ℕ) : payload M h c < 2^(width h c) := by
  have hs := slice_lt M 1 (c/2)
  have hl := slice_lt M (c+1) ((h-c)/2)
  rw [payload,width,pow_add]
  calc
    _ < 2^(c/2) * (slice M (c+1) ((h-c)/2) + 1) := by rw [mul_add,mul_one]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ hl

theorem payload_bit (M : ℕ) (hi : i < width h c) :
    (payload M h c).testBit i = M.testBit (rep c i) := by
  rw [payload,Nat.testBit_two_pow_mul_add _ (slice_lt _ _ _),rep]
  unfold width at hi
  split
  · next he => rw [slice_bit _ _ he,add_comm 1 i]
  · next he => rw [slice_bit _ _ (show i-c/2 < (h-c)/2 by omega)]

theorem payload_fits (M : ℕ) (hh : h ≤ 100) (hc : c < h) : payload M h c < 2^50 :=
  (payload_lt M h c).trans_le (Nat.pow_le_pow_right (by decide)
    ((width_le hc).trans (by omega)))

theorem pack_center (M : ℕ) (hh : h ≤ 100) (hc : c < h) : pack M h c / 2^50 = c := by
  rw [pack,add_comm,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (payload_fits M hh hc),zero_add]

theorem pack_range (M : ℕ) (hh : h ≤ 100) (hc : c < h) (h0 : 0<c) :
    0 < pack M h c ∧ pack M h c < 2^57 := by
  have hp := payload_fits M hh hc
  unfold pack
  omega

theorem pack_bit (M : ℕ) (hh : h ≤ 100) (hc : c < h) (hi : i < width h c) :
    (pack M h c).testBit i = M.testBit (rep c i) := by
  have hu := width_le hc
  rw [pack,Nat.testBit_two_pow_mul_add _ (payload_fits M hh hc),if_pos (show i<50 by omega),
    payload_bit M hi]

variable [NeZero h] {V W : ZMod h → Prop} {a b : ZMod h}

theorem get_pack (hh : h ≤ 100) (hv : Symm V a) (h0 : V 0) (hm : Encodes M V)
    (x : ZMod h) : get (pack M h a.val) h x.val = true ↔ V x := by
  have ha := ZMod.val_lt a
  rw [get,pack_center M hh ha]
  split
  · next hx =>
    rcases hx with hx|hx
    · rw [(ZMod.val_eq_zero x).mp hx]
      simp [h0]
    · rw [ZMod.val_injective h hx]
      simp [hv.center h0]
  · next hx =>
    have hr := canonical ha (ZMod.val_lt x) (not_or.mp hx).1 (not_or.mp hx).2
    have hi := rep_index hr
    have hl := ((mem_reps ha).mp hr).1
    rw [pack_bit M hh ha hi.1,hi.2,← hv.canonical x]
    simpa only [ZMod.val_natCast_of_lt hl] using
      hm (↑(min x.val (mirror h a.val x.val)) : ZMod h)

/-- At fixed modulus, equal keys force equal centers and every forbidden
bit agrees. No assumption on out-of-range bits of the input masks is needed. -/
theorem pack_inj {N : ℕ} (hh : h ≤ 100) (hv : Symm V a) (h0 : V 0)
    (hm : Encodes M V) (hw : Symm W b) (h0' : W 0) (hn : Encodes N W)
    (he : pack M h a.val = pack N h b.val) : a = b ∧ V = W := by
  constructor
  · apply ZMod.val_injective h
    exact (pack_center M hh (ZMod.val_lt a)).symm.trans
      ((congrArg (· / 2^50) he).trans (pack_center N hh (ZMod.val_lt b)))
  · funext x
    apply propext
    rw [← get_pack hh hv h0 hm x,← get_pack hh hw h0' hn x,he]

end A002956.Reflect

/-!
# Direct emission without materializing a child mask

The parent is restricted to the subgroup in advance. It need not be
symmetric within that subgroup. For every stored child bit we read two
bits of this projected parent. The resulting word equals the regular
packing of the projected child, including when orbits have fixed points.
-/

namespace A002956.Reflect

def gather (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => 2^j * (if f j then 1 else 0) + gather f j

def emit (A h c : ℕ) :=
  2^50*c + gather (fun i =>
    let x := rep c i
    A.testBit x || A.testBit (mirror h c x)) (width h c)

theorem gather_lt (f : ℕ → Bool) (j : ℕ) : gather f j < 2^j := by
  induction j with
  | zero => simp [gather]
  | succ j ih => rw [gather,pow_succ]; split <;> omega

theorem gather_bit (f : ℕ → Bool) {i j : ℕ} (hi : i < j) :
    (gather f j).testBit i = f i := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [gather,Nat.testBit_two_pow_mul_add _ (gather_lt f j)]
    by_cases h : i < j
    · rw [if_pos h,ih h]
    · have e : i=j := by omega
      subst i
      rw [if_neg h,Nat.sub_self,Nat.testBit_zero]
      cases (f j) <;> decide

theorem eq_of_bits {v w k : ℕ} (hv : v < 2^k) (hw : w < 2^k)
    (he : ∀ i < k, v.testBit i = w.testBit i) : v=w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rcases lt_or_ge i k with hi|hi
  · exact he i hi
  · have hp := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) hi
    rw [Nat.testBit_lt_two_pow (hv.trans_le hp),Nat.testBit_lt_two_pow (hw.trans_le hp)]

variable {h M N : ℕ} [NeZero h]

omit [NeZero h] in
theorem rep_lt {c i : ℕ} (hc : c < h) (hi : i < width h c) : rep c i < h :=
  ((mem_reps hc).mp (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩)).1

theorem pack_eq_iff {V W : ZMod h → Prop} {a b : ZMod h} (hh : h ≤ 100)
    (hv : Symm V a) (h0 : V 0) (hm : Encodes M V)
    (hw : Symm W b) (h0' : W 0) (hn : Encodes N W) :
    pack M h a.val = pack N h b.val ↔ a=b ∧ V=W := by
  refine ⟨pack_inj hh hv h0 hm hw h0' hn,?_⟩
  rintro ⟨rfl,rfl⟩
  unfold pack
  congr 1
  apply eq_of_bits (payload_lt _ _ _) (payload_lt _ _ _)
  intro i hi
  rw [payload_bit M hi,payload_bit N hi,Bool.eq_iff_iff]
  have hl := rep_lt (ZMod.val_lt a) hi
  simpa only [ZMod.val_natCast_of_lt hl] using
    ((hm (rep a.val i : ZMod h)).trans (hn (rep a.val i : ZMod h)).symm)

variable {G : Type*} [AddCommGroup G] {V : G → Prop} {c b : G} {d : ZMod h}

theorem emit_eq_pack (hv : Symm V c) (f : ZMod h →+ G) (hd : f d = c-b)
    (hm : Encodes M (fun x => V (f x))) (hn : Encodes N (fun x => update V b (f x))) :
    emit M h d.val = pack N h d.val := by
  unfold emit pack
  congr 1
  apply eq_of_bits (gather_lt _ _) (payload_lt _ _ _)
  intro i hi
  rw [gather_bit _ hi,payload_bit N hi,Bool.eq_iff_iff]
  dsimp only
  rw [Bool.or_eq_true]
  let x : ZMod h := (rep d.val i : ℕ)
  have hx : x.val = rep d.val i := ZMod.val_natCast_of_lt (rep_lt (ZMod.val_lt d) hi)
  rw [← hx,← val_mirror,hm x,hm (d-x),hn x]
  exact (hv.emit f hd x).symm

end A002956.Reflect

/-!
# The packed word determines all continuation counts

The suffix predicate is fixed externally. It can encode alphabet, length
and any other conditions on the suffix. The semantic value below is a
cardinality, independent of how a particular implementation evaluates it.
-/

namespace A002956.Reflect
open Memo

noncomputable def value (key h : ℕ) (P : Multiset (ZMod h) → Prop) :=
  Memo.count (fun x : ZMod h => get key h x.val = true) ((key / 2^50 : ℕ) : ZMod h) P

variable {h M : ℕ} [NeZero h] {d : ZMod h}

theorem value_pack (hh : h ≤ 100) {U : ZMod h → Prop}
    (hu : Symm U d) (h0 : U 0) (hm : Encodes M U) (P : Multiset (ZMod h) → Prop) :
    value (pack M h d.val) h P = Memo.count U d P := by
  have he : (fun x : ZMod h => get (pack M h d.val) h x.val = true) = U :=
    funext fun x => propext (get_pack hh hu h0 hm x)
  rw [value,he,pack_center M hh (ZMod.val_lt d),ZMod.natCast_zmod_val]

variable {G : Type*} [AddCommGroup G] {S : Multiset G} {V : G → Prop} {c : G}

/-- Initial subgroup emission from a zero-sum-free prefix. -/
theorem packed_completions (hh : h ≤ 100) (hs : Free S)
    (f : ZMod h →+ G) (hf : Function.Injective f) (hd : f d = -S.sum)
    (hm : Encodes M (fun x => forbidden S (f x))) (P : Multiset (ZMod h) → Prop) :
    Nat.card {E : Multiset (ZMod h) // P E ∧ E ≠ 0 ∧ Atom (S + E.map f)} =
      value (pack M h d.val) h P := by
  rw [completion_count hs f hf hd]
  exact (value_pack hh ((forbidden_symm S).pullback f hd)
    (by simpa using forbidden_zero S) hm P).symm

/-- The same word format at all further splits in the subgroup chain. -/
theorem packed_split (hh : h ≤ 100) (hv : Symm V c) (h0 : V 0) (hs : Avoid V S)
    (f : ZMod h →+ G) (hf : Function.Injective f) (hd : f d = c-S.sum)
    (hm : Encodes M (fun x => extend V S (f x))) (P : Multiset (ZMod h) → Prop) :
    Nat.card {E : Multiset (ZMod h) // P E ∧ E ≠ 0 ∧ Closes V c (S + E.map f)} =
      value (pack M h d.val) h P := by
  rw [split_count hv hs f hf hd]
  have hz : extend V S (f 0) := ⟨0,Multiset.zero_le _,by simp [h0]⟩
  exact (value_pack hh ((extend_symm hv S).pullback f hd) hz hm P).symm

/-- The only exception to the nonzero sentinel rule is an empty prefix
at an already zero target. This covers a nonempty initial prefix and
every further split with a nonzero incoming target. -/
theorem split_range (M : ℕ) (hh : h ≤ 100) (hv : Symm V c) (h0 : V 0)
    (hs : Avoid V S) (hne : S ≠ 0 ∨ c ≠ 0)
    (f : ZMod h →+ G) (hd : f d = c-S.sum) :
    0 < pack M h d.val ∧ pack M h d.val < 2^57 := by
  apply pack_range M hh (ZMod.val_lt _)
  apply Nat.pos_of_ne_zero
  intro hz
  rw [(ZMod.val_eq_zero d).mp hz,map_zero] at hd
  have he := sub_eq_zero.mp hd.symm
  have hs0 : S ≠ 0 := by
    intro e
    exact hne.elim (· e) (fun h => h (by simpa [e] using he))
  exact hs S le_rfl hs0 (he ▸ hv.center h0)

theorem initial_range (M : ℕ) (hh : h ≤ 100) (hs : Free S) (hne : S ≠ 0)
    (f : ZMod h →+ G) (hd : f d = -S.sum) :
    0 < pack M h d.val ∧ pack M h d.val < 2^57 := by
  apply pack_range M hh (ZMod.val_lt _)
  apply Nat.pos_of_ne_zero
  intro hz
  rw [(ZMod.val_eq_zero d).mp hz,map_zero] at hd
  exact hs S le_rfl hne (by simpa using hd.symm)

end A002956.Reflect
