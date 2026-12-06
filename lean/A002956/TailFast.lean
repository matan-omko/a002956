import A002956.Memo

namespace A002956.Memo
open Multiset

variable {m : ℕ} [NeZero m]

/-- Lift the labels before summing. This quantity can distinguish different
numbers of wraps with the same residue. -/
def mass (E : Multiset (ZMod m)) := (E.map ZMod.val).sum

theorem mass_cast (E : Multiset (ZMod m)) : (mass E : ZMod m) = E.sum := by
  induction E using Multiset.induction_on with
  | empty => simp [mass]
  | cons b E ih =>
    simp only [mass, map_cons, sum_cons, Nat.cast_add, ZMod.natCast_zmod_val]
    rw [show (↑(E.map ZMod.val).sum : ZMod m) = E.sum from ih]

theorem mass_lt_val {E : Multiset (ZMod m)} (h : mass E < m) :
    E.sum.val = mass E := by rw [← mass_cast E,ZMod.val_natCast_of_lt h]

/-- No label can jump across zero from a legal partial sum and land
either at another legal partial sum or at the final target. -/
def NoWrap (V D : ZMod m → Prop) (c : ZMod m) : Prop :=
  ∀ x b, ¬ V x → D b → ¬ V b → (¬ V (x+b) ∨ x+b=c) → x.val+b.val<m

variable {V D : ZMod m → Prop} {c : ZMod m} {E : Multiset (ZMod m)}

/-- A cheap sufficient certificate uses only the extrema of masks. -/
theorem noWrap_bounds {R L a : ℕ}
    (hR : ∀ x, ¬ V x → x.val ≤ R)
    (hL : ∀ b, D b → ¬ V b → b.val ≤ L)
    (ha : ∀ y, ¬ V y ∨ y = c → a ≤ y.val)
    (h : R + L < m + a) : NoWrap V D c := by
  intro x b hx hd hb hs
  have hm := ZMod.val_lt x
  have hn := ZMod.val_lt b
  by_contra! hbad
  have he : (x+b).val = x.val+b.val-m := by
    have hv := ZMod.val_natCast_of_lt (show x.val+b.val-m < m by omega)
    rw [Nat.cast_sub hbad, Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ZMod.natCast_self, sub_zero] at hv
    exact hv
  have := ha _ hs
  have := hR _ hx
  have := hL _ hd hb
  omega

/-- The bit test is needed only for nonsingletons. In particular the
closing label itself need not be legal for another extension. -/
theorem Closes.mass_eq (he : Closes V c E) (hd : ∀ b ∈ E, D b)
    (hw : NoWrap V D c) : mass E = c.val := by
  have aux (T : Multiset (ZMod m)) (ht : T ≤ E) : mass T < m := by
    induction T using Multiset.induction_on with
    | empty => simpa [mass] using NeZero.pos m
    | cons b T ih =>
      by_cases h0 : T = 0
      · subst T; simpa [mass] using ZMod.val_lt b
      have hlt := (lt_cons_self T b).trans_le ht
      have hs : ({b} : Multiset _) < E := by
        have hb : ({b} : Multiset _) ≤ b ::ₘ T := singleton_le.mpr (mem_cons_self _ _)
        exact lt_of_le_of_ne (hb.trans ht) (by
          intro h
          have hc := card_le_card ht
          rw [←h,card_singleton,card_cons] at hc
          exact h0 (card_eq_zero.mp (by omega)))
      have hb : ¬V b := by simpa using he.2.2 _ hs (by simp)
      have hend : ¬V (T.sum+b) ∨ T.sum+b=c := by
        rw [add_comm,←sum_cons]
        rcases ht.eq_or_lt with rfl|hlt'
        · exact Or.inr he.2.1
        · exact Or.inl (he.2.2 _ hlt' (by simp))
      have h := hw _ _ (he.2.2 _ hlt h0) (hd _ (singleton_le.mp hs.le)) hb hend
      rw [mass_lt_val (ih hlt.le), add_comm] at h
      simpa only [mass,map_cons,sum_cons] using h
  rw [← he.2.1]
  exact (mass_lt_val (aux E le_rfl)).symm

omit [NeZero m] in
theorem mass_add (S T : Multiset (ZMod m)) : mass (S+T) = mass S + mass T := by
  rw [mass, map_add, sum_add]; rfl

omit [NeZero m] in
private theorem mass_lower {l : ℕ} (hl : ∀ b ∈ E, l ≤ b.val)
    {T : Multiset (ZMod m)} (ht : T ≤ E) (hnt : T ≠ 0) : l ≤ mass T := by
  induction T using Multiset.induction_on with
  | empty => contradiction
  | cons b T _ =>
    have hb := hl b (mem_of_le ht (mem_cons_self b T))
    simp only [mass,map_cons,sum_cons]
    omega

/-- If every possible proper ordinary sum is allowed, every partition
of the target with the given minimum label is a completion. -/
theorem closes_of_mass {l : ℕ} (hc : 0<c.val) (hl : 0<l)
    (ha : ∀ x, l ≤ x.val → x.val+l ≤ c.val → ¬V x)
    (he : ∀ b ∈ E, l ≤ b.val) (hm : mass E = c.val) : Closes V c E := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    simp [mass] at hm
    omega
  · rw [← mass_cast E,hm,ZMod.natCast_zmod_val]
  intro T ht hn
  obtain ⟨U,hu⟩ := Multiset.le_iff_exists_add.mp ht.le
  have hn' : U ≠ 0 := by
    intro h
    rw [h,add_zero] at hu
    exact ht.ne hu.symm
  have hT := mass_lower he ht.le hn
  have hU := mass_lower he (show U ≤ E by rw [hu]; exact Multiset.le_add_left _ _) hn'
  rw [hu,mass_add] at hm
  have hv := ZMod.val_lt c
  apply ha
  · rw [mass_lt_val (by omega)]
    exact hT
  · rw [mass_lt_val (by omega)]
    omega

/-- A whole branch can be counted by ordinary restricted partitions.
The equivalence is pointwise, so multiplicity caps and arbitrary further
conditions on E can be retained on both sides. -/
theorem closes_iff_mass {l : ℕ} (hc : 0<c.val) (hl : 0<l)
    (ha : ∀ x, l ≤ x.val → x.val+l ≤ c.val → ¬V x)
    (hw : NoWrap V D c) (hd : ∀ b ∈ E, D b) (he : ∀ b ∈ E, l ≤ b.val) :
    Closes V c E ↔ mass E = c.val :=
  ⟨fun h => h.mass_eq hd hw,closes_of_mass hc hl ha he⟩

end A002956.Memo

namespace A002956.Memo
open Multiset
variable {m : ℕ} [NeZero m] {V D : ZMod m → Prop}
  {c : ZMod m} {E : Multiset (ZMod m)}

/-- The target is a possible one-part completion. Every other coin and
its complement must both be allowed. -/
def Coin (V : ZMod m → Prop) (c b : ZMod m) := b = c ∨ (¬V b ∧ ¬V (c-b))

omit [NeZero m] in
theorem Closes.coins (h : Closes V c E) : ∀ b ∈ E, Coin V c b := by
  intro b hb
  rcases (singleton_le.mpr hb).eq_or_lt with he | hl
  · left; simpa only [←he,sum_singleton] using h.2.1
  obtain ⟨U,hu⟩ := Multiset.le_iff_exists_add.mp hl.le
  have hU : U ≠ 0 := by
    intro h'
    rw [h',add_zero] at hu
    exact hl.ne hu.symm
  have he : U < E := by rw [hu,singleton_add]; exact lt_cons_self _ _
  have hs : c-b = U.sum := by rw [←h.2.1,hu,sum_add,sum_singleton,add_sub_cancel_left]
  right
  exact ⟨by simpa using h.2.2 _ hl (by simp), by rw [hs]; exact h.2.2 _ he hU⟩

omit [NeZero m] in
theorem mass_min {l : ℕ} (he : ∀ b ∈ E, l ≤ b.val)
    {T : Multiset (ZMod m)} (ht : T ≤ E) : T.card * l ≤ mass T := by
  have h : ∀ x ∈ T.map ZMod.val, l ≤ x := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hx
    exact he _ (mem_of_le ht hb)
  simpa only [mass,card_map,smul_eq_mul] using card_nsmul_le_sum h

/-- Two-sided screening of individual coins means that only sums with
at least two labels on each side have to be tested. -/
theorem closes_iff_coins {l : ℕ} (hc : 0<c.val) (hl : 0<l)
    (ha : ∀ x, 2*l ≤ x.val → x.val+2*l ≤ c.val → ¬V x)
    (hw : NoWrap V D c) (hd : ∀ b ∈ E, D b) (he : ∀ b ∈ E, l ≤ b.val) :
    Closes V c E ↔ mass E = c.val ∧ ∀ b ∈ E, Coin V c b := by
  refine ⟨fun h => ⟨h.mass_eq hd hw,h.coins⟩,?_⟩
  rintro ⟨hm,hcoin⟩
  have hs : E.sum = c := by rw [← mass_cast E,hm,ZMod.natCast_zmod_val]
  refine ⟨?_,hs,?_⟩
  · rintro rfl; simp [mass] at hm; omega
  intro T ht hn
  obtain ⟨U,hu⟩ := Multiset.le_iff_exists_add.mp ht.le
  have hn' : U ≠ 0 := by
    intro h; rw [h,add_zero] at hu; exact ht.ne hu.symm
  have hU : U ≤ E := by rw [hu]; exact Multiset.le_add_left _ _
  have ht1 := card_pos.mpr hn
  have hu1 := card_pos.mpr hn'
  have ht2 := mass_min he ht.le
  have hu2 := mass_min he hU
  have ht0 := Nat.mul_pos ht1 hl
  have hu0 := Nat.mul_pos hu1 hl
  rw [hu,mass_add] at hm
  have hT : T.sum.val = mass T := mass_lt_val (by have := ZMod.val_lt c; omega)
  have hx : U.sum.val = mass U := mass_lt_val (by have := ZMod.val_lt c; omega)
  by_cases h : T.card = 1
  · obtain ⟨b,rfl⟩ := card_eq_one.mp h
    have hb := hcoin b (singleton_le.mp ht.le)
    rw [sum_singleton] at hT ⊢
    exact (hb.resolve_left (by intro h'; have := congrArg ZMod.val h'; omega)).1
  by_cases h' : U.card = 1
  · obtain ⟨b,rfl⟩ := card_eq_one.mp h'
    have hb := hcoin b (singleton_le.mp hU)
    rw [sum_singleton] at hx
    have hsum : c-b=T.sum := by rw [←hs,hu,sum_add,sum_singleton,add_sub_cancel_right]
    rw [← hsum]
    exact (hb.resolve_left (by intro h''; have := congrArg ZMod.val h''; omega)).2
  have ht3 := Nat.mul_le_mul_right l (show 2 ≤ T.card by omega)
  have hu3 := Nat.mul_le_mul_right l (show 2 ≤ U.card by omega)
  exact ha _ (by omega) (by omega)

end A002956.Memo

namespace A002956.Memo
open Multiset
variable {m : ℕ} [NeZero m] {V D : ZMod m → Prop}
  {c : ZMod m}

omit [NeZero m] in
private theorem lift_cast (T : Multiset ℕ) (ht : T.sum < m) :
    (T.map (Nat.cast : ℕ → ZMod m)).map ZMod.val = T := by
  rw [map_map]
  exact (map_congr (f:=ZMod.val ∘ (Nat.cast : ℕ → ZMod m)) (g:=id) (s:=T) rfl
    (fun _ hx => ZMod.val_natCast_of_lt ((Multiset.le_sum_of_mem hx).trans_lt ht))).trans (map_id T)

private theorem cast_lift (E : Multiset (ZMod m)) :
    (E.map ZMod.val).map (Nat.cast : ℕ → ZMod m) = E := by
  rw [map_map]
  exact (map_congr (g:=id) (s:=E) rfl (fun b _ => ZMod.natCast_zmod_val b)).trans (map_id E)

/-- The residue count is an ordinary coin count once wraparound has
been excluded. The extra predicate can also encode length or caps. -/
theorem count_lift (c : ZMod m) (P : Multiset (ZMod m) → Prop) :
    Nat.card {E : Multiset (ZMod m) // mass E = c.val ∧ P E} =
    Nat.card {T : Multiset ℕ // T.sum = c.val ∧ P (T.map Nat.cast)} := by
  apply Nat.card_congr
  exact {
    toFun := fun E => ⟨E.val.map ZMod.val,E.property.1,by
      rw [cast_lift]; exact E.property.2⟩
    invFun := fun T => ⟨T.val.map Nat.cast,by
      rw [mass,lift_cast T.val (T.property.1.trans_lt (ZMod.val_lt c))]; exact T.property.1,
      T.property.2⟩
    left_inv := fun E => Subtype.ext (cast_lift _)
    right_inv := fun T => Subtype.ext (lift_cast _ (T.property.1.trans_lt (ZMod.val_lt c)))
  }

/-- With the full middle interval, arbitrary gaps near the two ends of
the mask amount only to individual coin exclusions. -/
theorem count_coins {l : ℕ} (hc : 0<c.val) (hl : 0<l)
    (ha : ∀ x, 2*l ≤ x.val → x.val+2*l ≤ c.val → ¬V x)
    (hw : NoWrap V D c) :
    Nat.card {E : Multiset (ZMod m) // Closes V c E ∧ ∀ b ∈ E, l ≤ b.val ∧ D b} =
    Nat.card {T : Multiset ℕ // T.sum = c.val ∧ ∀ b ∈ T, l ≤ b ∧ D b ∧ Coin V c b} := by
  let P := fun E : Multiset (ZMod m) => ∀ b ∈ E, l ≤ b.val ∧ D b ∧ Coin V c b
  refine Eq.trans ?_ ((count_lift c P).trans ?_)
  · apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro E
    constructor
    · rintro ⟨h,he⟩
      exact ⟨h.mass_eq (fun b hb => (he b hb).2) hw,
        fun b hb => ⟨(he b hb).1,(he b hb).2,h.coins b hb⟩⟩
    · rintro ⟨hm,h⟩
      exact ⟨(closes_iff_coins hc hl ha hw (fun b hb => (h b hb).2.1)
        (fun b hb => (h b hb).1)).mpr ⟨hm,fun b hb => (h b hb).2.2⟩,
        fun b hb => ⟨(h b hb).1,(h b hb).2.1⟩⟩
  · apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro T
    refine and_congr_right fun ht => ?_
    have hv (b : ℕ) (hb : b ∈ T) : (b : ZMod m).val = b :=
      ZMod.val_natCast_of_lt ((Multiset.le_sum_of_mem hb).trans_lt (ht.trans_lt (ZMod.val_lt c)))
    constructor
    · intro h b hb
      simpa only [hv b hb] using h (b : ZMod m) (mem_map.mpr ⟨b,hb,rfl⟩)
    · intro h b hb
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hb
      rw [hv x hx]
      exact h x hx

/-- With all possible proper sums allowed, the lookup table depends only
on the target and the least part, independently of the group order. -/
theorem count_interval {l : ℕ} (hc : 0<c.val) (hl : 0<l)
    (ha : ∀ x, l ≤ x.val → x.val+l ≤ c.val → ¬V x)
    (hw : NoWrap V (fun b => l ≤ b.val) c) :
    Nat.card {E : Multiset (ZMod m) // Closes V c E ∧ ∀ b ∈ E, l ≤ b.val} =
    Nat.card {T : Multiset ℕ // T.sum = c.val ∧ ∀ b ∈ T, l ≤ b} := by
  let P := fun E : Multiset (ZMod m) => ∀ b ∈ E, l ≤ b.val
  refine Eq.trans ?_ ((count_lift c P).trans ?_)
  · apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro E
    exact and_congr_left (fun he => closes_iff_mass hc hl ha hw he he)
  · apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro T
    refine and_congr_right fun ht => ?_
    have hv (b : ℕ) (hb : b ∈ T) : (b : ZMod m).val = b :=
      ZMod.val_natCast_of_lt ((Multiset.le_sum_of_mem hb).trans_lt (ht.trans_lt (ZMod.val_lt c)))
    constructor
    · intro h b hb
      simpa only [hv b hb] using h (b : ZMod m) (mem_map.mpr ⟨b,hb,rfl⟩)
    · intro h b hb
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hb
      rw [hv x hx]
      exact h x hx

end A002956.Memo
