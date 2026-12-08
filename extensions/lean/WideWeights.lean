import WidePeriod

/-! Many small weights survive the change of orientation. We charge
large target weights to the total absolute mass across all colors. -/
namespace A002956.Wide
noncomputable section
open Records Finset CoreTypes
variable {n g q h C : ℕ} [NeZero n]

theorem many_weights {m : Counts n} (hd : q ∣ n) (hn : n=g*q)
    (hr : Regular g q h C m) (t : Fin n → ℤ)
    (ht : ∑ i, |t i| * (m i:ℤ) ≤ 2*(q:ℤ)) {R : ℕ} (hR : 2*q ≤ h*g*R) :
    ∃ W : Finset ℕ, W ⊆ Icc 1 (6*h) ∧ 6*h+h < 2*W.card ∧
       ∀ j ∈ W, ∃ i : Fin n, rep q i.val = j ∧ |t i| ≤ (R:ℤ) := by
  classical
  letI : Fintype (proj hd).ker := Fintype.ofFinite _
  let U := band hd h
  let A := U \ CoreTypes.missing hd h m
  let B := A.filter (fun p => (R:ℤ) < |t (idx hd p)|)
  have hp : 0<q := by have := hr.range; omega
  have hg : 0<g := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at hn; exact NeZero.ne n hn)
  have hrp : 0 < R := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hR; omega)
  have hU : U.card = 6*h*g := by
    unfold U band
    rw [card_product,card_univ,colors hd hn hp,Nat.card_Icc]
    simp
  have hA : A ⊆ U := sdiff_subset
  have hB : B ⊆ A := filter_subset _ _
  have hcount : B.card ≤ h*g := by
    have hi := (idx_inj hd hr.range).mono (coe_subset.mpr (hB.trans hA))
    have estimate : (B.card:ℤ)*R ≤ (h:ℤ)*g*R := calc
      _ = ∑ _ ∈ B, (R:ℤ) := by simp
      _ ≤ ∑ p ∈ B, |t (idx hd p)| * (m (idx hd p):ℤ) := by
        apply sum_le_sum
        intro p hh
        obtain ⟨ha,hl⟩ := mem_filter.mp hh
        have h2 : ¬m (idx hd p) < 2 := fun e =>
          (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨hA ha,e⟩)
        exact hl.le.trans (le_mul_of_one_le_right (abs_nonneg _) (by omega))
      _ = ∑ i ∈ B.image (idx hd), |t i| * (m i:ℤ) := (sum_image (f:=fun i => |t i| * (m i:ℤ)) hi).symm
      _ ≤ ∑ i, |t i| * (m i:ℤ) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => by positivity)
      _ ≤ _ := ht.trans (by exact_mod_cast hR)
    exact Nat.le_of_mul_le_mul_right (by exact_mod_cast estimate : B.card*R ≤ h*g*R) hrp
  let V := A \ B
  let W := V.image Prod.fst
  have hv : V ⊆ U := sdiff_subset.trans hA
  have hs : V ⊆ W ×ˢ (univ : Finset (proj hd).ker) :=
    fun p he => mem_product.mpr ⟨mem_image.mpr ⟨p,he,rfl⟩,mem_univ _⟩
  refine ⟨W,?_ ,?_,?_⟩
  · intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact (mem_product.mp (hv hp)).1
  · have hc := card_le_card hs
    rw [card_product,card_univ,colors hd hn hp] at hc
    have hmiss := (missing_le hd hr.range m).trans_lt hr.dense
    have hV := le_card_sdiff B A
    have hAc := le_card_sdiff (CoreTypes.missing hd h m) U
    change U.card - _ ≤ A.card at hAc
    change A.card - B.card ≤ V.card at hV
    suffices hdens : (6*h+h)*g < 2*W.card*g from Nat.lt_of_mul_lt_mul_right hdens
    rw [add_mul,mul_assoc,mul_assoc]
    rw [mul_assoc] at hU
    omega
  · intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact ⟨idx hd p,(idx_wt hd hr.range p (hv hp)).1,
      le_of_not_gt fun e => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,e⟩)⟩

omit [NeZero n] in
theorem abs_mass (m : Counts n) (q : ℕ) :
    ∑ i, |rep q i.val| * (m i:ℤ) = signedTotal q m + 2*negativeMass q m := by
  rw [signedTotal,negativeMass,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hh : 0 ≤ rep q i.val
  · rw [abs_of_nonneg hh,max_eq_left (by omega)]; ring
  · rw [abs_of_neg (by omega : rep q i.val < 0),max_eq_right (by omega)]; ring

theorem same_unit {g' h' C' : ℕ} (hd : q ∣ n) (hn : n=g*q) {u v : (ZMod n)ˣ} {a b : Atom n}
    (ha : Regular g q h C a.val) (hb : Regular g' q h' C' b.val)
    (ma : signedTotal q a.val=q) (mb : signedTotal q b.val=q)
    (e : orient u a = orient v b) : ZMod.unitsMap hd u = ZMod.unitsMap hd v := by
  let z := v⁻¹*u
  let y := ZMod.unitsMap hd z
  let E := eunit z
  let s (i : Fin n) := rep q i.val
  let t (i : Fin n) := rep q (E i).val
  have qbig := ha.range
  have qpos : 0<q := by omega
  letI : NeZero q := ⟨qpos.ne'⟩
  have act (i : Fin n) : t i ≡ (y.val.val:ℤ) * s i [ZMOD (q:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    dsimp only [s,t,E]
    rw [rep_mod,rep_mod,eunit_mod hd]
  have tr (i : Fin n) : b.val (E i) = a.val i := transfer e i
  have mass : (∑ i, t i*(a.val i:ℤ)) = q := by
    unfold signedTotal at mb
    rw [← Equiv.sum_comp E (fun i => rep q i.val * (b.val i:ℤ))] at mb
    simpa only [tr] using mb
  have budget : ∑ i, |t i| * (a.val i:ℤ) ≤ 2*(q:ℤ) := by
    have hh := abs_mass b.val q
    rw [← Equiv.sum_comp E (fun i => |rep q i.val| * (b.val i:ℤ)),mb] at hh
    simp only [tr] at hh
    unfold t
    linarith [hb.budget]
  obtain ⟨R,hr,hR,hc⟩ := ha.product
  obtain ⟨W,hW,den,occ⟩ := many_weights hd hn ha t budget hR
  have modone := Orientation.same_kernel s t a.val (q:=(q:ℤ)) (R:=(R:ℤ))
      (u:=(y.val.val:ℤ)) ha.height (by omega) (by omega) W hW den
      (fun j hj => by
        obtain ⟨i,hi,hj⟩ := occ j hj
        exact ⟨t i, by simpa only [s,hi] using act i,hj⟩)
      (fun i hi => by
        have hsize : 4*(R:ℤ)*C<(h:ℤ)*q := by exact_mod_cast hc
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ha.cap i hi) (by positivity)) hsize)
      (fun i hi => by
        have hh : |t i| ≤ (C':ℤ) := hb.cap (E i) (by rw [tr]; exact hi)
        have := hb.cap_range
        omega) act ma mass
  have hy : y = 1 := by
    apply Units.ext
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_one,Units.val_one] using
      (ZMod.intCast_eq_intCast_iff _ _ q).mpr modone
  dsimp [y,z] at hy
  rw [map_mul,map_inv,inv_mul_eq_one] at hy
  exact hy.symm
end
end A002956.Wide
