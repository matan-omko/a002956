import A002956.ProfileRowBan

namespace A002956.ProfileRow
open Balance LiftedParts Finset
noncomputable section
variable {g q : ℕ}

def assemble (hq : 2<q) (k : Counts g) (c : Fin g) (p : Counts (g*(q+1))) : Counts (g*q) :=
  fun i => if rep q i.val=0 then k (divIndex (by omega : 0<q) i)
    else if rep q i.val<0 then oneCopy (minus hq c) i else p (stretch (by omega : 0<q) 1 i)

theorem read_neg (hq : 2<q) (k : Counts g) (c : Fin g) (p : Counts (g*(q+1))) :
    HasMinus hq c (assemble hq k c p) := by
  intro i hi
  simp only [assemble,if_neg hi.ne,if_pos hi]

theorem read_zero (hq : 2<q) (k : Counts g) (c : Fin g) (p : Counts (g*(q+1))) :
    readsKernel (by omega : 0<q) (assemble hq k c p) = k := by
  funext i
  simp [assemble,readsKernel,kern_rep,div_kern]

theorem read_pos (hq : 2<q) (k : Counts g) (c : Fin g) (p : Counts (g*(q+1)))
    (i : Fin (g*q)) (hi : 0<rep q i.val) :
    assemble hq k c p i=p (stretch (by omega : 0<q) 1 i) := by
  simp [assemble,hi.ne',not_lt.mpr hi.le]

theorem div_minus (hq : 2<q) (c : Fin g) :
    divIndex (by omega : 0<q) (minus hq c)=c := by
  apply Fin.ext
  change (c.val*q+(q-1))/q=c.val
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega : 0<q),Nat.div_eq_of_lt (by omega),zero_add]

theorem read_bound (hg : 0<g) (hq : 2<q) {k : Counts g} (hk : ZeroFree k)
    (c : Fin g) (p : Counts (g*(q+1))) (hp : 0<q) :
    ∃ l : Ledger g 1, Reads hp l (assemble hq k c p) := by
  let l : Ledger g 1 := fun z =>
    ⟨if z.1.val=0 then k z.2 else if z.2=c then 1 else 0,by
      have := kernel_cap hg hk z.2
      split_ifs <;> omega⟩
  refine ⟨l,?_⟩
  intro i hi
  constructor
  · intro hl
    by_cases hz : rep q i.val=0
    · simp only [assemble,hz,if_true,l,neg_zero,Int.toNat_zero]
      rfl
    have he : rep q i.val= -1 := by omega
    have hm : divIndex hp i=c ↔ i=minus hq c := by
      constructor
      · intro h
        have h1 : i.val/q=c.val := congrArg Fin.val h
        have h2 : i.val%q=q-1 := by
          have := Nat.mod_lt i.val hp
          rw [rep_eq_centered] at he
          split at he <;> omega
        apply Fin.ext
        change i.val=c.val*q+(q-1)
        rw [← h1,← h2,mul_comm (i.val/q) q,add_comm,Nat.mod_add_div]
      · rintro rfl
        exact div_minus hq _
    rw [read_neg hq k c p i (by omega)]
    change (if (-rep q i.val).toNat=0 then k (divIndex hp i)
      else if divIndex hp i=c then 1 else 0) = _
    simp [he,hm,oneCopy,Pi.single_apply]
  · intro hn
    have hne : i≠minus hq c := by intro h; rw [h,minus_rep] at hn; omega
    rw [read_neg hq k c p i (by omega)]
    exact Pi.single_eq_of_ne hne _

abbrev Free (g : ℕ) := {k : Counts g // ZeroFree k}
abbrev Triple (g : ℕ) (hq : 2<q) := Σ k : Free g, Σ c : Fin g, Allowed hq k.val c

def join (hg : 0<g) (hq : 2<q) (z : Triple g hq) : Full g 1 q := by
  obtain ⟨k,c,p⟩ := z
  let v := assemble hq k.val c p.val.val
  refine ⟨(v,p.val.val),p.val.property,?_,?_,?_,?_⟩
  · simpa using neg_one (read_neg hq k.val c p.val.val)
  · have hk : ZeroFree (readsKernel (by omega : 0<q) v) := by
      unfold v
      rw [read_zero]
      exact k.property
    have hp : ∀ d, Ban (readsKernel (by omega : 0<q) v) c d → v (plus hq d)=0 := by
      unfold v
      rw [read_zero]
      intro d hd
      rw [read_pos _ _ _ _ _ (by rw [plus_rep]; decide)]
      exact (ban_iff hq k.val c p.val.val).mp p.property d hd
    exact screened hq (read_neg hq _ c _) hk hp
  · intro hp i hi
    exact (read_pos hq k.val c p.val.val i hi).symm
  · exact read_bound hg hq k.property c p.val.val

theorem join_inj (hg : 0<g) (hq : 2<q) : Function.Injective (join hg hq) := by
  rintro ⟨k,c,p⟩ ⟨l,d,r⟩ he
  have hv : assemble hq k.val c p.val.val = assemble hq l.val d r.val.val :=
    congrArg (fun z => z.val.1) he
  have hp : p.val.val=r.val.val := congrArg (fun z => z.val.2) he
  have hk : k=l := by
    apply Subtype.ext
    rw [← read_zero hq k.val c p.val.val,hv,read_zero]
  subst l
  have hc : c=d := by
    have h := congrFun hv (minus hq c)
    have hh : rep q (minus hq c).val<0 := by rw [minus_rep]; decide
    rw [read_neg _ _ _ _ _ hh,read_neg _ _ _ _ _ hh] at h
    by_contra ne
    simp [oneCopy,Pi.single_eq_of_ne ((minus_inj hq).ne ne)] at h
  subst d
  rw [show p=r from Subtype.ext (Subtype.ext hp)]

theorem join_surj (hg : 0<g) (hq : 2<q) : Function.Surjective (join hg hq) := by
  intro x
  have qp : 0<q := by omega
  let k : Free g := ⟨readsKernel qp x.val.1,safe_kernel qp x⟩
  obtain ⟨c,hc⟩ := exactly_minus hq x.val.1 (by simpa using x.property.neg)
  have hb : ∀ i∈forbids hq k.val c, x.val.2 i=0 := by
    apply (ban_iff _ _ _ _).mpr
    intro d hd
    rw [slot,x.property.matchPos _ _ (by rw [plus_rep]; decide)]
    exact blocked hq x hc d hd
  let p : Allowed hq k.val c := ⟨⟨x.val.2,x.property.mass⟩,hb⟩
  refine ⟨⟨k,c,p⟩,Subtype.ext (Prod.ext ?_ rfl)⟩
  change assemble hq k.val c x.val.2=x.val.1
  funext i
  rcases lt_trichotomy (rep q i.val) 0 with h|h|h
  · rw [read_neg _ _ _ _ i h,hc i h]
  · rw [assemble,if_pos h]
    exact congrArg x.val.1 (kern_div qp i h)
  · rw [read_pos _ _ _ _ i h,x.property.matchPos _ _ h]

theorem one_count (hg : 0<g) (hq : 2<q) (hbig : g≤q+1) :
    (count g 1 q : ℝ) = ∑ r ∈ range (g+1), (KernelCount.hist g r:ℝ) *
      ((g:ℝ)*backward (partitionPart g) r (q+1)) := by
  classical
  letI : Finite (Free g) := kernel_finite hg
  letI : Fintype (Free g) := Fintype.ofFinite _
  letI : Finite (Packets.Level (@size (g*(q+1)) (q+1)) (q+1)) :=
    Packets.finite_level (fun i => (size_bounds (by omega : 0<q+1) i).1) (q+1)
  have e := Equiv.ofBijective (join hg hq) ⟨join_inj hg hq,join_surj hg hq⟩
  rw [count,← Nat.card_congr e,← KernelCount.histogram_sum g hg
    (fun r => (g:ℝ)*backward (partitionPart g) r (q+1))]
  unfold Triple
  rw [Nat.card_sigma,Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  rw [Nat.card_sigma,Nat.cast_sum]
  simp_rw [allowed_count hq hbig]
  simp

end
end A002956.ProfileRow
