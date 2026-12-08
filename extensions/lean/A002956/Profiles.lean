import A002956.Forbidden
import A002956.Kernel

namespace A002956.LiftedParts
open Records
noncomputable section

variable {g q b : ℕ}

theorem kernel_lt (hg : 0<g) (hq : 0<q) (a : Local (g*q) q b)
    (i : Fin (g*q)) (hi : i.val%q=0) : a.val.val i < g := by
  by_contra! h
  let v : Counts (g*q) := Pi.single i g
  have sub : v ≤ a.val.val := by
    intro j
    by_cases he : j=i
    · subst j; simpa [v] using h
    · simp [v,Pi.single_eq_of_ne he]
  have nz : v≠0 := by
    intro he
    have e := congrFun he i
    simp [v,hg.ne'] at e
  have div : g*q ∣ weight v := by
    rw [show v = Pi.single i g by rfl,weight_single,mul_comm i.val]
    exact Nat.mul_dvd_mul_left g (Nat.dvd_of_mod_eq_zero hi)
  have he := a.val.property.2.2 v sub nz div
  have ht := a.property.1
  have zero : signedTotal q v = 0 := by
    have hz : rep q i.val=0 := by rw [rep_eq_centered,hi]; simp
    simp [v,signedTotal,Pi.single_apply,mul_ite,Finset.sum_ite_eq',hz]
  rw [he,ht] at zero
  omega

theorem part_le (i : Fin b) : partSize i ≤ b := by
  unfold partSize
  split <;> omega

theorem part_inj {i j : Fin b} (he : partSize i = partSize j) : i=j := by
  unfold partSize at he
  apply Fin.ext
  split_ifs at he <;> omega

/-- The type (weight d, color c) of a negative part indexes residue cq+q-d. -/
def negIndex (room : 2*b<q) (i : Fin b × Fin g) : Fin (g*q) :=
  ⟨i.2.val*q+(q-partSize i.1),by
    have h := Nat.mul_le_mul_right q (show i.2.val+1≤g from i.2.isLt)
    rw [Nat.add_mul,one_mul] at h
    have := size_pos i.1
    omega⟩

theorem neg_mod (room : 2*b<q) (i : Fin b × Fin g) :
    (negIndex room i).val%q=q-partSize i.1 := by
  have := size_pos i.1
  dsimp [negIndex]
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]

theorem neg_weight (room : 2*b<q) (i : Fin b × Fin g) :
    rep q (negIndex room i).val = -(partSize i.1 : ℤ) := by
  have := part_le i.1
  rw [rep_eq_centered,neg_mod]
  split <;> omega

theorem neg_inj (room : 2*b<q) : Function.Injective (negIndex (g:=g) room) := by
  intro i j e
  have h := neg_weight room i
  rw [e,neg_weight] at h
  have he : partSize i.1 = partSize j.1 := by omega
  have hv := congrArg Fin.val e
  dsimp only [negIndex] at hv
  rw [he] at hv
  exact Prod.ext (part_inj he) (Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0<q)
    (Nat.add_right_cancel hv)))

theorem neg_entry {n : ℕ} (a : Local n q b) (i : Fin n) :
    max 0 (-rep q i.val) * (a.val.val i:ℤ) ≤ (b:ℤ) := by
  have le := Finset.single_le_sum (s:=Finset.univ) (f:=fun j : Fin n =>
    max 0 (-rep q j.val) * (a.val.val j:ℤ))
    (fun j _ => mul_nonneg (le_max_left _ _) (by positivity)) (Finset.mem_univ i)
  exact le.trans_eq a.property.2

theorem index_exists (room : 2*b<q) (a : Local (g*q) q b) (i : Fin (g*q))
    (hi : rep q i.val<0) (occ : a.val.val i≠0) :
    ∃ j : Fin b × Fin g, negIndex room j=i := by
  have h := neg_entry a i
  rw [max_eq_right (by omega : 0 ≤ -rep q i.val)] at h
  have lo : (1:ℤ)≤a.val.val i := by omega
  have le : -rep q i.val ≤ (b:ℤ) := by
    nlinarith [mul_le_mul_of_nonneg_left lo (by omega : 0≤ -rep q i.val)]
  have hq : 0<q := by omega
  let d := q-i.val%q
  have hm := Nat.mod_lt i.val hq
  have hd : 1≤d ∧ d≤b := by
    dsimp [d]
    rw [rep_eq_centered] at hi le
    split at hi <;> split at le <;> omega
  let j : Fin b := ⟨if d=b then 0 else d,by split <;> omega⟩
  have hj : partSize j = d := by
    dsimp only [j,partSize]
    split_ifs <;> omega
  let k : Fin g := ⟨i.val/q,(Nat.div_lt_iff_lt_mul hq).mpr i.isLt⟩
  refine ⟨(j,k),Fin.ext ?_⟩
  change i.val/q*q+(q-partSize j) = i.val
  rw [hj, Nat.sub_sub_self hm.le, mul_comm, Nat.add_comm, Nat.mod_add_div]

def negParts (room : 2*b<q) (a : Local (g*q) q b) : Colored g b :=
  fun i => ⟨a.val.val (negIndex room i),by
    have h := neg_entry a (negIndex room i)
    rw [neg_weight,neg_neg,max_eq_right (by positivity)] at h
    have hp : (1:ℤ)≤partSize i.1 := by exact_mod_cast size_pos i.1
    have hm := mul_le_mul_of_nonneg_right hp
      (show (0:ℤ)≤a.val.val (negIndex room i) by positivity)
    omega⟩

theorem neg_parts_weight (room : 2*b<q) (a : Local (g*q) q b) :
    partWeight (negParts room a)=b := by
  classical
  let f (i : Fin (g*q)) := max 0 (-rep q i.val) * (a.val.val i:ℤ)
  have total : (∑ i ∈ Finset.univ.image (negIndex (g:=g) room), f i) = (b:ℤ) := by
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ _) ?_) a.property.2
    intro i _ hi
    by_cases h : a.val.val i=0
    · simp [f,h]
    have hpos : 0≤rep q i.val := by
      by_contra! hn
      obtain ⟨j,hj⟩ := index_exists room a i hn h
      exact hi (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩)
    simp [f,max_eq_left (neg_nonpos.mpr hpos)]
  rw [Finset.sum_image (neg_inj room).injOn] at total
  have he : (partWeight (negParts room a):ℤ)=(b:ℤ) := by
    refine Eq.trans ?_ total
    unfold partWeight
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [f,neg_weight,negParts]
  exact_mod_cast he

abbrev Profile (g b : ℕ) :=
  KernelCode g × {p : Colored g b // partWeight p=b}

def profile (hg : 0<g) (room : 2*b<q) (a : Local (g*q) q b) : Profile g b :=
  let hq : 0<q := by omega
  (⟨fun i => a.val.val (kern hq i),kernel_length hg hq a⟩,
    ⟨negParts room a,neg_parts_weight room a⟩)

theorem profile_card (g b : ℕ) : Nat.card (Profile g b)=Nat.card (KernelCode g) * partitions g b := by
  rw [Profile,Nat.card_prod]
  rfl

theorem profile_determines_rest (hg : 0<g) (room : 2*b<q) {a c : Local (g*q) q b}
    (e : profile hg room a = profile hg room c) :
    rest q a.val.val = rest q c.val.val := by
  have hq : 0<q := by omega
  funext i
  by_cases hp : 0<rep q i.val
  · simp [rest,hp]
  simp only [rest,if_neg hp]
  by_cases hz : rep q i.val=0
  · have hmod : i.val%q=0 := by
      have := Nat.mod_lt i.val hq
      rw [rep_eq_centered] at hz
      split at hz <;> omega
    let k : Fin g := ⟨i.val/q,(Nat.div_lt_iff_lt_mul hq).mpr i.isLt⟩
    have hk : kern hq k=i := by
      apply Fin.ext
      change i.val/q*q=i.val
      exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    have he : a.val.val (kern hq k) = c.val.val (kern hq k) :=
      congrFun (congrArg (fun p : Profile g b => p.1.val) e) k
    rwa [hk] at he
  · have hh : rep q i.val<0 := by omega
    by_cases hi : ∃ j : Fin b × Fin g, negIndex room j=i
    · obtain ⟨j,rfl⟩ := hi
      exact congrArg Fin.val (congrFun (congrArg (fun p : Profile g b => p.2.val) e) j)
    · have za : a.val.val i=0 := by by_contra h; exact hi (index_exists room a i hh h)
      have zc : c.val.val i=0 := by by_contra h; exact hi (index_exists room c i hh h)
      rw [za,zc]

/-- Counting fibers over the g kernel multiplicities and the negative partition. -/
theorem sum_profiles (hg : 0<g) (room : 2*b<q) (A B : ℕ)
    (bound : ∀ m : Counts (g*q), Nat.card (Fiber q b m)*A ≤ B) :
    localCount g b q * A ≤ Nat.card (KernelCode g) * partitions g b * B := by
  classical
  let f := @profile g q b hg room
  letI := Fintype.ofFinite (Profile g b)
  have count : localCount g b q = ∑ p : Profile g b, Nat.card {a // f a=p} := by
    rw [← Nat.card_sigma,Nat.card_congr (Equiv.sigmaFiberEquiv f)]
    rfl
  have per (p : Profile g b) : Nat.card {a // f a=p} * A ≤ B := by
    by_cases h : Nonempty {a // f a=p}
    · obtain ⟨x⟩ := h
      let m := rest q x.val.val.val
      let enc (a : {a // f a=p}) : Fiber q b m :=
        ⟨a.val,profile_determines_rest hg room (a.property.trans x.property.symm)⟩
      have hinj : Function.Injective enc := fun _ _ he => Subtype.ext (congrArg (fun z : Fiber q b m => z.val) he)
      exact (Nat.mul_le_mul_right A (Nat.card_le_card_of_injective enc hinj)).trans (bound m)
    · letI : IsEmpty {a // f a=p} := not_nonempty_iff.mp h
      simp
  rw [count,Finset.sum_mul,← profile_card]
  exact (Finset.sum_le_sum (s:=Finset.univ) fun p _ => per p).trans_eq (by
    simp [Nat.card_eq_fintype_card])

theorem local_bound (hg : 0<g) (hb : 0<b) (room : 2*b<q) (spare : b+2<q) (M : ℕ) :
    localCount g b q * (M+1)^(b/2+1) ≤
      Nat.card (KernelCode g) * partitions g b * partitions g (shiftedSize q b M) :=
  sum_profiles hg room _ _ (fun m => fiber_bound rfl hg hb spare m M)

theorem local_crude (hg : 0<g) (room : 2*b<q) :
    localCount g b q ≤ Nat.card (KernelCode g) * partitions g b * partitions g (q+b) := by
  have hq : 0<q := by omega
  have hw (i : Fin (g*q)) := (size_bounds hq i).1
  letI := Packets.finite_level hw (q+b)
  have bound (m : Counts (g*q)) : Nat.card (Fiber q b m)*1 ≤ partitions g (q+b) := by
    let enc (x : Fiber q b m) : Packets.Level (@size (g*q) q) (q+b) :=
      ⟨positive q x.val.val.val,positive_mass x.val⟩
    have inj : Function.Injective enc := fun _ _ e => pos_inj (congrArg Subtype.val e)
    rw [mul_one]
    exact (Nat.card_le_card_of_injective enc inj).trans
      (level_le_partitions hq rfl (Nat.le_add_right _ _))
  simpa only [mul_one] using sum_profiles hg room _ _ bound

end
end A002956.LiftedParts
