import A002956.DeepFirst

/-!
# All-colour obstruction for a fixed defect

A positive type of weight strictly between 0 and b must avoid being
present together with its complementary type. Use the full involution
on lifts, including two copies at a fixed point.
-/

namespace A002956.LiftedParts
open Records Finset
noncomputable section

/-- The singleton target and at least half of all interior lifts. -/
def colourDepth (g b : ℕ) : ℕ := (g*(b-1)+1)/2 + 1

namespace Aim
variable {g q b : ℕ} (z : Aim (g*q) q b)

def flip (i : Fin (g*q)) : Fin (g*q) :=
  if h : i.val ≤ z.t.val then ⟨z.t.val-i.val,by omega⟩
  else ⟨z.t.val+g*q-i.val,by omega⟩

theorem flip_sum (i : Fin (g*q)) :
    i.val + (z.flip i).val = z.t.val ∨ i.val + (z.flip i).val = z.t.val+g*q := by
  unfold flip
  split <;> simp only <;> omega

theorem flip_flip (i : Fin (g*q)) : z.flip (z.flip i) = i := by
  apply Fin.ext
  have := z.flip_sum i
  have := z.flip_sum (z.flip i)
  omega

theorem flip_mod (i : Fin (g*q)) (hi : i.val%q < b) :
    (z.flip i).val % q = b-i.val%q := by
  have hq := z.room
  have ht : (i.val%q + (z.flip i).val%q)%q = b := by
    rw [← Nat.add_mod]
    rcases z.flip_sum i with e | e
    · rw [e,z.residue]
    · rw [e,Nat.add_mul_mod_self_right,z.residue]
  have hlt := Nat.mod_lt (z.flip i).val (show 0<q by omega)
  by_cases h : i.val%q + (z.flip i).val%q < q
  · rw [Nat.mod_eq_of_lt h] at ht
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at ht
    omega

def reps := univ.filter fun i : Fin (g*q) =>
  0 < i.val%q ∧ i.val%q < b ∧ i ≤ z.flip i

theorem rep_count : g*(b-1) ≤ 2*z.reps.card := by
  have hq := z.room
  let f (a : Fin g × Fin (b-1)) : Fin (g*q) :=
    ⟨a.2.val+1+a.1.val*q, by
      have hu := Nat.mul_le_mul_right q a.1.isLt
      rw [Nat.succ_mul] at hu
      omega⟩
  have hf (a : Fin g × Fin (b-1)) : (f a).val%q=a.2.val+1 := by
    simp only [f,Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)
  have inj : Function.Injective f := by
    intro a c e
    have h := congrArg (fun i : Fin (g*q) => i.val % q) e
    simp only [hf] at h
    have he := congrArg Fin.val e
    dsimp only [f] at he
    have h1 : a.1.val*q=c.1.val*q := by omega
    exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) h1)) (Fin.ext (by omega))
  have subset : univ.image f ⊆ z.reps ∪ z.reps.image z.flip := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    have ha := hf a
    by_cases h : f a ≤ z.flip (f a)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by omega,by omega,h⟩)
    · have he := z.flip_mod (f a) (by omega)
      exact mem_union_right _ (mem_image.mpr ⟨z.flip (f a),mem_filter.mpr
        ⟨mem_univ _,by omega,by omega,by rw [z.flip_flip]; exact le_of_not_ge h⟩,z.flip_flip _⟩)
  have hc := (card_le_card subset).trans (card_union_le _ _)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin] at hc
  have hu : (z.reps.image z.flip).card ≤ z.reps.card := card_image_le
  omega

def allReps := insert (⟨0,by have := z.t.isLt; omega⟩ : Fin (g*q)) z.reps

theorem many : colourDepth g b ≤ Fintype.card z.allReps := by
  have h := z.rep_count
  have hn : (⟨0,by have := z.t.isLt; omega⟩ : Fin (g*q)) ∉ z.reps := by simp [reps]
  rw [Fintype.card_coe,allReps,card_insert_of_not_mem hn,colourDepth]
  omega

theorem properties (i : z.allReps) :
    (i.val.val=0 ∨ 0 < i.val.val%q) ∧ i.val.val%q < b ∧ i.val ≤ z.flip i.val := by
  rcases mem_insert.mp i.property with h|h
  · rw [h]
    simp only [Nat.zero_mod,true_or,true_and]
    exact ⟨z.pos,by apply Fin.le_iff_val_le_val.mpr; simp⟩
  · obtain ⟨_,ha,hb,hc⟩ := mem_filter.mp h
    exact ⟨.inr ha,hb,hc⟩

def pair (i : z.allReps) : Counts (g*q) :=
  Pi.single i.val (if i.val.val = 0 then 0 else 1) + Pi.single (z.flip i.val) 1

theorem pair_mass (i : z.allReps) : Packets.mass (size q) (z.pair i) = b := by
  have add (v w : Counts (g*q)) : Packets.mass (size q) (v+w) =
      Packets.mass (size q) v + Packets.mass (size q) w := by
    simp [Packets.mass,mul_add,Finset.sum_add_distrib]
  obtain ⟨ha,hb,_⟩ := z.properties i
  rw [pair,add,mass_single,mass_single]
  simp only [size,z.flip_mod _ hb]
  by_cases h : i.val.val = 0
  · simp [h,z.pos.ne']
  · have hu := ha.resolve_left h
    rw [if_neg h,if_neg hu.ne',if_neg (by omega : b - i.val.val%q ≠ 0)]
    omega

theorem pair_support (i : z.allReps) (x : Fin (g*q)) (hx : z.pair i x ≠ 0) :
    x=i.val ∨ x=z.flip i.val := by
  contrapose! hx
  simp [pair,Pi.single_eq_of_ne hx.1,Pi.single_eq_of_ne hx.2]

theorem pair_disjoint (i j : z.allReps) (x : Fin (g*q)) (hne : i ≠ j)
    (hi : z.pair i x ≠ 0) : z.pair j x=0 := by
  by_contra hj
  have rep (a : z.allReps) (ha : z.pair a x ≠ 0) : min x (z.flip x) = a.val := by
    have h := (z.properties a).2.2
    rcases z.pair_support a x ha with rfl | rfl
    · exact min_eq_left h
    · rw [z.flip_flip,min_eq_right h]
  exact hne (Subtype.ext ((rep i hi).symm.trans (rep j hj)))

theorem pair_free (i : z.allReps) (x : Fin (g*q)) (h : b < x.val%q) :
    z.pair i x = 0 := by
  by_contra hi
  have hb := (z.properties i).2.1
  rcases z.pair_support i x hi with rfl | rfl
  · omega
  · rw [z.flip_mod _ hb] at h
    omega

theorem pair_avoid {a : Local (g*q) q b}
    (hz : g*q ∣ weight (rest q a.val.val) + z.t.val) (i : z.allReps) :
    ∃ x, positive q a.val.val x < z.pair i x := by
  by_contra! h
  have le : rest q a.val.val + z.pair i ≤ a.val.val :=
    (add_le_add le_rfl (show z.pair i ≤ positive q a.val.val from h)).trans_eq (split q a.val.val)
  have hw : weight (z.pair i) = z.t.val ∨ weight (z.pair i) = z.t.val + g*q := by
    rw [pair,weight_add,weight_single,weight_single]
    have := z.flip_sum i.val
    split <;> simp only [mul_one,mul_zero] <;> omega
  have nz : rest q a.val.val + z.pair i ≠ 0 := by
    intro he
    have hh := congrArg weight he
    rw [weight_add] at hh
    have w0 : weight (0 : Counts (g*q))=0 := by simp [weight]
    have := z.lower
    have := z.pos
    omega
  have he : g*q ∣ weight (rest q a.val.val + z.pair i) := by
    rw [weight_add]
    rcases hw with e|e
    · rwa [e]
    · rw [e,← add_assoc]
      exact dvd_add hz dvd_rfl
  have eq := a.val.property.2.2 _ le nz he
  have same : z.pair i = positive q a.val.val := add_left_cancel (eq.trans (split q a.val.val).symm)
  have bad := z.pair_mass i
  rw [same,positive_mass a] at bad
  have := z.room
  omega

end Aim

variable {g q b : ℕ}

def colourArg (g b q M : ℕ) := q+b+(b+1)*(b+1)+M*(colourDepth g b*b)

theorem colour_bound (hg : 0<g) (hb : 0<b) (room : 2*b<q) (spare : b+2<q) (M : ℕ) :
    localCount g b q * (M+1)^colourDepth g b ≤
      Nat.card (KernelCode g) * partitions g b * partitions g (colourArg g b q M) := by
  classical
  apply sum_profiles hg room
  intro m
  have hq : 0<q := by omega
  have hqn : q≤g*q := Nat.le_mul_of_pos_left q hg
  by_cases h : Nonempty (Fiber q b m)
  · obtain ⟨a⟩ := h
    obtain ⟨z,hz⟩ := aim_exists (by omega) (dvd_mul_left q g) hb spare a.val
    rw [a.property] at hz
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (colourDepth g b)) ≤ Fintype.card z.allReps by
        rw [Fintype.card_fin]; exact z.many)
    let P := z.pair ∘ e
    let enc (x : Fiber q b m) :
        {v : Packets.Level (@size (g*q) q) (q+b) // Packets.avoids P v.val} :=
      ⟨⟨positive q x.val.val.val,positive_mass x.val⟩,
        fun j => z.pair_avoid (a:=x.val) (by rw [x.property]; exact hz) (e j)⟩
    have hw (i : Fin (g*q)) := (size_bounds hq i).1
    letI := Packets.finite_level hw (q+b)
    have inj : Function.Injective enc := by
      intro x y he
      exact pos_inj (congrArg (fun p => p.val.val) he)
    have hcard := Nat.card_le_card_of_injective enc inj
    let i : Fin (g*q) := ⟨b+1,by omega⟩
    let j : Fin (g*q) := ⟨b+2,by omega⟩
    have hi : i.val%q=b+1 := Nat.mod_eq_of_lt (by dsimp [i]; omega)
    have hj : j.val%q=b+2 := Nat.mod_eq_of_lt spare
    have hh := Packets.two_spare_sizes (s:=q+b) (J:=b+1) (M:=M) (size q) hw P
      (fun k l x hkl => z.pair_disjoint _ _ x (e.injective.ne hkl))
      i j (by simp [size,hi]) (by simp [size,hj])
      (fun k => z.pair_free _ i (by omega)) (fun k => z.pair_free _ j (by omega))
    have hm : (∑ k, Packets.mass (size q) (P k)) = colourDepth g b*b := by
      simp [P,z.pair_mass]
    rw [hm] at hh
    exact (Nat.mul_le_mul_right _ hcard).trans (hh.trans
      (level_le_partitions hq rfl (by omega)))
  · letI : IsEmpty (Fiber q b m) := not_nonempty_iff.mp h
    simp

private theorem colour_window (g b q : ℕ) (hq : 1≤q) :
    q ≤ colourArg g b q (Nat.sqrt q) ∧ (colourArg g b q (Nat.sqrt q):ℝ) ≤ q +
      ((b:ℝ)+(b+1)*(b+1)+(colourDepth g b:ℝ)*b)*Real.sqrt q := by
  have hs : (Nat.sqrt q:ℝ)≤Real.sqrt q := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' q
  have one : 1≤Real.sqrt q := Real.one_le_sqrt.mpr (by exact_mod_cast hq)
  unfold colourArg
  constructor
  · omega
  · have hfixed := mul_le_mul_of_nonneg_left one
      (show (0:ℝ)≤(b:ℝ)+(b+1)*(b+1) by positivity)
    have hmul := mul_le_mul_of_nonneg_right hs
      (show (0:ℝ)≤(colourDepth g b:ℝ)*b by positivity)
    push_cast at *
    linarith

open Filter Asymptotics Deep

theorem colour_rate (hg : 0<g) (hb : 0<b) :
    (fun q => (localCount g b q:ℝ)) =O[atTop] unitRate g (colourDepth g b) := by
  obtain ⟨D,hD,hd⟩ := Deep.window hg _ _ (by positivity) (colour_window g b)
  have hp : 0≤price g b := by unfold price; positivity
  refine Asymptotics.IsBigO.of_bound (price g b * D) ?_
  filter_upwards [hd,eventually_gt_atTop (2*b+2)] with q h hq
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hh : (localCount g b q:ℝ)*(q:ℝ)^((colourDepth g b:ℝ)/2) ≤
      price g b * partitionPart g (colourArg g b q (Nat.sqrt q)) := by
    apply (mul_le_mul_of_nonneg_left (sqrt_factor q (colourDepth g b))
      (Nat.cast_nonneg (α:=ℝ) (localCount g b q))).trans
    unfold price partitionPart
    exact_mod_cast colour_bound (q:=q) hg hb (by omega) (by omega) (Nat.sqrt q)
  rw [unitRate, Real.norm_natCast, Real.norm_of_nonneg (by unfold partitionPart; positivity),
    ← mul_div_assoc, le_div_iff₀ (by positivity),Real.rpow_add qp,
    mul_comm ((q:ℝ)^colorOrder g),← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0≤(q:ℝ)^colorOrder g)).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left h hp

end
end A002956.LiftedParts

namespace A002956.Deep
open Filter Asymptotics Finset LiftedParts DeepProfile
noncomputable section
variable {g b j : ℕ}

/-- Only the first 1 + floor (2(j−1)/g) positive defects can enter order j. -/
theorem colour_vanish (hg : 0<g) (hb : 0<b) (hj : j < colourDepth g b) :
    DeepNewton.coeff (stencil g b) j = 0 := by
  have hr := (local_unweighted hg b (g+j.succ+1)).trans (z_unit hg j.succ)
  have ho := (((colour_rate hg hb).trans (unit_mono g hj)).sub hr).const_mul_left (g:ℝ)
  have ht : DeepNewton.apply (stencil g b) (partitionPart g) =O[atTop] unitRate g j.succ := by
    refine Asymptotics.IsBigO.congr_left ho ?_
    intro q
    simp only [Pi.sub_apply,sub_sub_cancel]
    exact mul_div_cancel₀ _ (by positivity : (g:ℝ)≠0)
  apply unique hg (DeepNewton.coeff (stencil g b)) _ (le_refl j)
  simpa only [sub_sub_cancel] using ht.sub (newton_rate hg b j)

/-- A finite sum with the sharpened cutoff, valid at every order. -/
theorem coeff_short (hg : 0<g) (hj : 0<j) :
    coeff g j = (∑ b ∈ range (2*(j-1)/g+2), DeepNewton.coeff (stencil g b) j) / (g:ℚ) := by
  rw [coeff]
  congr 1
  symm
  apply sum_subset
  · intro b hb
    have hu := Nat.div_le_self (2*(j-1)) g
    rw [mem_range] at hb
    rw [mem_kept,quarterCost]
    split <;> omega
  intro b _ hb
  rw [mem_range] at hb
  have hu : 2*(j-1) < (b-1)*g := (Nat.div_lt_iff_lt_mul hg).mp (by omega)
  rw [mul_comm (b-1)] at hu
  have hpos : 0<b := by
    by_contra! he
    simp [show b=0 by omega] at hu
  apply colour_vanish hg hpos
  unfold colourDepth
  omega

end
end A002956.Deep
