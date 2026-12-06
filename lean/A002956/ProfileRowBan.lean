import A002956.ProfileRowScreen
import A002956.KernelHistogram
import A002956.CoefficientAvoid

namespace A002956.ProfileRow
open Balance LiftedParts Finset
open scoped Classical
noncomputable section
variable {g q : ℕ}

def complement (c t : Fin g) : Fin g :=
  ⟨g-1-((t.val+c.val)%g),by have := c.isLt; omega⟩

theorem comp_eq (c t d : Fin g) :
    complement c t=d ↔ g ∣ t.val+c.val+1+d.val := by
  have hg : 0<g := by have := c.isLt; omega
  have hm := Nat.mod_lt (t.val+c.val) hg
  have hd := d.isLt
  have he : g∣t.val+c.val+1+d.val ↔ g∣(t.val+c.val)%g+(1+d.val) := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod,Nat.add_assoc]
  rw [he,Fin.ext_iff]
  change g-1-((t.val+c.val)%g)=d.val ↔ _
  constructor
  · intro h
    rw [show (t.val+c.val)%g+(1+d.val)=g by omega]
  · intro hh
    have hlo := Nat.le_of_dvd (by omega) hh
    obtain ⟨k,hk⟩ := hh
    have h1 : k≤1 := by
      by_contra! h
      have := Nat.mul_le_mul_left g (show 2≤k by omega)
      omega
    interval_cases k <;> simp only [Nat.mul_zero,Nat.mul_one] at hk <;> omega

theorem comp_inj (c : Fin g) : Function.Injective (complement c) := by
  intro t r h
  have hh := congrArg Fin.val h
  dsimp only [complement] at hh
  have hg : 0<g := by have := c.isLt; omega
  have hm := Nat.mod_lt (t.val+c.val) hg
  have hm' := Nat.mod_lt (r.val+c.val) hg
  have he : t.val+c.val ≡ r.val+c.val [MOD g] := by
    change (t.val+c.val)%g=(r.val+c.val)%g
    omega
  exact Fin.ext ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) he).eq_of_lt_of_lt t.isLt r.isLt)

def slot (hq : 2<q) (d : Fin g) := stretch (by omega : 0<q) 1 (plus hq d)

def forbids (hq : 2<q) (k : Counts g) (c : Fin g) :=
  (univ.filter (fun t : Fin g => ∃ w≤k, weight w%g=t.val)).image (fun t => slot hq (complement c t))

theorem forbid_card (hq : 2<q) (k : Counts g) (c : Fin g) :
    (forbids hq k c).card = KernelCount.reach k := by
  apply card_image_of_injective
  exact (stretch_inj (by omega : 0<q) 1).comp ((plus_inj hq).comp (comp_inj c))

theorem slot_wt (hq : 2<q) (d : Fin g) : size (q+1) (slot hq d)=1 := by
  have h : 0<rep q (plus hq d).val := by rw [plus_rep]; decide
  rw [slot,(stretch_pos (by omega : 0<q) 1 _ h).1]
  have hh := pos_size (plus hq d) h
  rw [plus_rep] at hh
  omega

theorem ban_iff (hq : 2<q) (k : Counts g) (c : Fin g) (p : Counts (g*(q+1))) :
    (∀ i∈forbids hq k c, p i=0) ↔ (∀ d, Ban k c d → p (slot hq d)=0) := by
  have hg : 0<g := by have := c.isLt; omega
  have he (w : Counts g) (d : Fin g) :
      g ∣ weight w+c.val+1+d.val ↔ g ∣ weight w%g+c.val+1+d.val := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero]
    simp only [Nat.add_assoc,Nat.mod_add_mod]
  constructor
  · intro h d hd
    obtain ⟨w,hw,hh⟩ := hd
    let t : Fin g := ⟨weight w%g,Nat.mod_lt _ hg⟩
    apply h
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,w,hw,rfl⟩,
      congrArg (slot hq) ((comp_eq c t d).mpr ((he w d).mp hh))⟩
  · intro h i hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    obtain ⟨w,hw,hw'⟩ := (mem_filter.mp ht).2
    apply h
    refine ⟨w,hw,(he _ _).mpr ?_⟩
    rw [hw']
    exact (comp_eq c t _).mp rfl

abbrev Allowed (hq : 2<q) (k : Counts g) (c : Fin g) :=
  {p : Packets.Level (@size (g*(q+1)) (q+1)) (q+1) //
      ∀ i∈forbids hq k c, p.val i=0}

theorem allowed_count (hq : 2<q) (hbig : g≤q+1) (k : Counts g) (c : Fin g) :
    (Nat.card (Allowed hq k c):ℝ)=backward (partitionPart g) (KernelCount.reach k) (q+1) := by
  have hw : ∀ i∈forbids hq k c, size (q+1) i=1 := by
    intro i hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    exact slot_wt hq _
  have hs : (forbids hq k c).card≤q+1 := (forbid_card hq k c).trans_le
    ((KernelCount.reach_le k).trans hbig)
  rw [← forbid_card hq k c]
  exact avoid_ones (by omega) _ hw hs

end
end A002956.ProfileRow
