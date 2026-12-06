import A002956.PrimePivot

/-! A ratio refinement using only the labels tied at the maximum. -/
namespace A002956.Ratio
open Finset

section Selector
variable {G : Type*} [Group G] [DecidableEq G] (r : G → ℕ)

/-- Score the oriented pivot x by its best nonidentity relative label.
A lone pivot has score infinity. -/
def score (S : Finset G) (x : G) : WithTop ℕ :=
  S.inf (fun y => if x = y then ⊤ else ↑(r (x⁻¹ * y)))

def pick (S : Finset G) : Finset G :=
  S.filter (fun x => ∀ y ∈ S, score r S x ≤ score r S y)

theorem nonempty {S : Finset G} (hs : S.Nonempty) : (pick r S).Nonempty := by
  obtain ⟨x,hx,hm⟩ := exists_min_image S (score r S) hs
  exact ⟨x,mem_filter.mpr ⟨hx,hm⟩⟩

theorem translate (S : Finset G) (u : G) :
    pick r (S.image (u * ·)) = (pick r S).image (u * ·) := by
  have he (x : G) : score r (S.image (u * ·)) (u*x) = score r S x := by
    simp only [score,inf_image,Function.comp_def,mul_right_inj,mul_inv_rev,
      mul_assoc,inv_mul_cancel_left]
  rw [pick, filter_image, pick]
  apply congrArg (image (u * ·))
  apply filter_congr
  intro x _
  rw [forall_mem_image]
  simp only [he]

/-- Once the least nonidentity tied label has appeared in sorted order,
a single smaller directed ratio excludes the entire branch. -/
theorem eligible {S : Finset G} {a : G} (h1 : 1 ∈ S) (ha : a ∈ S) (hne : a ≠ 1)
    (hfirst : ∀ y ∈ S, y ≠ 1 → r a ≤ r y) :
    1 ∈ pick r S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r a ≤ r (x⁻¹*y) := by
  have he : score r S 1 = ↑(r a) := by
    apply le_antisymm
    · apply (Finset.inf_le (f := fun y => if 1 = y then (⊤ : WithTop ℕ)
        else ↑(r ((1:G)⁻¹ * y))) ha).trans
      simp [Ne.symm hne]
    · apply Finset.le_inf
      intro y hy
      split_ifs with h
      · exact le_top
      simp only [inv_one,one_mul,WithTop.coe_le_coe]
      exact WithTop.coe_le_coe.mpr (hfirst y hy (Ne.symm h))
  rw [pick,mem_filter,and_iff_right h1,he]
  constructor
  · intro h x hx y hy hxy
    have hh := (h x hx).trans (Finset.inf_le (f := fun z => if x = z then (⊤ : WithTop ℕ)
      else ↑(r (x⁻¹ * z))) hy)
    simpa [hxy] using hh
  · intro h x hx
    apply Finset.le_inf
    intro y hy
    split_ifs with hxy
    · exact le_top
    exact WithTop.coe_le_coe.mpr (h x hx y hy hxy)

/-- Given an edge of minimum rank the selector is one set intersection. -/
theorem edge {S : Finset G} {a z : G} (hz : z ∈ S) (hza : z*a ∈ S)
    (ha : a ≠ 1) (hmin : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r a ≤ r (x⁻¹*y))
    (hinj : Function.Injective r) :
    pick r S = S.filter (fun x => x*a ∈ S) := by
  have lbl (x : G) (hx : x ∈ S) : ↑(r a) ≤ score r S x := by
    apply Finset.le_inf
    intro y hy
    split_ifs with he
    · exact le_top
    exact WithTop.coe_le_coe.mpr (hmin x hx y hy he)
  have hit (x : G) (hx : x*a ∈ S) : score r S x ≤ ↑(r a) := by
    apply (Finset.inf_le (f := fun y => if x = y then (⊤ : WithTop ℕ)
      else ↑(r (x⁻¹ * y))) hx).trans
    simp [ha,Ne.symm ha]
  apply filter_congr
  intro x hx
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := exists_mem_eq_inf S ⟨x,hx⟩
      (fun y => if x = y then (⊤ : WithTop ℕ) else ↑(r (x⁻¹ * y)))
    have heq := he.symm.trans (le_antisymm ((h z hz).trans (hit z hza)) (lbl x hx))
    split_ifs at heq with hxy
    · exact absurd heq (WithTop.top_ne_coe)
    rw [← hinj (WithTop.coe_injective heq),mul_inv_cancel_left]
    exact hy
  · exact fun h y hy => (hit x h).trans (lbl y hy)

theorem prune {S T : Finset G} {a : G} (h : S ⊆ T) (h1 : 1 ∈ S) (ha : a ∈ S)
    (hne : a ≠ 1) (hfirst : ∀ y ∈ T, y ≠ 1 → r a ≤ r y)
    (hbad : 1 ∉ pick r S) : 1 ∉ pick r T := by
  intro hgood
  have hb := (eligible r (h h1) (h ha) hne hfirst).mp hgood
  exact hbad ((eligible r h1 ha hne (fun y hy => hfirst y (h hy))).mpr
    fun x hx y hy => hb x (h hx) y (h hy))

open PrimeTies in
/-- With a fixed prefix pivot, a suffix needs only its peak and tied set. -/
theorem merge {P T : Multiset G} (h : Disjoint P.toFinset T.toFinset) (h1 : 1 ∈ top P) :
    (peak P < peak T → 1 ∉ pick r (top (P+T))) ∧
    (peak T ≤ peak P → pick r (top (P+T)) =
      pick r (top P ∪ (if peak P = peak T then top T else ∅))) := by
  refine ⟨fun ht hm => (not_le_of_gt ht) ((mem_top_add_iff h h1).mp (mem_filter.mp hm).1), ?_⟩
  exact fun ht => congrArg (pick r) (top_add h ht)

end Selector

open PrimePivot
attribute [local instance] PrimePivot.action
noncomputable section

theorem prime_weighted (p : ℕ) [Fact p.Prime] (r : (ZMod p)ˣ → ℕ) :
    letI := Fintype.ofFinite (AvoidZero p)
    ((a p - 1 : ℕ) : ℚ) =
      ∑ v : AvoidZero p with 1 ∈ pick r (PrimeTies.top (bag v)),
        ((p-1 : ℕ) : ℚ) / (pick r (PrimeTies.top (bag v))).card := by
  letI := Fintype.ofFinite (AvoidZero p)
  rw [← cardinal, Nat.card_eq_fintype_card]
  have he (u : (ZMod p)ˣ) (v : AvoidZero p) :
      pick r (top (u • v)) = (pick r (top v)).image (u * ·) := by
    rw [top_turn,translate]
  simpa only [Fintype.card_units,ZMod.card,top_bag] using
    weighted (fun v : AvoidZero p => pick r (top v)) he (fun v => nonempty r (top_nonempty v))

/-- If the tied set contains the pivot 1 and the label 2, count directed doublings. -/
theorem doubling {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)ˣ}
    {b : (ZMod p)ˣ} (hb : b.val.val = 2) (h1 : 1 ∈ S) (h2 : b ∈ S) :
    pick (fun u => u.val.val) S = S.filter (fun x => x*b ∈ S) := by
  have ho : ((1 : (ZMod p)ˣ).val).val = 1 := by
    letI : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    exact ZMod.val_one p
  have hi : Function.Injective (fun u : (ZMod p)ˣ => u.val.val) :=
    fun _ _ h => Units.ext (ZMod.val_injective p h)
  apply edge _ h1 (by simpa using h2)
  · intro h
    rw [h,ho] at hb
    contradiction
  · intro x _ y _ hxy
    let u := x⁻¹*y
    have hu : u ≠ 1 := by simpa [u,inv_mul_eq_one] using hxy
    have hn : u.val.val ≠ 1 := fun h => hu (hi (h.trans ho.symm))
    have hp := ZMod.val_pos.mpr (Units.ne_zero u)
    change b.val.val ≤ u.val.val
    omega
  · exact hi

end
end A002956.Ratio
