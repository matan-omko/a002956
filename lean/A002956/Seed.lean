import A002956.Layers

namespace A002956.Layers

/-- For k in [2h,10h], the small types of weights at most 6h supply
(h-1)|ker| mutually disjoint pairs of the prescribed total weight and lift. -/
theorem seed {ι G : Type*} [AddCommGroup G] {q : ℕ} (A : Finset ι)
    (w : ι → ℤ) (label : ι → G) (proj : G →+ ZMod q) [Fintype proj.ker]
    (base : ℤ →+ G) (section_law : ∀ t : ℤ, proj (base t) = (t : ZMod q))
    (h : ℕ) (bad : Finset (ℕ × proj.ker))
    (few : bad.card < (h-1)*Fintype.card proj.ker)
    (available : ∀ j : ℕ, 1≤j → j≤6*h → ∀ c : proj.ker, (j,c)∉bad →
      ∃ i ∈ A, w i=(j:ℤ) ∧ label i=base j+c.val) :
    Covers A w label proj (2*(h:ℤ)) (10*(h:ℤ)) := by
  classical
  intro t tl th x hx
  let k := t.toNat
  have kt : (k:ℤ)=t := Int.toNat_of_nonneg (by omega)
  have lo : 2*h≤k := by exact_mod_cast (show 2*(h:ℤ)≤(k:ℤ) by omega)
  have hi : k≤10*h := by exact_mod_cast (show (k:ℤ)≤10*(h:ℤ) by omega)
  let target : proj.ker := ⟨x-base t,by simp [AddMonoidHom.mem_ker,map_sub,hx,section_law]⟩
  let left (i : Fin (h-1)) := max 1 (k-6*h) + i.val
  let right (i : Fin (h-1)) := k-left i
  have bounds (i : Fin (h-1)) :
      1≤left i ∧ left i≤6*h ∧ 1≤right i ∧ right i≤6*h ∧
      2*left i<k ∧ k<2*right i ∧ left i+right i=k := by
    have := i.isLt
    dsimp [left,right]
    omega
  let l (z : Fin (h-1) × proj.ker) := (left z.1, z.2)
  let r (z : Fin (h-1) × proj.ker) := (right z.1, target-z.2)
  have dis (i j : Fin (h-1) × proj.ker) :
      l i=l j ∨ l i=r j ∨ r i=l j ∨ r i=r j → i=j := by
    intro he
    have bi := bounds i.1
    have bj := bounds j.1
    rcases he with e|e|e|e
    · have hw : left i.1 = left j.1 := congrArg Prod.fst e
      exact Prod.ext (Fin.ext (Nat.add_left_cancel hw)) (congrArg (fun z : ℕ × proj.ker => z.2) e)
    · have hw : left i.1 = right j.1 := congrArg Prod.fst e
      omega
    · have hw : right i.1 = left j.1 := congrArg Prod.fst e
      omega
    · have hw : right i.1 = right j.1 := congrArg Prod.fst e
      have hw' : left i.1 = left j.1 := by omega
      have hc : target-i.2 = target-j.2 := congrArg Prod.snd e
      exact Prod.ext (Fin.ext (Nat.add_left_cancel hw')) (sub_right_inj.mp hc)
  obtain ⟨z,hd1,hd2⟩ := intact_pair bad l r dis (by simpa using few)
  have b := bounds z.1
  obtain ⟨i,hiA,wi,li⟩ := available (left z.1) b.1 b.2.1 z.2 hd1
  obtain ⟨j,hjA,wj,lj⟩ := available (right z.1) b.2.2.1 b.2.2.2.1 (target-z.2) hd2
  have ij : i≠j := by rintro rfl; omega
  have sumW : (left z.1:ℤ)+(right z.1:ℤ)=t := by
    rw [← kt]
    exact_mod_cast b.2.2.2.2.2.2
  refine ⟨{i,j},Finset.insert_subset_iff.mpr ⟨hiA, Finset.singleton_subset_iff.mpr hjA⟩,?_,?_⟩
  · simpa [Finset.sum_pair ij,wi,wj] using sumW
  · rw [Finset.sum_pair ij,li,lj]
    change base (left z.1) + z.2.val + (base (right z.1)+(x-base t-z.2.val)) = x
    rw [← sumW, map_add]
    abel

/-- From availability of small types and bounds on the rest to every lift in
[6h,s-6h]. A holds one copy of each available type, B supplies extra small
copies, and D contains the remaining occurrences. -/
theorem regular_core {ι G : Type*} [DecidableEq ι] [AddCommGroup G] {q : ℕ}
    (A B D : Finset ι) (w : ι → ℤ) (label : ι → G) (proj : G →+ ZMod q)
    [Fintype proj.ker] (base : ℤ →+ G) (section_law : ∀ t : ℤ, proj (base t) = (t : ZMod q))
    (h : ℕ) (bad : Finset (ℕ × proj.ker)) (few : bad.card < (h-1)*Fintype.card proj.ker)
    (available : ∀ j : ℕ, 1≤j → j≤6*h → ∀ c : proj.ker, (j,c)∉bad →
      ∃ i ∈ A, w i=(j:ℤ) ∧ label i=base j+c.val)
    (ab : Disjoint A B) (rest : Disjoint (A∪B) D)
    (wc : ∀ i ∈ (A∪B)∪D, proj (label i) = (w i : ZMod q))
    (small : ∀ i ∈ B, 0≤w i ∧ w i ≤ 6*(h:ℤ))
    (cap : ∀ i ∈ D, 0≤w i ∧ w i ≤ 8*(h:ℤ)+(∑ j ∈ B, w j)+1)
    {s : ℤ} (total : ∑ i ∈ (A∪B)∪D, w i = s)
    (overlap : 2*(∑ i ∈ A, w i) ≤ s+20*(h:ℤ)+1) :
    Covers ((A∪B)∪D) w label proj (6*(h:ℤ)) (s-6*(h:ℤ)) := by
  refine full_core A B D w label proj (seed A w label proj base section_law h bad few available)
    ab rest wc ?_ ?_ total (by omega) ?_
  · intro i hi
    obtain ⟨hp,hu⟩ := small i hi
    exact ⟨hp,by omega⟩
  · intro i hi
    obtain ⟨hp,hu⟩ := cap i hi
    exact ⟨hp,by omega⟩
  · rw [Finset.sum_union rest,Finset.sum_union ab] at total
    omega

end A002956.Layers
