import A002956.CoreTypes

namespace A002956.CoreTypes
open Records LiftedParts Finset
noncomputable section
variable {n g q h s : ℕ}

def take (a : Atom n) (v : Counts n) := univ.filter (fun j : Occ a => j.2.val < v j.1)

theorem take_sum (a : Atom n) (v : Counts n) (le : v≤a.val) (f : Fin n → ℤ) :
    ∑ j ∈ take a v, f j.1 = ∑ i, f i*(v i:ℤ) := by
  rw [take,sum_filter,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  change (∑ j : Fin (a.val i), if j.val<v i then f i else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => if j<v i then f i else 0),← sum_filter]
  have hh : (range (a.val i)).filter (fun j => j<v i) = range (v i) := by
    ext j; simp only [mem_filter,mem_range]; exact and_iff_right_of_imp (fun h => lt_of_lt_of_le h (le i))
  rw [hh,sum_const,card_range,nsmul_eq_mul,mul_comm]

structure Positive (q : ℕ) (v : Counts n) (s : ℕ) : Prop where
  pos : ∀ i, v i ≠ 0 → 0 < rep q i.val
  mass : Packets.mass (size q) v = s

theorem take_weight {a : Atom n} {v : Counts n} (le : v≤a.val) (p : Positive q v s) :
    ∑ j ∈ take a v, wt q a j = (s:ℤ) := by
  unfold wt
  rw [take_sum a v le (fun i => rep q i.val),← p.mass,Packets.mass,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : v i=0
  · simp [h]
  · rw [Nat.cast_mul,pos_size i (p.pos i h)]

variable [NeZero n]

/-- A test on the multiplicities of a single positive subpartition.
Each good type supplies two distinct occurrences. The first copies seed
the interval and the second copies absorb all weights through g*h^2. -/
theorem has_core (hd : q∣n) (hn : n=g*q) (hh : 2≤h) (hq : 12*h<q)
    {a : Atom n} {v : Counts n} (le : v≤a.val) (p : Positive q v s)
    (hi : s≤q) (lo : q+18*h≤2*s)
    (few : (gaps q h v).card < (h-1)*g)
    (cap : ∀ i, v i≠0 → size q i ≤ h*h*g) :
    HasCore hd a (6*(h:ℤ)) := by
  classical
  letI := Fintype.ofFinite (proj hd).ker
  let U := take a v
  let E := missing hd h v
  let G := band hd h \ E
  have cg := colors hd hn (by omega)
  have few' : E.card < (h-1)*Fintype.card (proj hd).ker := by
    rw [cg]; exact (missing_le hd hq v).trans_lt few
  have isGood (z : ↥G) := mem_sdiff.mp z.property
  have avail (z : ↥G) : 2 ≤ v (idx hd z.val) := by
    by_contra! lt
    exact (isGood z).2 (mem_filter.mpr ⟨(isGood z).1,lt⟩)
  let pick (k : Fin 2) (z : ↥G) : Occ a :=
    ⟨idx hd z.val,⟨k.val,k.isLt.trans_le ((avail z).trans (le _))⟩⟩
  let row (k : Fin 2) := univ.image (pick k)
  have inside (k : Fin 2) : row k ⊆ U := by
    intro i hi
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,k.isLt.trans_le (avail z)⟩
  have w (k : Fin 2) (z : ↥G) : wt q a (pick k z) = (z.val.1:ℤ) :=
    (idx_wt hd hq _ (isGood z).1).1
  have inj (k : Fin 2) : Function.Injective (pick k) := by
    intro x y he
    exact Subtype.ext (idx_inj hd hq (isGood x).1 (isGood y).1 (congrArg Sigma.fst he))
  have eq (k : Fin 2) : (∑ i ∈ row k, wt q a i) = ∑ z ∈ G, (z.1:ℤ) := by
    rw [show row k=univ.image (pick k) from rfl,sum_image (inj k).injOn]
    simp_rw [w]
    exact sum_coe_sort G (fun z => (z.1:ℤ))
  have enough : (h:ℤ)*h*g ≤ ∑ i ∈ row 1, wt q a i := by
    rw [eq]
    have hv := reserve h hh E few'
    rw [cg] at hv
    exact hv
  have apart : Disjoint (row 0) (row 1) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,he⟩ := mem_image.mp hj
    have he' : (1:ℕ)=0 := congrArg (fun z : Occ a => z.2.val) he
    omega
  let D := U \ (row 0 ∪ row 1)
  have dis : Disjoint (row 0 ∪ row 1) D := disjoint_sdiff
  have cover : (row 0 ∪ row 1) ∪ D = U := union_sdiff_of_subset (union_subset (inside 0) (inside 1))
  have total : ∑ i∈U, wt q a i = (s:ℤ) := take_weight le p
  have member (i : Occ a) (hi : i∈U) : v i.1≠0 := by
    have lt : i.2.val < v i.1 := (mem_filter.mp hi).2
    omega
  have pos (i : Occ a) (hi : i∈U) : 0≤wt q a i := (p.pos _ (member i hi)).le
  have over : 2 * (∑ i∈row 0, wt q a i) ≤ (s:ℤ)+20*h+1 := by
    have hsub := sum_le_sum_of_subset_of_nonneg (f:=wt q a)
      (union_subset (inside 0) (inside 1)) (fun i hi _ => pos i hi)
    rw [sum_union apart,eq,eq,total] at hsub
    rw [eq]; omega
  have hmass : 18*h≤s := by omega
  refine ⟨U,s,by omega,by omega,by omega,by omega,pos,total,?_⟩
  change Layers.Covers U (wt q a) (label a) (proj hd) _ _
  rw [← cover]
  apply Layers.regular_core (row 0) (row 1) D _ _ (proj hd) (Int.castAddHom (ZMod n))
    (fun t => by change ZMod.castHom hd (ZMod q) (t:ZMod n) = _; rw [map_intCast])
    h E few' _ apart dis (fun i _ => label_proj hd a i) _ _ (cover.symm ▸ total) over
  · intro j hj hu c hc
    let z : ↥G := ⟨(j,c),mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hj,hu⟩,mem_univ _⟩,hc⟩⟩
    refine ⟨pick 0 z,mem_image_of_mem _ (mem_univ _),w 0 z,?_⟩
    change ((idx hd z.val).val:ZMod n) = ((j:ℤ):ZMod n)+c.val
    rw [idx_val,Int.cast_natCast]
  · intro i hi
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    rw [w]
    have hz := (mem_Icc.mp (mem_product.mp (isGood z).1).1).2
    exact ⟨by positivity, by exact_mod_cast hz⟩
  · intro i hi
    have hu : i∈U := (mem_sdiff.mp hi).1
    have low : wt q a i ≤ (h:ℤ)*h*g := by
      change rep q i.1.val ≤ _
      rw [← pos_size i.1 (p.pos _ (member i hu))]
      exact_mod_cast cap i.1 (member i hu)
    exact ⟨pos i hu,by omega⟩

end
end A002956.CoreTypes
