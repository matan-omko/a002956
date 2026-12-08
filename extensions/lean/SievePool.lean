import SievePhase

/-! Once the nonpositive and small positive multiplicities are fixed,
the only remaining test is the total positive mass. -/
namespace A002956.ColorSieve
open Balance LiftedParts Finset
noncomputable section
variable {g b q : ℕ}

def extra (w : Slots g q b) : Counts (g*q) :=
  fun i => if h : High q b i then (w ⟨i,h⟩).val else 0

lemma pm_add (v u : Counts (g*q)) : pm q (v+u) = pm q v + pm q u := by
  unfold pm Packets.mass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [positive,Pi.add_apply]; split <;> simp [mul_add]

lemma pm_extra (w : Slots g q b) : pm q (extra w) =
    ∑ i : HighIx g q b, size q i.val * (w i).val := by
  have he : ∑ i : HighIx g q b, size q i.val * (w i).val =
      ∑ i : HighIx g q b, size q i.val * extra w i.val :=
    sum_congr rfl fun i _ => by simp [extra,i.property]
  rw [he,restricted (fun i => size q i * extra w i)]
  unfold pm Packets.mass
  refine sum_congr rfl fun i _ => ?_
  by_cases h : High q b i
  · have hp : 0 < rep q i.val := by unfold High at h;omega
    simp [positive,hp,h]
  · simp [positive,extra,h]

lemma weight_extra (w : Slots g q b) : weight (extra w) =
    ∑ i : HighIx g q b, i.val.val * (w i).val := by
  have he : ∑ i : HighIx g q b, i.val.val * (w i).val =
      ∑ i : HighIx g q b, i.val.val * extra w i.val :=
    sum_congr rfl fun i _ => by simp [extra,i.property]
  rw [he,restricted (fun i => i.val * extra w i)]
  unfold weight
  refine sum_congr rfl fun i _ => ?_
  by_cases h : High q b i <;> simp [extra,h]

lemma pm_eq (v : Counts (g*q)) :
    (pm q v:ℤ) = signedTotal q v + negativeMass q v := by
  unfold pm Packets.mass signedTotal negativeMass
  rw [Nat.cast_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hp : 0 < rep q i.val
  · simp [positive,hp,pos_size i hp,max_eq_left (neg_nonpos.mpr hp.le)]
  · simp [positive,hp,max_eq_right (neg_nonneg.mpr (le_of_not_gt hp)),neg_mul]

lemma eligible_of_frame {u v : Counts (g*q)} (hv : Eligible q b v)
    (he : frame q b u = frame q b v) (hs : pm q u = q+b) : Eligible q b u := by
  have low (i) (hi : ¬ High q b i) : u i = v i := by simpa [frame,hi] using congrFun he i
  have hn : negativeMass q u = b := by
    rw [← hv.negative]
    unfold negativeMass
    refine sum_congr rfl fun i _ => ?_
    by_cases h : High q b i
    · have hp : 0 ≤ rep q i.val := by unfold High at h;omega
      simp [max_eq_left (neg_nonpos.mpr hp)]
    · rw [low i h]
  have hm := pm_eq u (q:=q)
  refine ⟨by omega,hn,?_⟩
  intro w hw hz hd hsum
  apply hv.safe w _ hz hd hsum
  intro i
  by_cases h : High q b i
  · rw [low_test hn hw hsum i h]
    exact Nat.zero_le _
  · exact (hw i).trans_eq (low i h)

def pick (v : Pool g b q) : Slots g q b := fun i =>
  ⟨v.val i.val,by
    have hp : 0 < rep q i.val.val := by have := i.property; unfold High at this;omega
    have he := (single_le_sum (s:=univ)
      (f:=fun j => size q j * positive q v.val j) (fun j _ => Nat.zero_le _)
      (mem_univ i.val)).trans_eq (pmass v.property)
    have hs : 0 < size q i.val := by have := pos_size i.val hp;omega
    simp only [positive,if_pos hp] at he
    exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ hs).trans he)⟩

lemma join_pick (v : Pool g b q) : frame q b v.val + extra (pick v) = v.val := by
  funext i
  by_cases h : High q b i <;> simp [extra,frame,pick,h]

lemma frame_join (v : Counts (g*q)) (w : Slots g q b) :
    frame q b (frame q b v + extra w) = frame q b v := by
  funext i
  by_cases h : High q b i <;> simp [extra,frame,h]

lemma pool_sum [Fintype (Pool g b q)] (f : Counts (g*q) → ℂ) :
    (∑ v : Pool g b q, f v.val) =
    ∑ l ∈ (univ : Finset (Pool g b q)).image (fun v => frame q b v.val),
      ∑ w : Slots g q b, if pm q (l + extra w) = q+b then f (l + extra w) else 0 := by
  classical
  let S := (univ : Finset (Pool g b q)).image (fun v => frame q b v.val)
  rw [← sum_product' (s:=S),← sum_filter]
  apply sum_bij (fun v _ => (frame q b v.val,pick v))
  · intro v _
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_image.mpr ⟨v,mem_univ _,rfl⟩,mem_univ _⟩,?_⟩
    dsimp only
    rw [join_pick]
    exact pmass v.property
  · intro v _ w _ he
    apply Subtype.ext
    have h := congrArg (fun x : Counts (g*q) × Slots g q b => x.1 + extra x.2) he
    simpa only [join_pick] using h
  · rintro ⟨l,w⟩ hp
    obtain ⟨hmem,hs⟩ := mem_filter.mp hp
    obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_product.mp hmem).1
    let u : Pool g b q :=
      ⟨frame q b v.val + extra w,eligible_of_frame v.property (frame_join v.val w) hs⟩
    refine ⟨u,mem_univ _,Prod.ext (frame_join v.val w) ?_⟩
    change pick u = w
    funext i
    apply Fin.ext
    simp [pick,u,frame,extra,i.property]
  · intro v _
    dsimp only
    rw [join_pick]

end
end A002956.ColorSieve
