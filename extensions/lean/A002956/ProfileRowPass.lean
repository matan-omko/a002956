import A002956.ProfileRowLift

namespace A002956.ProfileRow
open Balance LiftedParts Finset
noncomputable section
variable {n g b q : ℕ}

theorem neg_low (q : ℕ) (v : Counts n) :
    negativeMass q (rest q v)=negativeMass q v := by
  apply sum_congr rfl
  intro i _
  by_cases hi : 0<rep q i.val
  · simp [max_eq_left (by omega : -rep q i.val≤0)]
  · simp [rest,hi]

theorem neg_pos (q : ℕ) (v : Counts n) : 0≤negativeMass q v :=
  sum_nonneg (fun _ _ => mul_nonneg (le_max_left _ _) (by positivity))

theorem neg_le {v w : Counts n} (hw : w≤v) (q : ℕ) :
    negativeMass q w ≤ negativeMass q v :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hw i) (le_max_left 0 _))

theorem high_nil (hq : 0<q) {v : Counts n} (hv : High q v) (hs : signedTotal q v=0) :
    v=0 := by
  rw [high_mass hv] at hs
  have hh : Packets.mass (size q) v=0 := by exact_mod_cast hs
  funext i
  have he := (single_le_sum (s:=univ) (fun j _ => Nat.zero_le (size q j*v j))
    (mem_univ i)).trans_eq hh
  exact Nat.eq_zero_of_le_zero ((Nat.le_mul_of_pos_left _ (size_bounds hq i).1).trans he)

theorem pass_of_checks (room : 2*b<q) {v : Counts (g*q)} {p : Counts (g*(q+b))}
    (h : Checks g b q v p) : Pass g q (rest q v) (seen g b q p) := by
  have hq : 0<q := by omega
  intro w hw hn hs
  obtain ⟨_,u,hu,hsu,htu⟩ := (seen_iff hq room p _ _).mp hs
  have hl : w+u ≤ v := by
    apply (add_le_add hw (show u ≤ positive q v from hu.trans ?_)).trans_eq (LiftedParts.split _ _)
    intro i
    by_cases hi : 0<rep q i.val
    · simp [trim,positive,hi,h.matchPos hq i hi]
    · simp [trim,positive,hi]
  have hne : w+u≠0 := by
    intro e
    apply hn
    exact le_antisymm (le_self_add.trans_eq e) (fun _ => Nat.zero_le _)
  have hz : signedTotal q (w+u)=0 := by
    rw [signed_add,low_mass (low_sub hw),hsu,Int.toNat_of_nonneg (neg_pos _ _),neg_add_cancel]
  apply h.safe _ hl hne _ hz
  rw [tint_dvd hq _ hz,tint_add,htu,add_neg_cancel]

theorem checks_of_pass (room : 2*b<q) {v : Counts (g*q)} {p : Counts (g*(q+b))}
    (hm : Packets.mass (size (q+b)) p=q+b) (hneg : negativeMass q v=b)
    (he : ∀ hq : 0<q, ∀ i : Fin (g*q), 0<rep q i.val → p (stretch hq b i)=v i)
    (hb : ∀ hq : 0<q, ∃ l : Ledger g b, Reads hq l v)
    (hp : Pass g q (rest q v) (seen g b q p)) : Checks g b q v p := by
  refine ⟨hm,hneg,?_,he,hb⟩
  intro w hw hn hd hs
  have hq : 0<q := by omega
  have ht := (tint_dvd hq w hs).mp hd
  have hh : signedTotal q (rest q w) + signedTotal q (positive q w)=0 := by
    rw [← signed_add,LiftedParts.split,hs]
  have hr : rest q w ≤ rest q v := by
    intro i
    simp only [rest]
    split
    · exact le_rfl
    · exact hw i
  have hneq : rest q w ≠ 0 := by
    intro hz
    have hzero : signedTotal q (rest q w)=0 := by simp [hz,signedTotal]
    have hpu := high_nil hq (high_sub (q:=q) (v:=w) le_rfl) (by omega)
    exact hn (by rw [← LiftedParts.split q w,hz,hpu,zero_add])
  apply hp _ hr hneq
  apply (seen_iff hq room p _ _).mpr
  have hu := (neg_le hr q).trans_eq ((neg_low q v).trans hneg)
  refine ⟨by omega,positive q w,?_,?_,?_⟩
  · intro i
    by_cases hi : 0<rep q i.val
    · simp only [trim,positive,if_pos hi,he hq i hi]; exact hw i
    · simp [trim,positive,hi]
  · rw [low_mass (low_sub (q:=q) (v:=w) le_rfl)] at hh
    rw [Int.toNat_of_nonneg (neg_pos _ _)]
    omega
  · rw [← LiftedParts.split q w,tint_add] at ht
    exact eq_neg_of_add_eq_zero_right ht

theorem low_record {l : Ledger g b} (hq : 0<q) (v : Counts (g*q)) :
    Reads hq l (rest q v) ↔ Reads hq l v := by
  unfold Reads
  have he (i : Fin (g*q)) (hi : rep q i.val≤0) : rest q v i=v i := if_neg (not_lt.mpr hi)
  constructor
  · intro h i hi
    simpa only [he i hi] using h i hi
  · intro h i hi
    rw [he i hi]
    exact h i hi

theorem valid_of_checks (room : 2*b<q) {v : Counts (g*q)} {p : Counts (g*(q+b))}
    (h : Checks g b q v p) : ValidLow g b q (seen g b q p) (rest q v) := by
  refine ⟨low_sub le_rfl,(neg_low _ _).trans h.neg,?_,pass_of_checks room h⟩
  intro hq
  obtain ⟨l,hl⟩ := h.bounded hq
  exact ⟨l,(low_record hq v).mpr hl⟩

theorem rest_trim (hq : 0<q) {l : Counts (g*q)} (hl : Low q l) (p : Counts (g*(q+b))) :
    rest q (l+trim hq b p)=l := by
  funext i
  by_cases hi : 0<rep q i.val
  · simp [rest,hi,hl i hi]
  · simp [rest,trim,hi]

theorem checks_of_valid (hq : 0<q) (room : 2*b<q) {l : Counts (g*q)} {p : Counts (g*(q+b))}
    (hm : Packets.mass (size (q+b)) p=q+b) (hl : ValidLow g b q (seen g b q p) l) :
    Checks g b q (l+trim hq b p) p := by
  apply checks_of_pass room hm
  · rw [← neg_low,rest_trim hq hl.low,hl.neg]
  · intro _ i hi
    simp [trim,hi,hl.low i hi]
  · intro h
    obtain ⟨tag,ht⟩ := hl.bounded h
    refine ⟨tag,(low_record h _).mp ?_⟩
    rw [rest_trim hq hl.low]; exact ht
  · rw [rest_trim hq hl.low]; exact hl.pass

end
end A002956.ProfileRow
