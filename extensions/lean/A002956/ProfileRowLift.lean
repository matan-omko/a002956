import A002956.ProfileRowLow

namespace A002956.ProfileRow
open Balance LiftedParts Finset
noncomputable section
variable {n g b q : ℕ}

def High (q : ℕ) (v : Counts n) : Prop :=
  ∀ i, rep q i.val≤0 → v i=0

def shade (g Q : ℕ) (i : Fin (g*Q)) : ZMod g := (i.val/Q:ℕ)

def seen (g b q : ℕ) (p : Counts (g*(q+b))) :=
  Transfer.reaches b (size (q+b)) (shade g (q+b)) p

theorem high_sub {v w : Counts n} (hw : w≤positive q v) : High q w := by
  intro i hi
  exact Nat.eq_zero_of_le_zero ((hw i).trans_eq (if_neg (not_lt.mpr hi)))

theorem high_eq {v : Counts n} (h : High q v) : positive q v=v := by
  funext i
  by_cases hi : 0<rep q i.val
  · exact if_pos hi
  · simp [positive,hi,h i (le_of_not_gt hi)]

theorem high_mass {v : Counts n} (h : High q v) :
    signedTotal q v = (Packets.mass (size q) v:ℤ) := by
  unfold signedTotal Packets.mass
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : 0<rep q i.val
  · rw [Nat.cast_mul,pos_size i hi]
  · simp [h i (le_of_not_gt hi)]

theorem low_eq {v : Counts n} (h : Low q v) : rest q v=v := by
  funext i
  by_cases hi : 0<rep q i.val
  · simp [rest,h i hi]
  · exact if_neg hi

theorem low_sub {v w : Counts n} (hw : w≤rest q v) : Low q w := by
  intro i hi
  exact Nat.eq_zero_of_le_zero ((hw i).trans_eq (if_pos hi))

theorem low_mass {v : Counts n} (h : Low q v) :
    signedTotal q v = -negativeMass q v := by
  unfold signedTotal negativeMass
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : 0<rep q i.val
  · simp [h i hi]
  · rw [max_eq_right (by omega),neg_mul,neg_neg]

theorem tint_add (g q : ℕ) (u v : Counts n) :
    tint g q (u+v) = tint g q u + tint g q v := by
  simp [tint,add_mul,sum_add_distrib]

theorem tint_dvd (hq : 0<q) (v : Counts (g*q)) (hz : signedTotal q v=0) :
    g*q∣weight v ↔ tint g q v=0 := by
  rw [signed_eq_weight,sub_eq_zero] at hz
  have he : weight v=(∑ i, v i * turns q i.val)*q := by
    rw [mul_comm (∑ i, v i * turns q i.val) q]
    simp only [mul_comm (v _) (turns _ _)]
    exact_mod_cast hz
  rw [he,Nat.mul_dvd_mul_iff_right hq,← ZMod.natCast_zmod_eq_zero_iff_dvd,Nat.cast_sum]
  simp only [Nat.cast_mul,tint]

theorem stretch_turn (hq : 0<q) (b : ℕ) (i : Fin (g*q)) (hi : 0<rep q i.val) :
    (stretch hq b i).val/(q+b) = turns q i.val := by
  have hm := Nat.mod_lt i.val hq
  have hr : ¬q<2*(i.val%q) := by
    rw [rep_eq_centered] at hi
    split at hi <;> omega
  rw [turns,if_neg hr,add_zero]
  dsimp [stretch]
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega : 0<q+b),
    Nat.div_eq_of_lt (by omega : i.val % q < q+b),zero_add]

theorem expand_tint (hq : 0<q) (b : ℕ) (v : Counts (g*q)) (h : High q v) :
    Transfer.color (shade g (q+b)) (expand hq b v) = tint g q v := by
  let f (j : Fin (g*(q+b))) := (expand hq b v j:ZMod g)*shade g (q+b) j
  have he : (∑ j ∈ univ.image (stretch hq b), f j) = ∑ j, f j := by
    apply sum_subset (subset_univ _)
    intro j _ hj
    have miss : ¬∃ i, stretch hq b i=j := by simpa using hj
    simp [f,expand,Function.extend_apply' _ _ _ miss]
  change (∑ j, f j) = _
  rw [← he,sum_image (stretch_inj hq b).injOn]
  apply sum_congr rfl
  intro i _
  unfold f
  rw [expand_at,high_eq h]
  by_cases hi : 0<rep q i.val
  · rw [shade,stretch_turn hq b i hi]
  · simp [h i (le_of_not_gt hi)]

def trim (hq : 0<q) (b : ℕ) (p : Counts (g*(q+b))) : Counts (g*q) :=
  fun i => if 0<rep q i.val then p (stretch hq b i) else 0

theorem trim_high (hq : 0<q) (b : ℕ) (p : Counts (g*(q+b))) :
    High q (trim hq b p) := fun _ hi => if_neg (not_lt.mpr hi)

theorem trim_exact (hq : 0<q) (room : 2*b<q) {p : Counts (g*(q+b))}
    (lo : Packets.mass (size (q+b)) p ≤ b) : expand hq b (trim hq b p)=p := by
  have h : Small q p b := by
    intro i hi
    have h1 := (single_le_sum (s:=univ) (fun j _ => Nat.zero_le (size (q+b) j*p j))
      (mem_univ i)).trans lo
    have hh := Nat.le_mul_of_pos_right (size (q+b) i) (Nat.pos_of_ne_zero hi)
    omega
  funext j
  by_cases hs : 2*size (q+b) j≤q
  · obtain ⟨i,hi,rfl⟩ := short_index hq j hs
    rw [expand_at,high_eq (trim_high hq b p)]
    exact if_pos hi
  have ha : expand hq b (trim hq b p) j=0 :=
    Classical.byContradiction (fun he => hs (expand_short hq b (trim hq b p) j he))
  have hb : p j=0 := Classical.byContradiction (fun he => hs (h j he))
  rw [ha,hb]

theorem seen_iff (hq : 0<q) (room : 2*b<q) (p : Counts (g*(q+b))) (m : ℕ) (r : ZMod g) :
    seen g b q p m r ↔ m≤b ∧ ∃ w≤trim hq b p, signedTotal q w=m ∧ tint g q w=r := by
  constructor
  · rintro ⟨hm,u,hu,hw,hc⟩
    have he := trim_exact hq room (hw.trans_le hm)
    refine ⟨hm,trim hq b u,?_,?_,?_⟩
    · intro i
      simp only [trim]
      split
      · exact hu _
      · exact le_rfl
    · rw [high_mass (trim_high hq b u)]
      have eh := expand_mass hq b (trim hq b u)
      rw [he,hw,high_eq (trim_high hq b u)] at eh
      exact_mod_cast eh.symm
    · rw [← expand_tint hq b _ (trim_high hq b u),he]
      exact hc
  · rintro ⟨hm,w,hw,hs,hc⟩
    have hh : High q w := fun i hi =>
      Nat.eq_zero_of_le_zero ((hw i).trans_eq (trim_high hq b p i hi))
    refine ⟨hm,expand hq b w,?_,?_,?_⟩
    · intro j
      by_cases e : ∃ i, stretch (g:=g) hq b i=j
      · obtain ⟨i,rfl⟩ := e
        rw [expand_at,high_eq hh]
        apply (hw i).trans
        unfold trim
        split <;> simp
      · rw [expand,Function.extend_apply' _ _ _ e]
        exact Nat.zero_le _
    · rw [expand_mass,high_eq hh]
      rw [high_mass hh] at hs
      exact_mod_cast hs
    · rw [expand_tint hq b w hh,hc]

end
end A002956.ProfileRow
