import A002956.Conclusion

namespace A002956.ProfileRow
open Balance LiftedParts Finset
noncomputable section

variable {g b q : ℕ}

/-- Hold the residue color fixed and enlarge the block of positive weights from q
to q+b. Only indices with positive centered representative are used for decoding. -/
def stretch (hq : 0<q) (b : ℕ) (i : Fin (g*q)) : Fin (g*(q+b)) :=
  ⟨i.val/q*(q+b)+i.val%q, by
    have hl := Nat.mul_le_mul_right (q+b)
      (show i.val/q+1≤g from (Nat.div_lt_iff_lt_mul hq).mpr i.isLt)
    rw [Nat.add_mul,one_mul] at hl
    have := Nat.mod_lt i.val hq
    omega⟩

theorem stretch_mod (hq : 0<q) (b : ℕ) (i : Fin (g*q)) :
    (stretch hq b i).val%(q+b)=i.val%q := by
  dsimp [stretch]
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt
    ((Nat.mod_lt _ hq).trans_le (Nat.le_add_right _ _))]

theorem stretch_inj (hq : 0<q) (b : ℕ) : Function.Injective (stretch (g:=g) hq b) := by
  intro i j h
  have hm : i.val%q=j.val%q := by rw [← stretch_mod hq b,h,stretch_mod]
  have he := congrArg Fin.val h
  dsimp only [stretch] at he
  rw [hm] at he
  have hc := Nat.eq_of_mul_eq_mul_right (show 0<q+b by omega) (Nat.add_right_cancel he)
  apply Fin.ext
  rw [← Nat.mod_add_div i.val q,hm,hc,Nat.mod_add_div]

theorem stretch_pos (hq : 0<q) (b : ℕ) (i : Fin (g*q)) (hi : 0<rep q i.val) :
    size (q+b) (stretch hq b i)=size q i ∧ 2*size q i≤q := by
  rw [rep_eq_centered] at hi
  have := Nat.mod_lt i.val hq
  simp only [size,stretch_mod]
  split_ifs at hi ⊢ <;> omega

theorem short_index (hq : 0<q) (j : Fin (g*(q+b))) (hj : 2*size (q+b) j≤q) :
    ∃ i : Fin (g*q), 0<rep q i.val ∧ stretch hq b i=j := by
  have hr : 0 < j.val%(q+b) ∧ 2*(j.val%(q+b))≤q := by
    unfold size at hj
    split at hj <;> omega
  have hk : j.val/(q+b)<g := (Nat.div_lt_iff_lt_mul (by omega : 0<q+b)).mpr j.isLt
  let i : Fin (g*q) := ⟨j.val/(q+b)*q+j.val%(q+b), by
    have hh := Nat.mul_le_mul_right q (show j.val/(q+b)+1≤g from hk)
    rw [Nat.add_mul,one_mul] at hh
    omega⟩
  have hm : i.val%q=j.val%(q+b) := by
    dsimp [i]
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have hc : i.val/q=j.val/(q+b) := by
    have hh := Nat.mod_add_div i.val q
    rw [hm,mul_comm q] at hh
    apply Nat.eq_of_mul_eq_mul_right hq
    change j.val%(q+b)+i.val/q*q=j.val/(q+b)*q+j.val%(q+b) at hh
    omega
  refine ⟨i,?_,Fin.ext ?_⟩
  · rw [rep_eq_centered,hm,if_neg (by omega)]
    omega
  · dsimp only [stretch]
    rw [hc,hm,mul_comm,Nat.add_comm,Nat.mod_add_div]

def expand (hq : 0<q) (b : ℕ) (v : Counts (g*q)) : Counts (g*(q+b)) :=
  Function.extend (stretch hq b) (positive q v) (fun _ => 0)

theorem expand_at (hq : 0<q) (b : ℕ) (v : Counts (g*q)) (i : Fin (g*q)) :
    expand hq b v (stretch hq b i)=positive q v i := by
  unfold expand
  exact (stretch_inj hq b).extend_apply _ _ _

theorem expand_mass (hq : 0<q) (b : ℕ) (v : Counts (g*q)) :
    Packets.mass (size (q+b)) (expand hq b v) = Packets.mass (size q) (positive q v) := by
  let f (j : Fin (g*(q+b))) := size (q+b) j * expand hq b v j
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
  rw [expand_at]
  by_cases h : 0<rep q i.val
  · rw [(stretch_pos hq b i h).1]
  · simp [positive,h]

def Small (q : ℕ) {N : ℕ} (v : Counts N) (b : ℕ) : Prop :=
  ∀ j, v j≠0 → 2*size (q+b) j ≤ q

theorem expand_short (hq : 0<q) (b : ℕ) (v : Counts (g*q)) :
    Small q (expand hq b v) b := by
  intro j hj
  by_cases e : ∃ i, stretch (g:=g) hq b i=j
  · obtain ⟨i,rfl⟩ := e
    rw [expand_at] at hj
    have hp : 0<rep q i.val := by by_contra he; simp [positive,he] at hj
    rw [(stretch_pos hq b i hp).1]
    exact (stretch_pos hq b i hp).2
  · simp only [expand,Function.extend_apply' _ _ _ e,ne_eq,not_true_eq_false] at hj

end
end A002956.ProfileRow
