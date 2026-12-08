import A002956.ProfileRowKernel

namespace A002956.ProfileRow
open Filter Balance LiftedParts Finset
noncomputable section
variable {g q n : ℕ}

theorem pick (f : Fin n → ℤ) (v : Counts n)
    (h : ∑ i, max 0 (f i) * (v i:ℤ)=1) :
    ∃ a, f a=1 ∧ ∀ i, 0<f i → v i=oneCopy a i := by
  let u (i : Fin n) := max 0 (f i) * (v i:ℤ)
  have hu (i : Fin n) (_ : i∈univ) : 0≤u i := mul_nonneg (le_max_left _ _) (by positivity)
  have hp : ∃ a, u a≠0 := by
    by_contra! hh
    have he : ∑ i, u i=0 := sum_eq_zero (fun i _ => hh i)
    exact zero_ne_one (he.symm.trans h)
  obtain ⟨a,ha⟩ := hp
  have ub (i : Fin n) : u i≤1 := (single_le_sum hu (mem_univ i)).trans_eq h
  have h1 : u a=1 := by have := ub a; have := hu a (mem_univ a); omega
  have ha0 : 0<f a := by
    by_contra! hn
    simp [u,max_eq_left hn] at ha
  have ha1 : 0<v a := by
    by_contra! hn
    have hv : v a=0 := by omega
    simp [u,hv] at ha
  have hm : f a*(v a:ℤ)=1 := by simpa [u,max_eq_right ha0.le] using h1
  have fa : f a=1 := by
    have := mul_le_mul_of_nonneg_left (show (1:ℤ)≤v a by omega) ha0.le
    nlinarith
  refine ⟨a,fa,?_⟩
  intro i hi
  by_cases he : i=a
  · subst i
    rw [fa,one_mul] at hm
    simp [oneCopy]; omega
  have hs := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,a} : Finset (Fin n)))
    (f:=u) (fun j hj _ => hu j hj)
  rw [sum_pair he,h1,show ∑ j, u j=1 from h] at hs
  have hz : u i≤0 := by omega
  unfold u at hz
  rw [max_eq_right hi.le] at hz
  have hv : (v i:ℤ)≤0 := nonpos_of_mul_nonpos_right hz hi
  simp [oneCopy,Pi.single_eq_of_ne he]; omega

def minus (hq : 2<q) (c : Fin g) : Fin (g*q) :=
  ⟨c.val*q+(q-1),by
    have h := Nat.mul_le_mul_right q (show c.val+1≤g from c.isLt)
    rw [Nat.add_mul,one_mul] at h
    omega⟩

def plus (hq : 2<q) (d : Fin g) : Fin (g*q) :=
  ⟨d.val*q+1,by
    have h := Nat.mul_le_mul_right q (show d.val+1≤g from d.isLt)
    rw [Nat.add_mul,one_mul] at h
    omega⟩

theorem minus_rep (hq : 2<q) (c : Fin g) : rep q (minus hq c).val= -1 := by
  have hm : (minus hq c).val%q=(q-1) := by
    dsimp [minus]
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  rw [rep_eq_centered,hm,if_pos (by omega)]
  omega

theorem plus_rep (hq : 2<q) (d : Fin g) : rep q (plus hq d).val=1 := by
  have hm : (plus hq d).val%q=1 := by
    dsimp [plus]
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  rw [rep_eq_centered,hm,if_neg (by omega)]
  omega

theorem minus_inj (hq : 2<q) : Function.Injective (minus (g:=g) hq) := by
  intro c d he
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0<q)
    (Nat.add_right_cancel (show c.val*q+(q-1)=d.val*q+(q-1) from congrArg Fin.val he)))

theorem plus_inj (hq : 2<q) : Function.Injective (plus (g:=g) hq) := by
  intro c d he
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0<q)
    (Nat.add_right_cancel (show c.val*q+1=d.val*q+1 from congrArg Fin.val he)))

theorem exactly_minus (hq : 2<q) (v : Counts (g*q)) (h : negativeMass q v=1) :
    ∃ c : Fin g, ∀ i, rep q i.val<0 → v i=oneCopy (minus hq c) i := by
  obtain ⟨a,ha,hf⟩ := pick (fun i => -rep q i.val) v h
  have hm : a.val%q=q-1 := by
    have := Nat.mod_lt a.val (show 0<q by omega)
    rw [rep_eq_centered] at ha
    split at ha <;> omega
  let c := divIndex (by omega : 0<q) a
  have he : minus hq c=a := by
    apply Fin.ext
    change a.val/q*q+(q-1)=a.val
    rw [← hm,mul_comm,add_comm,Nat.mod_add_div]
  refine ⟨c,?_⟩
  rw [he]
  exact fun i hi => hf i (by omega)

theorem exactly_plus (hq : 2<q) (v : Counts (g*q)) (h : negativeMass q v=1)
    (hz : signedTotal q v=0) :
    ∃ d : Fin g, ∀ i, 0<rep q i.val → v i=oneCopy (plus hq d) i := by
  have he : ∑ i : Fin (g*q), max 0 (rep q i.val)*(v i:ℤ)=1 := by
    rw [show (1:ℤ)=signedTotal q v+negativeMass q v by omega, signedTotal,negativeMass,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← add_mul,show rep q i.val+max 0 (-rep q i.val)=max 0 (rep q i.val) by omega]
  obtain ⟨a,ha,hf⟩ := pick (fun i => rep q i.val) v he
  have hm : a.val%q=1 := by
    have := Nat.mod_lt a.val (show 0<q by omega)
    rw [rep_eq_centered] at ha
    split at ha <;> omega
  let d := divIndex (by omega : 0<q) a
  have hd : plus hq d=a := by
    apply Fin.ext
    change a.val/q*q+1=a.val
    rw [← hm,mul_comm,add_comm,Nat.mod_add_div]
  exact ⟨d,hd.symm ▸ hf⟩

end
end A002956.ProfileRow
