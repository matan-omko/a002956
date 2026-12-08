import A002956.ProfileRowUnit

namespace A002956.ProfileRow
open Balance LiftedParts Finset
noncomputable section
variable {g q : ℕ}

def HasMinus (hq : 2<q) (c : Fin g) (v : Counts (g*q)) : Prop :=
  ∀ i, rep q i.val<0 → v i=oneCopy (minus hq c) i

theorem neg_one {hq : 2<q} {c : Fin g} {v : Counts (g*q)}
    (h : HasMinus hq c v) : negativeMass q v=1 := by
  unfold negativeMass
  rw [sum_eq_single (minus hq c)]
  · rw [h _ (by rw [minus_rep]; decide),minus_rep]
    simp [oneCopy]
  · intro i _ hi
    by_cases hn : rep q i.val<0
    · simp [h i hn,oneCopy,Pi.single_eq_of_ne hi]
    rw [max_eq_left (by omega),zero_mul]
  · simp

def mix (hq : 2<q) (c d : Fin g) (u : Counts g) : Counts (g*q) :=
  Descent.expand (n:=g*q) rfl (by omega : 0<q) u + oneCopy (minus hq c) + oneCopy (plus hq d)

theorem mix_dvd (hq : 2<q) (c d : Fin g) (u : Counts g) :
    g*q ∣ weight (mix hq c d u) ↔ g ∣ weight u + c.val + 1 + d.val := by
  rw [mix,weight_add,weight_add,weight_oneCopy,weight_oneCopy,Descent.expanded_weight]
  have he : weight u*q+(minus hq c).val+(plus hq d).val=(weight u+c.val+1+d.val)*q := by
    dsimp [minus,plus]
    simp only [Nat.add_mul,one_mul]
    omega
  rw [he,Nat.mul_dvd_mul_iff_right (by omega : 0<q)]

theorem mix_zero (hq : 2<q) (c d : Fin g) (u : Counts g) :
    signedTotal q (mix hq c d u)=0 := by
  have he : signedTotal q (Descent.expand (n:=g*q) rfl (by omega : 0<q) u)=0 := by
    apply sum_eq_zero
    intro i _
    by_cases hi : ∃ j : Fin g, Descent.emb (n:=g*q) rfl (by omega : 0<q) j=i
    · obtain ⟨j,rfl⟩ := hi
      exact mul_eq_zero_of_left (kern_rep (by omega : 0<q) j) _
    · rw [Descent.expand,Function.extend_apply' _ _ _ hi]; simp
  have hs (i : Fin (g*q)) : signedTotal q (oneCopy i)=rep q i.val := by
    simp [signedTotal,oneCopy,Pi.single_apply,mul_ite,sum_ite_eq']
  rw [mix,signed_add,signed_add,he,hs,hs,minus_rep,plus_rep]
  norm_num

theorem mix_eval (hq : 2<q) (c d : Fin g) (u : Counts g) (i : Fin (g*q)) :
    mix hq c d u i =
      if rep q i.val=0 then u (divIndex (by omega : 0<q) i)
      else if rep q i.val<0 then oneCopy (minus hq c) i else oneCopy (plus hq d) i := by
  have qp : 0<q := by omega
  rw [mix,Pi.add_apply,Pi.add_apply]
  by_cases hz : rep q i.val=0
  · have hm : i≠minus hq c := by intro e; rw [e,minus_rep] at hz; omega
    have hp : i≠plus hq d := by intro e; rw [e,plus_rep] at hz; omega
    simp only [hz,if_true,oneCopy,Pi.single_eq_of_ne hm,Pi.single_eq_of_ne hp,add_zero]
    exact (congrArg (Descent.expand (n:=g*q) rfl qp u) (kern_div qp i hz).symm).trans
      (Descent.expanded (n:=g*q) rfl qp u _)
  have hh : ¬∃ j : Fin g, Descent.emb (n:=g*q) rfl qp j=i := by
    rintro ⟨j,rfl⟩
    exact hz (kern_rep qp j)
  rw [Descent.expand,Function.extend_apply' _ _ _ hh,zero_add,if_neg hz]
  split
  · next hn =>
    have hp : i≠plus hq d := by intro e; rw [e,plus_rep] at hn; omega
    simp [oneCopy,Pi.single_eq_of_ne hp]
  · next hn =>
    have hm : i≠minus hq c := by intro e; rw [e,minus_rep] at hn; omega
    simp [oneCopy,Pi.single_eq_of_ne hm]

def Ban (k : Counts g) (c d : Fin g) := ∃ u≤k, g∣weight u+c.val+1+d.val

theorem blocked (hq : 2<q) (x : Full g 1 q) {c : Fin g} (hc : HasMinus hq c x.val.1)
    (d : Fin g) (hd : Ban (readsKernel (by omega : 0<q) x.val.1) c d) :
    x.val.1 (plus hq d)=0 := by
  obtain ⟨u,hu,he⟩ := hd
  by_contra h
  have hw : mix hq c d u ≤ x.val.1 := by
    intro i
    rw [mix_eval]
    split
    · next hz =>
      have hle := hu (divIndex (by omega : 0<q) i)
      rwa [readsKernel,kern_div _ i hz] at hle
    split
    · next hn => exact (hc i hn).ge
    by_cases hi : i=plus hq d
    · subst i; simpa [oneCopy] using Nat.pos_of_ne_zero h
    · simp [oneCopy,Pi.single_eq_of_ne hi]
  have hn : mix hq c d u≠0 := by
    intro hh
    have heq := congrFun hh (plus hq d)
    simp [mix_eval,plus_rep,oneCopy] at heq
  exact x.property.safe _ hw hn ((mix_dvd hq c d u).mpr he) (mix_zero hq c d u)

theorem screened (hq : 2<q) {v : Counts (g*q)} {c : Fin g} (hc : HasMinus hq c v)
    (hk : ZeroFree (readsKernel (by omega : 0<q) v))
    (hp : ∀ d, Ban (readsKernel (by omega : 0<q) v) c d → v (plus hq d)=0)
    (w : Counts (g*q)) (hw : w≤v) (hn : w≠0) (hd : g*q∣weight w) (hs : signedTotal q w=0) :
    False := by
  have qp : 0<q := by omega
  have neg (i : Fin (g*q)) (hi : rep q i.val<0) (he : i≠minus hq c) : w i=0 := by
    have := hw i
    simp [hc i hi,oneCopy,Pi.single_eq_of_ne he] at this
    exact this
  by_cases h0 : w (minus hq c)=0
  · apply hn
    apply kernel_zero qp hk hw hd
    have pos (i : Fin (g*q)) (hi : w i≠0) : 0≤rep q i.val := by
      by_contra hh
      exact hi (neg i (lt_of_not_ge hh) (fun e => hi (e.symm ▸ h0)))
    intro i hi
    have hz : rep q i.val*(w i:ℤ)≤0 := by
      apply le_trans _ (le_of_eq hs)
      apply single_le_sum (s:=univ) (f:=fun j : Fin (g*q) => rep q j.val*(w j:ℤ)) _ (mem_univ _)
      intro j _
      by_cases hj : w j=0
      · simp [hj]
      · exact mul_nonneg (pos j hj) (by positivity)
    exact le_antisymm (nonpos_of_mul_nonpos_left hz (by positivity)) (pos i hi)
  have hm : HasMinus hq c w := by
    intro i hi
    by_cases he : i=minus hq c
    · subst i
      have := hw (minus hq c)
      rw [hc _ hi] at this
      simp [oneCopy] at this ⊢
      omega
    simp [neg i hi he,oneCopy,Pi.single_eq_of_ne he]
  obtain ⟨d,hpos⟩ := exactly_plus hq w (neg_one hm) hs
  let u := readsKernel qp w
  have he : mix hq c d u=w := by
    funext i
    rw [mix_eval]
    split
    · next he => exact congrArg w (kern_div qp i he)
    split
    · next hlt => exact (hm i hlt).symm
    · exact (hpos i (by omega)).symm
  have hb : Ban (readsKernel qp v) c d :=
    ⟨u,fun _ => hw _,(mix_dvd hq c d u).mp (he.symm ▸ hd)⟩
  have hh := hw (plus hq d)
  rw [hp d hb,hpos _ (by rw [plus_rep]; decide)] at hh
  simp [oneCopy] at hh

end
end A002956.ProfileRow
