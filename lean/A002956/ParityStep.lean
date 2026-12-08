import A002956.SignedRelative

namespace A002956.Power
open Finset

/-- If the leading error vanishes, every new summand vanishes separately.
Thus the two successive approximations coincide exactly, at any input. -/
theorem signedApprox_eq_of_zero {b : Bool} {K n : ℕ} (h : signedProfile b K n = 0) :
    signedApprox b K n = signedApprox b (K+1) n := by
  have hh := (signedProfile_zero_iff b K n).mp h
  have top : ¬K+2 ∣ n := by
    apply hh _ (mem_Icc.mpr ⟨by omega,le_rfl⟩)
    exact ⟨by omega,Or.inl (by simpa using signed_const_ne (show 0<K+2 by omega))⟩
  rw [signedApprox_eq,signedApprox_eq,Deep.series,Deep.series,
    ←Nat.Icc_insert_succ_right (show 1 ≤ K+1+1 by omega),sum_insert (by simp),
    show Deep.row (K+1+1) (signedSource b (K+1)) (K+1+1) n = 0 by
      simp only [Deep.row,Deep.weight,if_neg top],zero_add]
  apply sum_congr rfl
  intro g hg
  by_cases hd : g ∣ n
  case neg => simp [Deep.row,Deep.weight,hd]
  have hu := (mem_Icc.mp hg).2
  by_cases he : (K+2-g)%2 = 0
  case neg =>
    simp only [Deep.row,signedSource,Deep.elementary,show (K+1+1-g)/2 = (K+1-g)/2 by omega]
    cases b <;> simp [Deep.elementary,show (K+1+1-g)/2 = (K+1-g)/2 by omega]
  have ha : ¬signedActive b K g := fun ha =>
    hh g (mem_Icc.mpr ⟨(mem_Icc.mp hg).1,by omega⟩) ha hd
  have hj : (K+2-g)/2 = (K+1-g)/2+1 := by omega
  have hc : Deep.coeff g ((K+1-g)/2+1) = 0 := by
    rw [←hj]
    exact Classical.byContradiction fun hn => ha ⟨he,Or.inl hn⟩
  have hs : signedSource b (K+1) g = signedSource b K g := by
    cases b
    · rfl
    have hw : Watson.coefficient g ((K+1-g)/2+1) = 0 := by
      rw [←hj]
      exact Classical.byContradiction fun hn => ha ⟨he,Or.inr ⟨rfl,by omega,hn⟩⟩
    funext m
    simp only [signedSource,if_true,Deep.elementary,Deep.basis,Watson.series,hj]
    rw [sum_range_succ _ ((K+1-g)/2+1),hw,zero_div,add_zero]
  simp only [Deep.row,hs,hj]
  simp only [sum_range_succ _ ((K+1-g)/2+1),hc,Rat.cast_zero,zero_mul,add_zero]

theorem signedApprox_even_odd (b : Bool) {K n : ℕ} (he : Even K) (ho : Odd n) :
    signedApprox b K n = signedApprox b (K+1) n := by
  apply signedApprox_eq_of_zero
  rw [signedProfile_zero_iff]
  intro g hg ha hd
  have h := ha.1
  have hu := (mem_Icc.mp hg).2
  rw [Nat.even_iff] at he
  have h₂ := Nat.even_iff.mp ((Nat.even_iff.mpr (show g%2=0 by omega)).trans_dvd hd)
  rw [Nat.odd_iff] at ho
  omega

end A002956.Power
