import Application

namespace Minimax.A002956Result
open Design
theorem design_ten : design 10 = {2,3,5,7,8,27} := by
  have hp : primes 10 = {2,3,5,7} := by decide +kernel
  have h2 : Nat.log 2 10 = 3 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  have h3 : Nat.log 3 10 = 2 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  have h5 : Nat.log 5 10 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  have h7 : Nat.log 7 10 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  simp only [design,slots,hp,Finset.biUnion_insert,Finset.singleton_biUnion,h2,h3,h5,h7]
  decide +kernel

theorem cost_ten : cost 10 = 6 := by
  rw [← card_design, design_ten]
  decide +kernel

theorem cost_eleven : cost 11 = 7 := by
  have h : Threshold (10+1) := Or.inl (by decide)
  rw [show 11 = 10 + 1 by rfl, cost_succ, if_pos h, cost_ten]

theorem six : IsLeast (attainable 6 10) (diag 10 / 20) := by
  have h := optimal (b := 6) (m := 11) (by decide) cost_ten.le
    (show 6 < cost 11 by rw [cost_eleven]; decide)
  have h11 : sharp 11 = diag 10 / 20 := by
    have hp : Nat.Prime 11 := by decide
    rw [sharp,if_pos hp, Nat.totient_prime hp]
    norm_num
    ring
  rwa [h11] at h

theorem six_attained : IsLeast (best ({2,3,5,7,8,27} : Finset ℕ) 10) (diag 10 / 20) := by
  rw [← design_ten]
  obtain ⟨m,hm⟩ := exists_first_missing (design 10).finite_toSet
  have h := (Design.covers_iff hm).mp (design_covers 10)
  have hl : m ≤ 11 := by
    by_contra! hn
    have hc := cost_le ((Design.covers_iff hm).mpr hn)
    rw [cost_eleven,card_design,cost_ten] at hc
    omega
  have he : m = 11 := by omega
  subst m
  have hopt := fixed (design 10).finite_toSet (design_pos _) hm
  have ho := optimal (m := 11) (b := 6) (by decide) cost_ten.le (by rw [cost_eleven]; decide)
  have hval : sharp 11 = diag 10 / 20 := ho.unique six
  rwa [hval] at hopt
end Minimax.A002956Result
