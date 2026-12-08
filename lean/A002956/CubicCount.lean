import A002956.CubicPositive
import A002956.NewtonSignNeg

/-! # Weighted cubic profiles

Singleton exclusions either leave the lower half empty or select one
exceptional small part. The two-part exclusions have no exception. -/
namespace A002956.Cubic
open Finset
open scoped Classical
variable {b m s : ℕ} {x : Pos b}

private theorem exclusive (hs : s=1 ∨ s=2) (hb : b=3*m+2*s)
    {k : ℕ} (hk : k∈range (m/2+1)) (hx : band s (m-k) (3*k+s) x)
    {t d : ℕ} (ht : m/2 ≤ t) (hy : band s t d x) : d=3*k+s := by
  rw [mem_range] at hk
  let i : Fin b := ⟨3*k+s-1,by omega⟩
  have hi : i.val+1=3*k+s := by dsimp [i]; omega
  have he := hx i (.inr ⟨by omega,by omega⟩)
  have hf := hy i (.inr ⟨by omega,by omega⟩)
  rw [if_pos hi] at he
  split at hf <;> omega

private theorem singleton_count (hs : s=1 ∨ s=2) (hb : b=3*m+2*s)
    (hc : ∀ i : Fin b, (i.val+1)%3=0 → (x i).val=b/(i.val+1)) :
    (if ¬reach x b 0 then 1 else 0 : ℕ) =
      (if band s (m/2) 0 x then 1 else 0) +
      ∑ j ∈ range (m/2+1), if band s (m-j) (3*j+s) x then 1 else 0 := by
  simp only [single_split hs hb hc]
  by_cases h : ∃ k ∈ range (m/2+1), band s (m-k) (3*k+s) x
  · rw [if_pos (.inr h)]
    obtain ⟨k,hk,hx⟩ := h
    have hh : ¬ band s (m/2) 0 x := by
      intro hy
      have := exclusive hs hb hk hx le_rfl hy
      omega
    rw [if_neg hh,zero_add,sum_eq_single_of_mem k hk,if_pos hx]
    intro j hj hjk
    apply if_neg
    intro hy
    have := exclusive hs hb hk hx (show m/2 ≤ m-j by have := mem_range.mp hj; omega) hy
    omega
  · simp only [or_iff_left h]
    rw [sum_eq_zero,add_zero]
    intro j hj
    exact if_neg (fun hy => h ⟨j,hj,hy⟩)

variable {R : Type*} [CommRing R]

private theorem uncapped (z : R) (hz : z^3=1) (x : Pos b)
    (hc : ¬ ∀ i : Fin b, (i.val+1)%3=0 → (x i).val=b/(i.val+1)) :
    (∏ i, wt z i (x i).val) = 0 := by
  push_neg at hc
  obtain ⟨i,hi,he⟩ := hc
  have hl : (x i).val < b/(i.val+1) := by have := (x i).isLt; omega
  have hp : z^(i.val+1) = 1 := by
    obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero hi
    rw [hj,pow_mul,hz,one_pow]
  apply prod_eq_zero (mem_univ i)
  rw [wt,if_pos hl,hp,sub_self,mul_zero]

theorem weighted_zero (z : R) (hz : z^3=1) {b : ℕ} (hb : 0 < b) (hd : b%3=0) (x : Pos b) :
    (∏ i, wt z i (x i).val) * ((Nat.card {v : Balance.Ledger 1 b //
        ProfileRow.Admissible (reach x) v}):R) = 0 := by
  by_cases hc : ∀ i : Fin b, (i.val+1)%3=0 → (x i).val=b/(i.val+1)
  · rw [ledger_zero x hb hd hc,Nat.cast_zero,mul_zero]
  · rw [uncapped z hz x hc,zero_mul]

theorem weighted_count (z : R) (hz : z^3=1) {b m s : ℕ} (hs : s=1 ∨ s=2)
    (hb : b=3*m+2*s) (x : Pos b) :
    (∏ i, wt z i (x i).val) * ((Nat.card {v : Balance.Ledger 1 b //
        ProfileRow.Admissible (reach x) v}):R) =
      (if band s (m/2) 0 x then ∏ i, wt z i (x i).val else 0) +
      ∑ j ∈ range (m/2+1),
        ((if band s (m-j) (3*j+s) x then ∏ i, wt z i (x i).val else 0) +
         (if band s (m-j) 0 x then ∏ i, wt z i (x i).val else 0)) := by
  by_cases hc : ∀ i : Fin b, (i.val+1)%3=0 → (x i).val=b/(i.val+1)
  · rw [ledger_count x hs hb hc,singleton_count hs hb hc,add_assoc,←sum_add_distrib,
      Nat.cast_add,mul_add,Nat.cast_sum,mul_sum]
    congr 1
    · split <;> simp
    apply sum_congr rfl
    intro j hj
    simp only [double_iff hs hb hc hj]
    split_ifs <;> simp [mul_two]
  · simp [uncapped z hz x hc]

end A002956.Cubic
