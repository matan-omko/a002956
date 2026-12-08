import A002956.ShapeStageBounds

namespace A002956.Shape
open Descent
set_option maxHeartbeats 2000000
theorem power_margin {t : ℕ} (ht : 10000≤t) {k a b : ℕ}
    (he : a≤b) (hk : k<10000^(b-a)) : k*t^a<t^b := by
  have ht' : 0<t := by omega
  calc
    k*t^a < t^(b-a)*t^a :=
      Nat.mul_lt_mul_of_pos_right (hk.trans_le (Nat.pow_le_pow_left ht _)) (by positivity)
    _ = t^b := by rw [← pow_add, Nat.sub_add_cancel he]

theorem span {n t h q L : ℕ} (hn : Numerics n t) (ng : n=h*q)
    (len : narrow n*L ≤ rounds n*q) : h*L≤2*t^69 := by
  have ht : 0<t := lt_of_lt_of_le (by decide) hn.big
  apply Nat.le_of_mul_le_mul_left _ (show 0<t^60 by positivity)
  calc
    _ = h*(t^60*L) := by ring
    _ ≤ h*(rounds n*q) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hn.narrow_le).trans len)
    _ = rounds n*n := by rw [ng]; ring
    _ ≤ t*(2*t^128) := Nat.mul_le_mul hn.logle hn.upper
    _ = _ := by ring

theorem final_bounds {n t : ℕ} (h : Numerics n t) {p : ℕ} (hp : 1<p) (hd : p∣n)
    (_hn : narrow n ≤ rounds n*p) :
    let L:=rounds n*p/narrow n
    let cost:=8*(16*t^52)
    2*rounds n*cost≤SieveRates.cutoff n ∧ cost*L<p ∧
    cost*L*n≤SieveRates.cutoff n^2*p ∧ 4*rounds n*cost≤SieveRates.scrap n ∧ 2*L<p := by
  intro L cost
  have ht : 0<t := lt_of_lt_of_le (by decide) h.big
  have hcost : 2≤cost := by
    have hc := Nat.pow_pos (n:=52) ht
    unfold cost
    omega
  have sh : 2*rounds n*cost<t^60 := by
    calc
      _ ≤ 2*t*cost := by gcongr; exact h.logle
      _ = 256*t^53 := by unfold cost; ring
      _ < _ := power_margin h.big (by decide) (by decide)
  have len : narrow n*L≤rounds n*p := Nat.mul_div_le _ _
  have cl : cost*L<p := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (narrow n))
    calc
      _ = cost*(narrow n*L) := by ring
      _ ≤ cost*(rounds n*p) := Nat.mul_le_mul_left _ len
      _ = rounds n*cost*p := by ring
      _ < narrow n*p := Nat.mul_lt_mul_of_pos_right
        (lt_of_le_of_lt (by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide : 0<2)) (sh.trans_le h.narrow_le)) (by omega)
  refine ⟨sh.le.trans ((Nat.pow_le_pow_right ht (show 60≤61 by decide)).trans h.cutoff_le), cl, ?_, ?_,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hcost) cl⟩
  · have ng := (Nat.div_mul_cancel hd).symm
    have hs := span h ng len
    calc
      _ = cost*((n/p)*L)*p := by
        conv => lhs; rw [ng]
        ring
      _ ≤ cost*(2*t^69)*p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = 256*t^121*p := by unfold cost; ring
      _ ≤ t^122*p := Nat.mul_le_mul_right _ (power_margin h.big (by decide) (by decide)).le
      _ = (t^61)^2*p := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.cutoff_le 2)
  · calc
      _ ≤ 4*t*cost := by gcongr; exact h.logle
      _ = 512*t^53 := by unfold cost; ring
      _ ≤ t^63 := (power_margin h.big (by decide) (by decide)).le
      _ ≤ _ := h.scrap_le

end A002956.Shape
