import A002956.ShapeStageBounds

namespace A002956.Shape
open Descent
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100001

theorem power_margin {t : ℕ} (ht : 10000≤t) {k a b : ℕ}
    (hk : k≤10000^3) (he : 3+a<b) : k*t^a<t^b := by
  calc
    k*t^a ≤ t^3*t^a := Nat.mul_le_mul_right _ (hk.trans (Nat.pow_le_pow_left ht 3))
    _ = t^(3+a) := (pow_add _ _ _).symm
    _ < t^b := Nat.pow_lt_pow_right (by omega) he

theorem span {n t h q L : ℕ} (hn : Numerics n t) (ng : n=h*q)
    (len : narrow n*L ≤ rounds n*q) : h*L≤t^50006 := by
  have ht : 0<t := lt_of_lt_of_le (by decide) hn.big
  apply Nat.le_of_mul_le_mul_left _ (show 0<t^49996 by positivity)
  calc
    _ = h*(t^49996*L) := by ring
    _ ≤ h*(rounds n*q) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hn.narrow_le).trans len)
    _ = rounds n*n := by rw [ng]; ring
    _ ≤ t*t^100001 := Nat.mul_le_mul hn.logle hn.upper
    _ = _ := by ring

theorem stage_bounds {n t s h q L : ℕ} (hn : Numerics n t) (ng : n=h*q)
    (hp : 0<h) (hl : 0<L) (len : narrow n*L ≤ rounds n*q)
    (size : SieveRates.scrap n ≤ 4*s) :
    StageBounds s h L (rounds n) (t^10) (128*t^10) (t^180) (t^49920) := by
  have ht : 0<t := lt_of_lt_of_le (by decide) hn.big
  have sp := span hn ng len
  have sh := (Nat.le_mul_of_pos_right h hl).trans sp
  have sl := (Nat.le_mul_of_pos_left L hp).trans sp
  have low := hn.scrap_le.trans size
  have large : t^49920<2^rounds n :=
    lt_of_le_of_lt ((Nat.pow_le_pow_right ht (show 49920≤100000 by decide)).trans hn.lower) (rounds_ok _)
  have ind : (128*t^10)^3≤t^49920 := by
    calc
      _ = 2097152*t^30 := by ring
      _ ≤ _ := (power_margin hn.big (by decide) (by decide)).le
  refine ⟨by positivity, ?_, ?_, ?_, rfl, by positivity, ?_, ?_, ?_, ?_, ?_, ind, lt_of_le_of_lt ind large⟩
  · exact lt_of_le_of_lt (sh.trans ((Nat.pow_le_pow_right ht (by decide : 50006≤100000)).trans hn.lower)) (rounds_ok _)
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
    calc
      _ = 8*(h*L)+4*h := by ring
      _ ≤ 8*t^50006+4*t^50006 := Nat.add_le_add (Nat.mul_le_mul_left _ sp) (Nat.mul_le_mul_left _ sh)
      _ = 12*t^50006 := by ring
      _ ≤ t^50009 := by
        apply (Nat.mul_le_mul_right _ (show 12 ≤ t^3 from
          (show 12 ≤ 10000^3 by decide).trans (Nat.pow_le_pow_left hn.big 3))).trans_eq
        ring
      _ = t^10*t^49999 := by ring
      _ ≤ t^10*(4*s) := Nat.mul_le_mul_left _ low
      _ = _ := by ring
  · apply lt_of_mul_lt_mul_left _ (by decide : 0≤(4:ℕ))
    calc
      _ ≤ 4*(2*t^10*(4*(9*t^10*(2*t)))) := by gcongr; exact hn.logle
      _ = 576*t^21 := by ring
      _ < t^49999 := power_margin hn.big (by decide) (by decide)
      _ ≤ _ := low
  · calc
      _ = 209715200*t^210 := by ring
      _ ≤ _ := (power_margin hn.big (by decide) (by decide)).le
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
    calc
      _ = 10240*t^49930 := by ring
      _ ≤ t^49999 := (power_margin hn.big (by decide) (by decide)).le
      _ ≤ _ := low
  · calc
      _ ≤ 10*(128*t^10)^2*(2*t^50006) := Nat.mul_le_mul_left _ (by omega)
      _ = 327680*t^50026 := by ring
      _ < t^50100 := power_margin hn.big (by decide) (by decide)
      _ = _ := by ring
  · calc
      _ ≤ 2*(9*t^10*(2*t)) := by gcongr; exact hn.logle
      _ = 36*t^11 := by ring
      _ ≤ _ := (power_margin hn.big (by decide) (by decide)).le
  · exact (power_margin hn.big (by decide) (by decide)).le

theorem final_bounds {n t : ℕ} (h : Numerics n t) {p : ℕ} (hp : 1<p) (hd : p∣n)
    (_hn : narrow n ≤ rounds n*p) :
    let L:=rounds n*p/narrow n
    let cost:=8*t^49920
    2*rounds n*cost≤SieveRates.cutoff n ∧ cost*L<p ∧
    cost*L*n≤SieveRates.cutoff n^2*p ∧ 4*rounds n*cost≤SieveRates.scrap n ∧ 2*L<p := by
  intro L cost
  have ht : 0<t := lt_of_lt_of_le (by decide) h.big
  have hcost : 2≤cost := by
    have hc := Nat.pow_pos (n:=49920) ht
    unfold cost
    omega
  have sh : 2*rounds n*cost<t^49996 := by
    calc
      _ ≤ 2*t*cost := by gcongr; exact h.logle
      _ = 16*t^49921 := by unfold cost; ring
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
  refine ⟨sh.le.trans ((Nat.pow_le_pow_right ht (show 49996≤49997 by decide)).trans h.cutoff_le), cl, ?_, ?_,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hcost) cl⟩
  · have ng := (Nat.div_mul_cancel hd).symm
    have hs := span h ng len
    calc
      _ = cost*((n/p)*L)*p := by
        conv => lhs; rw [ng]
        ring
      _ ≤ cost*t^50006*p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = 8*t^99926*p := by unfold cost; ring
      _ ≤ t^99994*p := Nat.mul_le_mul_right _ (power_margin h.big (by decide) (by decide)).le
      _ = (t^49997)^2*p := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.cutoff_le 2)
  · calc
      _ ≤ 4*t*cost := by gcongr; exact h.logle
      _ = 32*t^49921 := by unfold cost; ring
      _ ≤ t^49999 := (power_margin h.big (by decide) (by decide)).le
      _ ≤ _ := h.scrap_le

end A002956.Shape
