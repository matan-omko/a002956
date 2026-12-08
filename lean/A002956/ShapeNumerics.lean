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

private theorem scaled_margin {t : ℕ} (ht : 10000≤t) {k a b : ℕ}
    (he : a≤b) (hk : k<16*10000^(b-a)) : k*t^a<16*t^b := by
  have ht' : 0<t := by omega
  calc
    k*t^a < 16*t^(b-a)*t^a :=
      Nat.mul_lt_mul_of_pos_right (hk.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))) (by positivity)
    _ = 16*t^b := by rw [mul_assoc,← pow_add, Nat.sub_add_cancel he]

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

theorem stage_bounds {n t s h q L : ℕ} (hn : Numerics n t) (ng : n=h*q)
    (hp : 0<h) (hl : 0<L) (len : narrow n*L ≤ rounds n*q)
    (size : SieveRates.scrap n ≤ 4*s) :
    StageBounds s h L (rounds n) (24*t^6) (128*(24*t^6)) (t^31) (16*t^52) := by
  have ht : 0<t := lt_of_lt_of_le (by decide) hn.big
  have sp := span hn ng len
  have sh := (Nat.le_mul_of_pos_right h hl).trans sp
  have sl := (Nat.le_mul_of_pos_left L hp).trans sp
  have low := hn.scrap_le.trans size
  have large : 16*t^52<2^rounds n :=
    lt_of_le_of_lt ((power_margin hn.big (by decide : 52≤128) (by decide)).le.trans hn.lower) (rounds_ok _)
  have ind : (128*(24*t^6))^3≤16*t^52 := by
    calc
      _ = 3072^3*t^18 := by ring
      _ ≤ _ := (scaled_margin hn.big (by decide) (by decide)).le
  refine ⟨by positivity, ?_, ?_, ?_, rfl, by positivity, ?_, ?_, ?_, ?_, ?_, ind, lt_of_le_of_lt ind large⟩
  · exact lt_of_le_of_lt (sh.trans ((power_margin hn.big (by decide : 69≤128) (by decide)).le.trans hn.lower)) (rounds_ok _)
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
    calc
      _ = 8*(h*L)+4*h := by ring
      _ ≤ 8*(2*t^69)+4*(2*t^69) := Nat.add_le_add (Nat.mul_le_mul_left _ sp) (Nat.mul_le_mul_left _ sh)
      _ = 24*t^6*t^63 := by ring
      _ ≤ 24*t^6*(4*s) := Nat.mul_le_mul_left _ low
      _ = _ := by ring
  · apply lt_of_mul_lt_mul_left _ (by decide : 0≤(4:ℕ))
    calc
      _ ≤ 4*(2*(24*t^6)*(4*(9*(24*t^6)*(2*t)))) := by gcongr; exact hn.logle
      _ = (576*24^2)*t^13 := by ring
      _ < t^63 := power_margin hn.big (by decide) (by decide)
      _ ≤ _ := low
  · calc
      _ = (100*3072^3)*t^49 := by ring
      _ ≤ _ := (scaled_margin hn.big (by decide) (by decide)).le
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
    calc
      _ = (80*3072*16)*t^58 := by ring
      _ ≤ t^63 := (power_margin hn.big (by decide) (by decide)).le
      _ ≤ _ := low
  · calc
      _ ≤ 10*(128*(24*t^6))^2*(4*t^69) := Nat.mul_le_mul_left _ (by omega)
      _ = (40*3072^2)*t^81 := by ring
      _ < 16*t^83 := scaled_margin hn.big (by decide) (by decide)
      _ = _ := by ring
  · calc
      _ ≤ 2*(9*(24*t^6)*(2*t)) := by gcongr; exact hn.logle
      _ = 864*t^7 := by ring
      _ ≤ _ := (scaled_margin hn.big (by decide) (by decide)).le
  · calc
      _ = 3072*t^6 := by ring
      _ ≤ _ := (power_margin hn.big (by decide) (by decide)).le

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
