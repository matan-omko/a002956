import WrappedBand
import A002956.PolarTransport
import A002956.ShapeNumerics

/-! # One-pass localization in the released geometry interface -/
namespace A002956.PopularPairs
open Finset Shape Descent CoreTypes Records
variable {α : Type*} [DecidableEq α] {h : ℕ} [NeZero h]
variable {Y : Finset α} {L k d : ℕ} {u : α → ℤ} {v : α → ZMod h}

omit [NeZero h] in
private theorem reflect_band {b : ℕ}
    (hb : StableBand (fun i => -u i) (fun i => -v i) Y L b k 1) :
    StableBand u v Y L b k 1 := by
  obtain ⟨K,C,X,a,z,m,kp,ki,mp,step,sub,size,xsub,loss,pts,wide,fill,lb,ub⟩ := hb
  refine ⟨K,C,X,-z,-a,m,kp,ki,mp,step,sub,size,xsub,loss,?_,by omega,?_,
    by simpa using ub,by simpa using lb⟩
  · intro i hi
    simpa using K.neg_mem (pts i hi)
  · intro x hx hx' r hr
    obtain ⟨T,hT,ne,sw,st⟩ := fill (-x) (by omega) (by omega) (-r) (K.neg_mem hr)
    exact ⟨T,hT,ne,by simpa using sw,by simpa using st⟩

/-- A dense set of distinct labels with bounded nonzero heights has a
stable band after a single pass. The only size dependence in the cost
is through the density parameter and a logarithm of the ambient volume. -/
theorem band (inj : Vertical.Distinct Y u v) (nz : ∀ i ∈ Y, u i ≠ 0)
    (hb : ∀ i ∈ Y, |u i| ≤ (L:ℤ)) (hs : 8 ≤ Y.card)
    (dense : 8*h*L < k*Y.card) (small : 2*h*L < 2^d)
    (room : 64*h*L*cost k d ≤ Y.card*Y.card) :
    StableBand u v Y L (cost k d) k 1 := by
  have large (A : Finset α) (ha : Y.card ≤ 2*A.card) :
      4 ≤ A.card ∧ 4*h*L < k*A.card ∧ 16*h*L*cost k d ≤ A.card*A.card := by
    refine ⟨by omega,?_,?_⟩
    · have hh := dense.trans_le (Nat.mul_le_mul_left _ ha)
      rw [show 8*h*L = 2*(4*h*L) by ring,mul_left_comm k] at hh
      omega
    · have hh := room.trans (Nat.mul_le_mul ha ha)
      rw [show 64*h*L*cost k d = 4*(16*h*L*cost k d) by ring,
        show 2*A.card*(2*A.card)=4*(A.card*A.card) by ring] at hh
      omega
  let A := Y.filter (fun i => 0 < u i)
  let B := Y.filter (fun i => ¬0 < u i)
  have sa : A ⊆ Y := filter_subset _ _
  have sb : B ⊆ Y := filter_subset _ _
  have split : Y.card ≤ A.card + B.card := by
    apply le_trans _ (card_union_le A B)
    apply card_le_card
    intro i hi
    by_cases e : 0 < u i
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,e⟩)
  by_cases ha : Y.card ≤ 2*A.card
  · obtain ⟨as,ad,ar⟩ := large A ha
    apply positive_band sa _ (fun i hi => (mem_filter.mp hi).2) hb as ad small ar
    intro i hi j hj he
    exact inj i (sa hi) j (sa hj) (Prod.mk.inj he).1 (Prod.mk.inj he).2
  · obtain ⟨bs,bd,br⟩ := large B (by omega)
    apply reflect_band
    apply positive_band sb _ _ (fun i hi => by simpa using hb i hi) bs bd small br
    · intro i hi j hj he
      exact inj i (sb hi) j (sb hj) (neg_injective (Prod.mk.inj he).1)
        (neg_injective (Prod.mk.inj he).2)
    · intro i hi
      have := nz i (sb hi)
      have := (mem_filter.mp hi).2
      omega

theorem cost_le (hk : 0 < k) (hd : 0 < d) : cost k d ≤ 85*k^2*d := by
  have a := Nat.le_mul_of_pos_right k hd
  have b := Nat.le_mul_of_pos_left (k*d) hk
  have c := Nat.le_mul_of_pos_right (k*k) hd
  have e := Nat.le_mul_of_pos_right k hk
  unfold cost copies spend
  ring_nf at a b c e ⊢
  omega

set_option maxHeartbeats 1000000 in
/-- Released geometric conclusion, with no repeated cylinder stages. -/
theorem wrapped_geometry {n t : ℕ} [NeZero n] (hn : Numerics n t) : Geometry n := by
  apply geometry_of_cylinders
  intro p hp hd issue Y _ large short _
  let L := rounds n*p/narrow n
  let k := 64*t^6
  have ht : 0<t := lt_of_lt_of_le (by decide) hn.big
  have np : 0<narrow n := lt_of_lt_of_le (Nat.pow_pos ht) hn.narrow_le
  have gn : 0<n/p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd) (by omega)
  letI : NeZero (n/p) := ⟨gn.ne'⟩
  have big := hn.scrap_le.trans_lt large
  have sp : n/p*L ≤ 2*t^69 := span hn (Nat.div_mul_cancel hd).symm (Nat.mul_div_le _ _)
  have rd : 0 < rounds n := by
    have h := rounds_ok n
    by_contra! hc
    rw [Nat.eq_zero_of_le_zero hc,pow_zero] at h
    have := NeZero.pos n
    omega
  have small : 2*(n/p)*L < 2^rounds n := by
    calc
      _ = 2*(n/p*L) := by ring
      _ ≤ 2*(2*t^69) := Nat.mul_le_mul_left _ sp
      _ = 4*t^69 := by ring
      _ < t^128 := power_margin hn.big (by decide) (by decide)
      _ ≤ n := hn.lower
      _ < _ := rounds_ok _
  have sz : 8 ≤ Y.card := by
    have e : 16*t^0 < t^63 := power_margin hn.big (by decide) (by decide)
    rw [pow_zero,mul_one] at e
    omega
  have dense : 8*(n/p)*L < k*Y.card := by
    calc
      _ = 8*(n/p*L) := by ring
      _ ≤ 8*(2*t^69) := Nat.mul_le_mul_left _ sp
      _ = 16*t^6*t^63 := by ring
      _ < 16*t^6*(2*Y.card) := Nat.mul_lt_mul_of_pos_left big (by positivity)
      _ ≤ _ := by unfold k; ring_nf; omega
  have cb : cost k (rounds n) ≤ t^20 := by
    calc
      _ ≤ 85*k^2*rounds n := cost_le (by unfold k;positivity) rd
      _ ≤ 85*k^2*t := Nat.mul_le_mul_left _ hn.logle
      _ = 348160*t^13 := by unfold k; ring
      _ ≤ _ := (power_margin hn.big (by decide) (by decide)).le
  have room : 64*(n/p)*L*cost k (rounds n) ≤ Y.card*Y.card := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
    calc
      _ = 256*(n/p*L)*cost k (rounds n) := by ring
      _ ≤ 256*(2*t^69)*t^20 := Nat.mul_le_mul (Nat.mul_le_mul_left _ sp) cb
      _ = 512*t^89 := by ring
      _ ≤ t^126 := (power_margin hn.big (by decide) (by decide)).le
      _ = t^63*t^63 := by ring
      _ ≤ (2*Y.card)*(2*Y.card) := Nat.mul_le_mul big.le big.le
      _ = _ := by ring
  have bd : ∀ i∈Y, |horiz p i| ≤ (L:ℤ) := fun i hi => horiz_bound np i (short i hi).2
  have nz : ∀ i∈Y, horiz p i ≠ 0 := fun i hi => horiz_ne (by omega) i (short i hi).1
  have sb := band (coord_distinct hd Y) nz bd sz dense small room
  obtain ⟨few,cl,exp,_,_⟩ := final_bounds hn hp hd issue
  have cm : cost k (rounds n) ≤ 8*(16*t^52) := by
    have h := Nat.pow_le_pow_right ht (show 20 ≤ 52 by decide)
    omega
  have cmL := Nat.mul_le_mul_right L cm
  exact transport hd ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 rd) cm).trans few)
    (cmL.trans_lt cl) ((Nat.mul_le_mul_right n cmL).trans exp) bd sb

end A002956.PopularPairs
