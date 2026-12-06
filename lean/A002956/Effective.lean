import A002956.Savings
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.ExponentialBounds

/-!
An effective lower estimate by screening a single uncolored partition.
No asymptotic input or bound on smaller group orders is needed.
-/

namespace A002956.Effective
open Finset Records LiftedParts Euler Descent Elementary Real
noncomputable section

variable {n J H C r : ℕ}

abbrev Part (n : ℕ) := {p : Colored 1 n // partWeight p = n}

/-- Take a unit image of an ordinary partition, with the part n read as zero. -/
def render [NeZero n] (z : (ZMod n)ˣ × Part n) : Atom n :=
  orient z.1 ⟨ordinaryCounts z.2.val,partition_atom (NeZero.pos n) z.2.val z.2.property⟩

/-- Count distinct images, forgetting both the partition and the orienting unit. -/
def indexOne (n : ℕ) [NeZero n] : ℕ := Nat.card (Set.range (render (n:=n)))

theorem indexOne_bounds (n : ℕ) [NeZero n] :
    indexOne n ≤ a n ∧ indexOne n ≤ n.totient * partitions 1 n := by
  refine ⟨Nat.card_le_card_of_injective (fun p : Set.range (render (n:=n)) => p.val)
    Subtype.val_injective,?_⟩
  have ht := Nat.card_le_card_of_surjective (Set.rangeFactorization (render (n:=n)))
    Set.surjective_onto_range
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=(ZMod n)ˣ),ZMod.card_units_eq_totient] at ht
  exact ht

private theorem ordinary_inj :
    Function.Injective (fun p : Part n => ordinaryCounts p.val) := by
  intro x y he
  apply Subtype.ext
  funext i
  obtain ⟨i,j⟩ := i
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  exact Fin.ext (congrFun he i)

private theorem good (hw : Window n 0 J H C r) (p : Part n)
    (hp : ordinaryCounts p.val ∉ rejected n n 0 J C r) :
    signedTotal n (ordinaryCounts p.val) = n ∧ RegularAt 1 n J H C (ordinaryCounts p.val) := by
  have hn : 0<n := by have := hw.range; omega
  let v := ordinaryCounts p.val
  have hm : mass v = n := (ordinary_mass p.val).trans p.property
  have hm' : Packets.mass (size n) v = n := by
    have eq : @size n n = partSize := funext fun i => by
      simp [size,partSize,Nat.mod_eq_of_lt i.isLt]
    rw [eq]; exact hm
  have hs (i : Fin n) (hi : v i ≠ 0) : 0<rep n i.val ∧ rep n i.val = partSize i := by
    have hc : size n i ≤ C := by
      by_contra! h
      apply hp
      apply mem_union_right
      exact mem_filter.mpr ⟨(Sieve.mem_restricted _ (fun j => (size_bounds hn j).1) _ _ _ _).mpr
        ⟨by simpa using hm',by simp⟩,i,mem_filter.mpr ⟨mem_univ _,h⟩,Nat.pos_of_ne_zero hi⟩
    have hh := hw.range
    rw [size,Nat.mod_eq_of_lt i.isLt] at hc
    rw [rep_eq_centered,Nat.mod_eq_of_lt i.isLt,partSize]
    split_ifs at * <;> omega
  have ht : signedTotal n v = n := by
    conv_rhs => rw [← hm]
    unfold signedTotal mass
    push_cast
    apply sum_congr rfl
    intro i _
    by_cases hi : v i = 0
    · simp [hi]
    rw [(hs i hi).2]
  have hb : negativeMass n v = 0 := by
    unfold negativeMass
    apply sum_eq_zero
    intro i _
    by_cases hi : v i = 0
    · simp [hi]
    rw [max_eq_left (neg_nonpos.mpr (hs i hi).1.le),zero_mul]
  have he : positive n v = v := by
    funext i
    by_cases hi : v i = 0
    · simp [positive,hi]
    exact if_pos (hs i hi).1
  let ha : Local n n 0 := ⟨⟨v,partition_atom hn p.val p.property⟩,ht,by simpa using hb⟩
  have reg := @regular_of_pass 1 n 0 J H C r (by decide) hw
  rw [one_mul] at reg
  exact ⟨ht,reg ha (by change positive n v ∉ _; rw [he]; exact hp)⟩

/-- Every allowed choice of window and sieve radius gives a lower certificate. -/
theorem screened [NeZero n] (hw : Window n 0 J H C r) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    (n.totient:ℝ) * ((partitions 1 n:ℝ) - sieveBound n n 0 J C r x) ≤ (indexOne n:ℝ) := by
  classical
  have hn : 0<n := by have := hw.range; omega
  let bad (p : Part n) := ordinaryCounts p.val ∈ rejected n n 0 J C r
  let G := {p : Part n // ¬bad p}
  have hb : Nat.card {p : Part n // bad p} ≤ (rejected n n 0 J C r).card := by
    let f (p : {p : Part n // bad p}) : ↥(rejected n n 0 J C r) :=
      ⟨ordinaryCounts p.val.val,p.property⟩
    rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective f (fun _ _ h =>
      Subtype.ext (ordinary_inj (congrArg Subtype.val h)))
  have hs : partitions 1 n = Nat.card {p : Part n // bad p} + Nat.card G := by
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl bad)).symm
  let atom (p : G) : Atom n :=
    ⟨ordinaryCounts p.val.val,partition_atom hn p.val.val p.val.property⟩
  let f (z : (ZMod n)ˣ × G) := orient z.1 (atom z.2)
  have hi : Function.Injective f := by
    rintro ⟨u,p⟩ ⟨v,q⟩ h
    obtain ⟨mp,rp⟩ := good hw p.val p.property
    obtain ⟨mq,rq⟩ := good hw q.val q.property
    have eq := same_unit (dvd_refl n) (u:=u) (v:=v) (a:=atom p) (b:=atom q) rp rq mp mq h
    rw [ZMod.unitsMap_self] at eq
    change u = v at eq
    subst v
    exact Prod.ext rfl (Subtype.ext (ordinary_inj (congrArg Subtype.val
      (orient_injective u (show orient u (atom p) = orient u (atom q) from h)))))
  let lift (z : (ZMod n)ˣ × G) : Set.range (render (n:=n)) :=
    ⟨f z,⟨(z.1,z.2.val),rfl⟩⟩
  have ht := Nat.card_le_card_of_injective lift
    (fun _ _ h => hi (congrArg Subtype.val h))
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=(ZMod n)ˣ),ZMod.card_units_eq_totient] at ht
  have he : (Nat.card {p : Part n // bad p}:ℝ) ≤ sieveBound n n 0 J C r x :=
    (Nat.cast_le.mpr hb).trans (rejection_bound hn hx hx')
  rw [hs,Nat.cast_add]
  apply le_trans _ (Nat.cast_le (α:=ℝ) |>.mpr ht)
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem product (hn : 0 < n) :
    (∏ i : Fin n, (1-radius n 1 ^ size n i)⁻¹) / radius n 1 ^ n ≤ Z n := by
  have hp := product_bound (g:=1) (by decide) hn n
  simp only [one_mul,Nat.cast_one,sub_self,zero_mul,zero_sub] at hp
  have hu := t_pos hn (show 0<1 by decide)
  have hl : 0 ≤ log (1+2/t n 1) := log_nonneg (le_add_of_nonneg_right (by positivity))
  have h := hp.trans (mul_le_of_le_one_right (zpos _).le
    (exp_le_one_iff.mpr (by linarith)))
  unfold productAt at h
  rw [one_mul] at h
  exact h

/-- The two failure modes lead to separate elementary exponentials. -/
theorem two_tails [NeZero n] (hw : Window n 0 (3*r) H C r)
    (hsmall : (2:ℝ)^3*(t n 1*↑(3*r:ℕ)) ≤ exp (-1)) :
    (n.totient:ℝ) * ((partitions 1 n:ℝ) -
      (exp (-(r:ℝ)) + n*exp (-(t n 1*C))) * Z n) ≤ (indexOne n:ℝ) := by
  have hn : 0<n := by have := hw.range; omega
  have ht := t_pos hn (show 0<1 by decide)
  have hx := radius_mem hn (show 0<1 by decide)
  apply le_trans _ (screened hw hx.1 hx.2)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub_left
  have hm : (smallTypes n n (3*r)).card ≤ 3*r := by
    have H := SieveRates.small_card (g:=1) hn (3*r)
    rw [one_mul,one_mul] at H
    exact H
  have hb := SieveRates.missing ht hm hsmall
  have hl := SieveRates.long (n:=n) (q:=n) (C:=C) ht
  have hp : 0 ≤ (∏ i : Fin n, (1-radius n 1 ^ size n i)⁻¹) / radius n 1 ^ n := by
    apply div_nonneg _ (pow_nonneg hx.1.le _)
    exact prod_nonneg (fun _ _ => inv_nonneg.mpr
      (sub_nonneg.mpr (pow_le_one₀ hx.1.le hx.2.le)))
  rw [sieveBound,Nat.add_zero,mul_div_assoc]
  exact mul_le_mul (add_le_add hb hl) (product hn) hp (by positivity)

private theorem c_bounds : 5/4 ≤ c/2 ∧ c/2 ≤ 13/10 := by
  have a : (4.8:ℝ) ≤ √24 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have b : √24 ≤ (4.9:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  unfold c
  constructor
  · linarith [mul_le_mul pi_gt_d2.le a (by norm_num) Real.pi_pos.le]
  · linarith [mul_le_mul pi_lt_d2.le b (by positivity) (by norm_num)]

private theorem window {k : ℕ} (hk : 1≤k) (hn : (16*k)^4 ≤ n) :
    let C := ⌊5/6*(k:ℝ)*√n⌋₊
    Window n 0 (3*(3*k^2)) (3*k^2) C (3*k^2) ∧
    (2:ℝ)^3*(t n 1*↑(3*(3*k^2):ℕ)) ≤ exp (-1) ∧ (k:ℝ) ≤ t n 1 * C := by
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : 0<n := lt_of_lt_of_le (by positivity) hn
  have hy : (0:ℝ) < √n := by positivity
  have ha : 256 * (k:ℝ)^2 ≤ √n := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    convert (Nat.cast_le (α:=ℝ)).mpr hn using 1
    push_cast
    ring
  have hk2 : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith
  have h2 : 256 * (k:ℝ) ≤ √n := by linarith
  have h3 : 256 ≤ (k:ℝ)*√n := by nlinarith [mul_le_mul_of_nonneg_right h1 hy.le]
  have hs := Real.sq_sqrt (show (0:ℝ)≤n by positivity)
  let C := ⌊5/6*(k:ℝ)*√n⌋₊
  have hC : (C:ℝ) ≤ 5/6*(k:ℝ)*√n := Nat.floor_le (by positivity)
  have hC' : 4/5*(k:ℝ)*√n ≤ C := by
    have h : 5/6*(k:ℝ)*√n < (C:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  refine ⟨⟨by nlinarith,?_,?_,?_,by omega,by omega⟩,?_,?_⟩
  · have h : (18:ℝ)*C<n := by
      nlinarith [mul_le_mul_of_nonneg_right h2 hy.le]
    exact_mod_cast h
  · have h : (4:ℝ)*C*C<3*(k:ℝ)^2*n := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg C) hC 2
      rw [mul_pow,hs] at hsq
      nlinarith [show 0 < (k:ℝ)^2*n by positivity]
    exact_mod_cast h
  · have h : (2:ℝ)*(3*(3*(k:ℝ)^2))≤n := by
      nlinarith [show (1:ℝ)≤√n by linarith]
    exact_mod_cast h
  · have he : (1:ℝ)/2.72 ≤ exp (-1) := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (exp_pos _) (by linarith [exp_one_lt_d9])
    apply le_trans _ he
    rw [t,Nat.cast_one,mul_one,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ hy]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right c_bounds.2 (sq_nonneg (k:ℝ))]
  · rw [t,Nat.cast_one,mul_one,div_mul_eq_mul_div,le_div_iff₀ hy]
    linarith [mul_le_mul_of_nonneg_right c_bounds.1 (Nat.cast_nonneg C)]

/-- A finite lower bound for the number of distinct unit images. -/
theorem lower_index [NeZero n] {k : ℕ} (hk : 1≤k) (hn : (16*k)^4 ≤ n) :
    (n.totient:ℝ)*((partitions 1 n:ℝ) -
      ((n:ℝ)+1)*exp (c*√n-k)) ≤ (indexOne n:ℝ) := by
  obtain ⟨hw,hs,hl⟩ := window hk hn
  apply le_trans _ (two_tails hw hs)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub_left
  have ha : (k:ℝ) ≤ ↑(3*k^2:ℕ) := by exact_mod_cast (show k ≤ 3*k^2 by nlinarith)
  rw [sub_eq_add_neg,add_comm (c*√n),exp_add,← mul_assoc,add_mul (n:ℝ) 1,one_mul,add_comm ((n:ℝ)*exp (-(k:ℝ)))]
  exact mul_le_mul_of_nonneg_right (add_le_add (exp_le_exp.mpr (neg_le_neg ha))
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hl)) (by positivity))) (zpos n).le

/-- A one-sided effective estimate for the full sequence. -/
theorem lower {k : ℕ} (hk : 1≤k) (hn : (16*k)^4 ≤ n) :
    (n.totient:ℝ)*((partitions 1 n:ℝ) -
      ((n:ℝ)+1)*exp (c*√n-k)) ≤ (a n:ℝ) := by
  letI : NeZero n := ⟨(lt_of_lt_of_le (by positivity) hn).ne'⟩
  exact (lower_index hk hn).trans (Nat.cast_le.mpr (indexOne_bounds n).1)

end
end A002956.Effective
