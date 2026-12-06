import A002956.Majorant

namespace A002956.Sparse
open Records LiftedParts Finset Filter Asymptotics
noncomputable section

def support {n : ℕ} (v : Counts n) := univ.filter (fun i => v i ≠ 0)
def count (n S : ℕ) := Nat.card {a : Atom n // (support a.val).card≤S}

/-- Record every occupied residue once, with zero multiplicity as padding. -/
theorem bounded_count {n : ℕ} (hn : 2≤n) (S : ℕ)
    (P : Counts n → Prop) (entry : ∀ v, P v → ∀ i, v i≤n) :
    Nat.card {a : {v : Counts n // P v} // (support a.val).card≤S} ≤ n^(3*S) := by
  classical
  let X := {a : {v : Counts n // P v} // (support a.val).card≤S}
  let A (a : X) := support a.val.val
  let code (a : X) (t : Fin S) : Fin n × Fin (n+1) :=
    if h : t.val < Fintype.card (A a) then
      let i := ((Fintype.equivFin (A a)).symm ⟨t.val,h⟩).val
      (i,⟨a.val.val i,Nat.lt_succ_of_le (entry _ a.val.property i)⟩)
    else (⟨0,by omega⟩,0)
  have present (a : X) (i : Fin n) (hi : a.val.val i≠0) :
      ∃ t, (code a t).1=i ∧ (code a t).2.val=a.val.val i := by
    let z : ↥(A a) := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    let j := Fintype.equivFin (A a) z
    have hj := j.isLt
    have size : Fintype.card (A a) ≤ S := by rw [Fintype.card_coe]; exact a.property
    refine ⟨⟨j.val,hj.trans_le size⟩,?_⟩
    simp only [code,dif_pos hj]
    change ((Fintype.equivFin (A a)).symm j).val=i ∧
      a.val.val ((Fintype.equivFin (A a)).symm j).val=a.val.val i
    simp [j,z]
  have valid (a : X) (t : Fin S) (ht : (code a t).2.val ≠ 0) :
      a.val.val (code a t).1=(code a t).2.val := by
    unfold code at ht ⊢
    split
    · rfl
    · next h => rw [dif_neg h] at ht; exact False.elim (ht rfl)
  have le (a c : X) (e : code a=code c) (i : Fin n) : a.val.val i ≤ c.val.val i := by
    by_cases hi : a.val.val i=0
    · simp [hi]
    obtain ⟨t,ht,hm⟩ := present a i hi
    rw [e] at ht hm
    have hh := valid c t (hm.trans_ne hi)
    rw [ht,hm] at hh
    exact hh.ge
  have inj : Function.Injective code := by
    intro a c he
    exact Subtype.ext (Subtype.ext (funext fun i => le_antisymm (le a c he i) (le c a he.symm i)))
  have hh := Nat.card_le_card_of_injective code inj
  rw [Nat.card_fun,Nat.card_prod] at hh
  simp only [Nat.card_eq_fintype_card (α:=Fin _),Fintype.card_fin] at hh
  have h2 : n+1 ≤ n^2 := by nlinarith
  rw [pow_mul]
  exact hh.trans (Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul_left n h2]) S)

theorem count_le {n : ℕ} (hn : 2≤n) (S : ℕ) : count n S ≤ n^(3*S) :=
  bounded_count hn S IsAtom (fun _ hv => atom_entry_le hv)

/-- Every subset of sizes 2 through k+1, padded by ones, is a distinct
partition. This coarse estimate suffices for all sparse-support errors. -/
theorem many_parts {n k : ℕ} (hn : k+1<n) (hk : k*(k+1)≤n) :
    2^k ≤ partitions 1 n := by
  classical
  have hq : 0<n := by omega
  let one : Fin n := ⟨1,by omega⟩
  let ix (j : Fin k) : Fin n := ⟨j.val+2,by omega⟩
  have hi : Function.Injective ix := fun _ _ e => Fin.ext (Nat.add_right_cancel
    (congrArg Fin.val e))
  let init (T : Finset (Fin k)) : Counts n := fun i => if i∈T.image ix then 1 else 0
  have cost (T : Finset (Fin k)) : Packets.mass (size n) (init T) ≤ n := by
    have eq : Packets.mass (size n) (init T) = ∑ i∈T.image ix, size n i := by
      simp only [Packets.mass,init,mul_ite,mul_one,mul_zero,← Finset.sum_filter,filter_mem_eq_inter,univ_inter]
    rw [eq,sum_image hi.injOn]
    calc
      _ ≤ ∑ _j ∈ T, (k+1) := sum_le_sum fun j _ => by
        have hs : (ix j).val%n=j.val+2 := Nat.mod_eq_of_lt (ix j).isLt
        simp only [size,hs,if_neg (by omega : j.val+2≠0)]
        omega
      _ = T.card * (k+1) := by simp
      _ ≤ _ := (Nat.mul_le_mul_right _ (show T.card≤k by simpa using card_le_univ T)).trans hk
  let enc (T : Finset (Fin k)) : Packets.Level (@size n n) n := by
    let v := init T
    let pad := n-Packets.mass (size n) v
    refine ⟨v+Pi.single one pad,?_⟩
    have h1 : size n one=1 := by simp [size,one,Nat.mod_eq_of_lt (by omega : 1<n)]
    have add : Packets.mass (size n) (v+Pi.single one pad) =
        Packets.mass (size n) v + size n one * pad := by
      simp [Packets.mass,mul_add,sum_add_distrib,Pi.single_apply,mul_ite,sum_ite_eq']
    rw [add,h1,one_mul]
    exact Nat.add_sub_of_le (cost T)
  have read (T : Finset (Fin k)) (j : Fin k) : (enc T).val (ix j) = 1 ↔ j∈T := by
    have hne : ix j ≠ one := by simp [ix,one]
    simp [enc,init,Pi.single_eq_of_ne hne,mem_image_of_mem,hi.eq_iff]
  have inj : Function.Injective enc := by
    intro T U he
    ext j
    rw [← read,← read,he]
  letI := Packets.finite_level (fun i : Fin n => (size_bounds hq i).1) n
  have h := Nat.card_le_card_of_injective enc inj
  rw [Nat.card_eq_fintype_card (α:=Finset (Fin k)),Fintype.card_finset,Fintype.card_fin] at h
  exact h.trans (level_le_partitions hq (one_mul n).symm le_rfl)

def cutoff (β : ℝ) (n : ℕ) := ⌊(n:ℝ)^β⌋₊

theorem log_bound {β : ℝ} (hβ : 0≤β) (hlt : β<1/2) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, (3*(cutoff β n:ℝ)+d)*Real.log n ≤
      ((Nat.sqrt n - 1:ℕ):ℝ)*Real.log 2 := by
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  let ε := Real.log 2 / (2*(3+(d:ℝ)))
  have he : 0<ε := by unfold ε; positivity
  have small := (isLittleO_log_rpow_atTop (sub_pos.mpr hlt)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [small.bound he,eventually_ge_atTop (16:ℕ)] with n hl hn
  have n1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have np : (0:ℝ)<n := by linarith
  have fl : (cutoff β n:ℝ)≤(n:ℝ)^β := Nat.floor_le (by positivity)
  have f1 := Real.one_le_rpow n1 hβ
  have hcoeff : 3*(cutoff β n:ℝ)+d ≤ (3+(d:ℝ))*(n:ℝ)^β := by
    nlinarith [mul_le_mul_of_nonneg_left f1 (show 0≤(d:ℝ) by positivity)]
  have hlog := Real.log_nonneg n1
  change ‖Real.log n‖ ≤ ε * ‖(n:ℝ)^(1/2-β)‖ at hl
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hlog,abs_of_nonneg (by positivity)] at hl
  have hs : 4≤Nat.sqrt n := Nat.le_sqrt.mpr hn
  have hhigh : Real.sqrt n ≤ (Nat.sqrt n:ℝ)+1 := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast (Nat.lt_succ_sqrt' n).le⟩
  have hhalf : Real.sqrt n/2 ≤ ((Nat.sqrt n-1:ℕ):ℝ) := by
    have h4 : (4:ℝ)≤Nat.sqrt n := by exact_mod_cast hs
    rw [Nat.cast_sub (by omega : 1≤Nat.sqrt n),Nat.cast_one]
    linarith
  calc
    _ ≤ ((3+(d:ℝ))*(n:ℝ)^β)*(ε*(n:ℝ)^(1/2-β)) :=
      mul_le_mul hcoeff hl hlog (by positivity)
    _ = Real.sqrt n / 2 * Real.log 2 := by
      rw [show ((3+(d:ℝ))*(n:ℝ)^β)*(ε*(n:ℝ)^(1/2-β)) =
        ((3+(d:ℝ))*ε)*((n:ℝ)^β*(n:ℝ)^(1/2-β)) by ring,
        ← Real.rpow_add np,add_sub_cancel,← Real.sqrt_eq_rpow]
      unfold ε
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hhalf l2.le

/-- Unconditional power saving relative to ordinary partitions, for every
fixed support exponent below one half and every fixed polynomial degree. -/
theorem power_saving {β : ℝ} (hβ : 0≤β) (hlt : β<1/2) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, count n (cutoff β n) * n^d ≤ partitions 1 n := by
  filter_upwards [log_bound hβ hlt d,eventually_ge_atTop (16:ℕ)] with n h hn
  let k := Nat.sqrt n-1
  have hs : 4≤Nat.sqrt n := Nat.le_sqrt.mpr hn
  have kn : k+1<n := by
    dsimp [k]
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.sqrt_lt_self (by omega)
  have ks : k*(k+1)≤n := by
    dsimp [k]
    rw [Nat.sub_add_cancel (by omega)]
    exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.sqrt_le n)
  have np : 0<n := by omega
  have step : (n:ℝ)^(3*cutoff β n+d) ≤ (2:ℝ)^k := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    push_cast
    exact h
  calc
    _ ≤ n^(3*cutoff β n) * n^d := Nat.mul_le_mul_right _ (count_le (by omega) _)
    _ = n^(3*cutoff β n+d) := (pow_add _ _ _).symm
    _ ≤ 2^k := by exact_mod_cast step
    _ ≤ _ := many_parts kn ks

theorem sparse_rate {β : ℝ} (hβ : 0≤β) (hlt : β<1/2) :
    (fun n => (count n (cutoff β n):ℝ)) =O[atTop] remainderScale := by
  apply isBigO_iff.mpr
  refine ⟨1,?_⟩
  filter_upwards [power_saving hβ hlt 3,eventually_ge_atTop (1:ℕ)] with n h hn
  have h1 : (1:ℝ)≤n := by exact_mod_cast hn
  have h2 : (1:ℝ)≤n.totient := by exact_mod_cast (Nat.totient_pos.mpr hn)
  have h3 : (n:ℝ)^(9/4:ℝ) ≤ (n:ℝ)^3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hr : 0 ≤ remainderScale n := by unfold remainderScale scale rate; positivity
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr,one_mul,Nat.abs_cast]
  unfold remainderScale scale rate
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (count n (cutoff β n):ℝ)*(n:ℝ)^3 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ (partitions 1 n:ℝ) := by exact_mod_cast h
    _ ≤ _ := le_mul_of_one_le_left (by positivity) h2

def denseMiss (β : ℝ) (n : ℕ) (K : ℕ → ℕ) : ℕ :=
  if h : n=0 then 0 else
    letI : NeZero n := ⟨h⟩
    Nat.card {a : Atom n // cutoff β n < (support a.val).card ∧ ¬CoreFound K a}

theorem noCore_le (β : ℝ) (n : ℕ) (K : ℕ → ℕ) :
    Majorant.noCore n K ≤ count n (cutoff β n) + denseMiss β n K := by
  classical
  by_cases h : n=0
  · simp [h,Majorant.noCore,denseMiss]
  letI : NeZero n := ⟨h⟩
  let A := {a : Atom n // (support a.val).card ≤ cutoff β n}
  let B := {a : Atom n // cutoff β n < (support a.val).card ∧ ¬CoreFound K a}
  let enc (a : {a : Atom n // ¬CoreFound K a}) : A ⊕ B :=
    if h : (support a.val.val).card ≤ cutoff β n then .inl ⟨a.val,h⟩
    else .inr ⟨a.val,lt_of_not_ge h,a.property⟩
  let read : A ⊕ B → Atom n := Sum.elim Subtype.val Subtype.val
  have decode (a : {a : Atom n // ¬CoreFound K a}) : read (enc a)=a.val := by
    simp only [enc]; split <;> rfl
  have inj : Function.Injective enc := fun a b e =>
    Subtype.ext ((decode a).symm.trans ((congrArg read e).trans (decode b)))
  simp only [Majorant.noCore,denseMiss,dif_neg h,count]
  exact (Nat.card_le_card_of_injective enc inj).trans_eq Nat.card_sum

def residual (β : ℝ) (n k : ℕ) (K : ℕ → ℕ) (M : ℕ → ℕ → ℕ) (x : ℕ → ℝ) : ℝ :=
  (denseMiss β n K:ℝ) + Majorant.omittedBound n K M +
    duplicateBound n (4*k^2) (k^3) (k^2) x

theorem reduce {β : ℝ} (hβ : 0≤β) (hlt : β<1/2)
    {k : ℕ → ℕ} {K : ℕ → ℕ → ℕ} {x : ℕ → ℕ → ℝ} {M : ℕ → ℕ → ℕ → ℕ}
    (ok : ∀ᶠ n in atTop, Majorant.Admissible n (k n) (K n) (x n))
    (hb : (fun n => residual β n (k n) (K n) (M n) (x n)) =O[atTop] remainderScale) :
    (fun n => actual n-total localRow n) =O[atTop] remainderScale := by
  apply IsBigO.trans _ ((sparse_rate hβ hlt).add hb)
  apply isBigO_iff.mpr
  refine ⟨1,?_⟩
  filter_upwards [ok] with n hn
  rw [Real.norm_eq_abs,one_mul,Real.norm_eq_abs]
  apply (Majorant.discrepancy_bound hn (M n)).trans
  apply le_trans _ (le_abs_self _)
  have h : (Majorant.noCore n (K n):ℝ) ≤ (count n (cutoff β n):ℝ)+denseMiss β n (K n) :=
    by exact_mod_cast noCore_le β n (K n)
  simp only [residual,Majorant.bound,Nat.cast_add]
  linarith

end
end A002956.Sparse
