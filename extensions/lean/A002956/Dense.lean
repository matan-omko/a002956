import A002956.Sparse
import A002956.Growth
import A002956.Quotient

namespace A002956.Dense
open Records Fourier Finset Filter Asymptotics
noncomputable section
variable {n : ℕ} [NeZero n]

theorem support_orient (a : Atom n) (v : (ZMod n)ˣ) :
    (Sparse.support (orient v a).val).card = (Sparse.support a.val).card := by
  have eq : Sparse.support (orient v a).val = (Sparse.support a.val).image (eunit v) := by
    ext i
    obtain ⟨j,rfl⟩ := (eunit v).surjective i
    simp [Sparse.support,orient_pull,(eunit v).injective.eq_iff]
  rw [eq,card_image_of_injective _ (eunit v).injective]

theorem compose (a : Atom n) (u v : (ZMod n)ˣ) :
    orient u (orient v a) = orient (u*v) a := by
  apply Subtype.ext
  funext i
  obtain ⟨j,rfl⟩ := (eunit (u*v)).surjective i
  rw [orient_pull,← emul,orient_pull,orient_pull]

theorem outliers_eq {q : ℕ} (hq : q∣n) {u v : (ZMod n)ˣ}
    (h : ZMod.unitsMap hq u = ZMod.unitsMap hq v) (a : Atom n) (m d : ℕ) :
    outliers q m d (orient u a) = outliers q m d (orient v a) := by
  have hh := reorient hq h a (fun z => if (d:ℤ)*q < (m:ℤ)*|z| then 1 else 0)
  apply Int.ofNat_inj.mp
  simpa only [outliers,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,ite_mul,one_mul,zero_mul] using hh

/-- In this family the coordinates are already normalized. Absence of a core
is tested in every quotient, since a different quotient can fill the layers. -/
abbrev Family (β : ℝ) (K : ℕ → ℕ) (m d : ℕ) (q : ℕ) (n : ℕ) [NeZero n] :=
  {b : Atom n // 1<q ∧ Sparse.cutoff β n < (Sparse.support b.val).card ∧
    outliers q m d b ≤ d*d*m*(2*d)+1 ∧ ¬CoreFound K b}

abbrev Code (β : ℝ) (K : ℕ → ℕ) (m d : ℕ) (n : ℕ) [NeZero n] :=
  Σ g : n.divisors, Fin (n/g.val).totient × Family β K m d (n/g.val) n

def read {β : ℝ} {K : ℕ → ℕ} {m d : ℕ} (r : Code β K m d n) : Atom n :=
  orient (fullLift r.1 r.2.1) r.2.2.val

def narrowCount (β : ℝ) (K : ℕ → ℕ) (m d n : ℕ) : ℕ :=
  if h : n=0 then 0 else
    letI : NeZero n := ⟨h⟩
    ∑ g ∈ n.divisors, (n/g).totient * Nat.card (Family β K m d (n/g) n)

omit [NeZero n] in
theorem dense_le {n m d : ℕ} (β : ℝ) (K : ℕ → ℕ) (hn : 1<n) (hm : 0<m) (hd : n<2^d) :
    Sparse.denseMiss β n K ≤ narrowCount β K m d n := by
  classical
  letI : NeZero n := ⟨by omega⟩
  let X := {a : Atom n // Sparse.cutoff β n < (Sparse.support a.val).card ∧ ¬CoreFound K a}
  have has (a : X) : ∃ r : Code β K m d n, read r = a.val := by
    obtain ⟨q,hq,qn,u,hu⟩ := quotient_interval a.val hn hm hd
    let g : n.divisors := ⟨n/q,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd qn,by omega⟩⟩
    have eg : n/g.val=q := Nat.div_div_self qn (by omega)
    let i := (unitIndex g).symm (ZMod.unitsMap (full_div g) u⁻¹)
    let v := (fullLift g i)⁻¹
    have hv : ZMod.unitsMap (full_div g) v = ZMod.unitsMap (full_div g) u := by
      simp only [v,map_inv,fullLift_spec,i,Equiv.apply_symm_apply,inv_inv]
    have few := outliers_eq (full_div g) hv a.val m d
    rw [eg] at few
    refine ⟨⟨g,i,orient v a.val,by omega,?_,?_,?_⟩,orient_inv (fullLift g i) a.val⟩
    · rw [support_orient]; exact a.property.1
    · rw [eg]; exact few.trans_le hu
    · rintro ⟨k,w,hc⟩
      rw [compose] at hc
      exact a.property.2 ⟨k,w*v,hc⟩
  choose encode he using has
  have inj : Function.Injective encode := fun a b e =>
    Subtype.ext ((he a).symm.trans ((congrArg read e).trans (he b)))
  have hh := Nat.card_le_card_of_injective encode inj
  simp only [Sparse.denseMiss,narrowCount,dif_neg (NeZero.ne n)]
  apply hh.trans_eq
  rw [Nat.card_sigma]
  simp only [Nat.card_prod,Nat.card_eq_fintype_card (α:=Fin _),Fintype.card_fin]
  exact sum_coe_sort n.divisors (fun g => (n/g).totient * Nat.card (Family β K m d (n/g) n))

def bound (β : ℝ) (n k m d : ℕ) (K : ℕ → ℕ) (M : ℕ → ℕ → ℕ) (x : ℕ → ℝ) : ℝ :=
  (narrowCount β K m d n:ℝ) + Majorant.omittedBound n K M +
    LiftedParts.duplicateBound n (4*k^2) (k^3) (k^2) x

theorem reduce {β : ℝ} (hβ : 0≤β) (hlt : β<1/2)
    {k m d : ℕ → ℕ} {K : ℕ → ℕ → ℕ} {x : ℕ → ℕ → ℝ} {M : ℕ → ℕ → ℕ → ℕ}
    (ok : ∀ᶠ n in atTop, Majorant.Admissible n (k n) (K n) (x n) ∧ 0<m n ∧ n<2^(d n))
    (hb : (fun n => bound β n (k n) (m n) (d n) (K n) (M n) (x n)) =O[atTop] remainderScale) :
    (fun n => actual n-total localRow n) =O[atTop] remainderScale := by
  apply Sparse.reduce hβ hlt (M:=M) (ok.mono fun _ h => h.1)
  apply IsBigO.trans _ hb
  apply isBigO_iff.mpr
  refine ⟨1,?_⟩
  filter_upwards [ok,eventually_ge_atTop (2:ℕ)] with n h hn
  have le := dense_le β (K n) hn h.2.1 h.2.2
  have hp : 0≤Sparse.residual β n (k n) (K n) (M n) (x n) := by
    have hi := h.1
    haveI : NeZero n := ⟨by omega⟩
    have hx := LiftedParts.duplicate_bound_all hi.kmin hi.size (x n) hi.radius
    unfold Sparse.residual
    have hx' := (Nat.cast_nonneg (α:=ℝ) _).trans hx
    positivity
  rw [Real.norm_eq_abs,abs_of_nonneg hp,one_mul,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  unfold Sparse.residual bound
  gcongr

/-- Conditional reduction separating the finite counts, the raw rows and
the analytic estimates. Deep.expansion closes the general case. -/
theorem targets {β c : ℝ} (hβ : 0≤β) (hlt : β<1/2)
    {k m d : ℕ → ℕ} {K : ℕ → ℕ → ℕ} {x : ℕ → ℕ → ℝ} {M : ℕ → ℕ → ℕ → ℕ}
    (ok : ∀ᶠ n in atTop, Majorant.Admissible n (k n) (K n) (x n) ∧ 0<m n ∧ n<2^(d n))
    (hb : (fun n => bound β n (k n) (m n) (d n) (K n) (M n) (x n)) =O[atTop] remainderScale)
    (raw : ∀ g ∈ rows, (fun n => localRow g n - rawRow g n) =O[atTop] remainderScale)
    (tails : ∀ g ∈ rows, tailRow g =O[atTop] remainderScale)
    (growth : LiftedParts.Growth c)
    (trunc : ∀ g ∈ rows, ∃ C : ℝ, 0≤C ∧ ∀ᶠ t : ℕ in atTop,
      |partitionPart g t - elementaryPart g t| ≤
        C * partitionPart g t / (t:ℝ)^(omittedOrder g)) : Target E ∧ Target F :=
  targets_of_estimates ⟨reduce hβ hlt ok hb,
    fun g hg => row_bound_of_numerator g hg (raw g hg) (tails g hg),
    weighted_replacement (LiftedParts.colored_of_growth growth trunc)⟩

end
end A002956.Dense
