import A002956.CoreSieve
import A002956.Dense

namespace A002956.Near
open Records LiftedParts Finset CoreTypes
noncomputable section

abbrev Scrap (n S : ℕ) :=
  {a : {v : Counts n // ∀ i, v i≤n} // (Sparse.support a.val).card≤S}

instance scrapFinite (n S : ℕ) : Finite (Scrap n S) := by
  let enc (a : Scrap n S) (i : Fin n) : Fin (n+1) :=
    ⟨a.val.val i,Nat.lt_succ_of_le (a.val.property i)⟩
  exact Finite.of_injective enc (fun a b h =>
    Subtype.ext (Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))))

theorem scrap_le {n : ℕ} (hn : 2≤n) (S : ℕ) : Nat.card (Scrap n S) ≤ n^(3*S) :=
  Sparse.bounded_count hn S _ (fun _ h => h)

variable {n S m d : ℕ} [NeZero n]

/-- An atom admitting a positive partition of mass at most the quotient,
with at most S distinct exceptional residue labels. -/
def Fits (S : ℕ) (a : Atom n) :=
  ∃ (g : n.divisors) (u : (ZMod n)ˣ) (v : Counts n) (s : ℕ),
    s≤n/g.val ∧ v≤(orient u a).val ∧ Positive (n/g.val) v s ∧
    (Sparse.support ((orient u a).val-v)).card ≤ S

theorem unfit_orient {a : Atom n} (h : ¬Fits S a) (v : (ZMod n)ˣ) :
    ¬Fits S (orient v a) := by
  rintro ⟨g,u,w,s,hw⟩
  rw [Dense.compose] at hw
  exact h ⟨g,u*v,w,s,hw⟩

theorem unfit_dense {a : Atom n} (h : ¬Fits S a) : S < (Sparse.support a.val).card := by
  by_contra! ht
  apply h
  let g : n.divisors := ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,NeZero.ne _⟩⟩
  refine ⟨g,1,0,0,Nat.zero_le _,fun _ => Nat.zero_le _,⟨?_,?_⟩,?_⟩
  · simp
  · simp [Packets.mass]
  · have hz : (orient 1 a).val - 0 = (orient 1 a).val := funext (fun i => Nat.sub_zero _)
    rw [hz,Dense.support_orient]; exact ht

def K (H : ℕ → ℕ) (g : ℕ) := 6*H g

abbrev FailCode (n S : ℕ) [NeZero n] (H : ℕ → ℕ) :=
  (ZMod n)ˣ × Scrap n S ×
    (Σ g : n.divisors, Σ s : Fin (n/g.val+1), ↥(loss n g.val (n/g.val) (H g.val) s.val))

def unpack {H : ℕ → ℕ} (r : FailCode n S H) : Counts n :=
  let vec := r.2.1.val.val+r.2.2.2.2.val
  fun i => vec (eunit r.1 i)

theorem encode_failure {a : Atom n} {H : ℕ → ℕ}
    (miss : ¬CoreFound (K H) a) (fit : Fits S a) :
    ∃ r : FailCode n S H, unpack r = a.val := by
  obtain ⟨g,u,v,s,hs,le,p,sm⟩ := fit
  let b := orient u a
  let w := b.val - v
  have bound (i : Fin n) : w i≤n :=
    (Nat.sub_le _ _).trans (atom_entry_le b.property i)
  let z : Scrap n S := ⟨⟨w,bound⟩,sm⟩
  have hc : ¬HasCore (full_div g) b (6*(H g.val:ℤ)) := by
    intro h
    apply miss
    refine ⟨g,u,?_⟩
    simpa [K,b] using h
  have hm := loss_mem (full_div g) (Nat.mul_div_cancel'
    (Nat.dvd_of_mem_divisors g.property)).symm le p hs hc
  refine ⟨(u,z,⟨g,⟨s,Nat.lt_succ_of_le hs⟩,v,hm⟩),?_⟩
  have recov : w+v=b.val := funext (fun i => Nat.sub_add_cancel (le i))
  funext i
  change (w+v) (eunit u i) = a.val i
  rw [recov]
  exact orient_pull _ _ _

def failCount (n S : ℕ) (H : ℕ → ℕ) : ℕ :=
  n.totient * (n^(3*S) * ∑ g ∈ n.divisors,
    ∑ s ∈ range (n/g+1), (loss n g (n/g) (H g) s).card)

theorem fail_le (hn : 2≤n) (S : ℕ) (H : ℕ → ℕ) :
    Nat.card (FailCode n S H) ≤ failCount n S H := by
  unfold FailCode failCount
  rw [Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card (α:=(ZMod n)ˣ),
    ZMod.card_units_eq_totient,Nat.card_sigma]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul (scrap_le hn _)
  rw [← sum_coe_sort n.divisors (fun g => ∑ s ∈ range (n/g+1), (loss n g (n/g) (H g) s).card)]
  apply sum_le_sum
  intro g _
  rw [Nat.card_sigma,sum_range]
  simp [Nat.card_eq_fintype_card]

abbrev Hard (n S m d q : ℕ) [NeZero n] :=
  {a : Atom n // 1<q ∧ S < (Sparse.support a.val).card ∧
    Fourier.outliers q m d a ≤ d*d*m*(2*d)+1 ∧ ¬Fits S a}

abbrev HardCode (n S m d : ℕ) [NeZero n] :=
  Σ g : n.divisors, Fin (n/g.val).totient × Hard n S m d (n/g.val)

def read (r : HardCode n S m d) : Atom n :=
  orient (fullLift r.1 r.2.1) r.2.2.val

theorem encode_hard (hn : 1<n) (hm : 0<m) (hd : n<2^d) {a : Atom n} (h : ¬Fits S a) :
    ∃ r : HardCode n S m d, read r=a := by
  obtain ⟨q,hq,qn,u,hu⟩ := Fourier.quotient_interval a hn hm hd
  let g : n.divisors := ⟨n/q,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd qn,by omega⟩⟩
  have eg : n/g.val=q := Nat.div_div_self qn (by omega)
  let i := (unitIndex g).symm (ZMod.unitsMap (full_div g) u⁻¹)
  let v := (fullLift g i)⁻¹
  have hv : ZMod.unitsMap (full_div g) v = ZMod.unitsMap (full_div g) u := by
    simp only [v,map_inv,fullLift_spec,i,Equiv.apply_symm_apply,inv_inv]
  have few := Dense.outliers_eq (full_div g) hv a m d
  rw [eg] at few
  have bad := unfit_orient h v
  refine ⟨⟨g,i,orient v a,by omega,unfit_dense bad,?_,bad⟩,orient_inv (fullLift g i) a⟩
  rw [eg]; exact few.trans_le hu

def hardCount (n S m d : ℕ) : ℕ :=
  if h : n=0 then 0 else
    letI : NeZero n := ⟨h⟩
    ∑ g ∈ n.divisors, (n/g).totient * Nat.card (Hard n S m d (n/g))

theorem hard_card (S m d : ℕ) :
    Nat.card (HardCode n S m d) = hardCount n S m d := by
  simp only [hardCount,dif_neg (NeZero.ne n)]
  rw [Nat.card_sigma]
  simp only [Nat.card_prod,Nat.card_eq_fintype_card (α:=Fin _),Fintype.card_fin]
  exact sum_coe_sort n.divisors (fun g => (n/g).totient * Nat.card (Hard n S m d (n/g)))

omit [NeZero n] in
theorem noCore_bound (hn : 1<n) (hm : 0<m) (hd : n<2^d) (S : ℕ) (H : ℕ → ℕ) :
    Majorant.noCore n (K H) ≤ hardCount n S m d + failCount n S H := by
  classical
  letI : NeZero n := ⟨by omega⟩
  let X := {a : Atom n // ¬CoreFound (K H) a}
  let Y := HardCode n S m d ⊕ FailCode n S H
  let decode : Y → Counts n := Sum.elim (fun r => (read r).val) unpack
  have rep (a : X) : ∃ r : Y, decode r=a.val.val := by
    by_cases h : Fits S a.val
    · obtain ⟨r,e⟩ := encode_failure a.property h
      exact ⟨.inr r,e⟩
    · obtain ⟨r,e⟩ := encode_hard hn hm hd h
      exact ⟨.inl r,congrArg Subtype.val e⟩
  choose enc he using rep
  have inj : Function.Injective enc := fun a b e =>
    Subtype.ext (Subtype.ext ((he a).symm.trans ((congrArg decode e).trans (he b))))
  simp only [Majorant.noCore,dif_neg (NeZero.ne n)]
  apply (Nat.card_le_card_of_injective enc inj).trans
  rw [Nat.card_sum,hard_card]
  exact Nat.add_le_add_left (fail_le hn S H) _

end
end A002956.Near
