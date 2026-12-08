import A002956.PolarCylinder

namespace A002956.Shape
open CoreTypes Records Finset
noncomputable section

variable {n p e : ℕ} [NeZero n] {Y : Finset (Fin n)}

/-- A strip in a subgroup of the lifted cylinder, before choosing the final
quotient and its orientation. The same exceptional labels may be used to
represent different points of the strip. -/
structure CylinderData (p e : ℕ) (Y : Finset (Fin n)) where
  Γ : AddSubgroup (ℤ × ZMod n)
  E : Finset (Fin n)
  sub : E ⊆ Y
  few : 2*E.card ≤ e
  d : ℕ
  pos : 0<d
  step : ∃ x : ZMod n, ((d:ℤ),x)∈Γ
  kernel : ∀ w : ℤ, (w,(0:ZMod n))∈Γ → (p:ℤ)∣w
  L : ℕ
  lift : ∀ i ∈ Y, i ∉ E → ∃ w : ℤ, (w,(i.val:ZMod n))∈Γ ∧ |w|≤L
  a : ℤ
  b : ℤ
  wide : a + L + d ≤ b
  K : ℕ
  low : -(K:ℤ) ≤ a
  high : b ≤ K
  short : K<p
  cost : K*n ≤ e^2*p
  full : ∀ w : ℤ, a≤w → w≤b → ∀ x : ZMod n, (w,x)∈Γ →
    ∃ T ⊆ E, T.Nonempty ∧ (∑ i∈T,(i.val:ZMod n))=x

def mirror (n : ℕ) : ℤ × ZMod n →+ ℤ × ZMod n where
  toFun z := (-z.1,z.2)
  map_zero' := by simp
  map_add' := by intros; simp [add_comm]

def reflect (s : CylinderData p e Y) : CylinderData p e Y where
  Γ := s.Γ.comap (mirror n)
  E := s.E
  sub := s.sub
  few := s.few
  d := s.d
  pos := s.pos
  step := by
    obtain ⟨x,hx⟩ := s.step
    exact ⟨-x,s.Γ.neg_mem hx⟩
  kernel := by
    intro w hw
    exact dvd_neg.mp (s.kernel (-w) hw)
  L := s.L
  lift := by
    intro i hi hn
    obtain ⟨w,hw,hh⟩ := s.lift i hi hn
    refine ⟨-w,?_,by simpa⟩
    change (- -w,(i.val:ZMod n))∈s.Γ
    simpa
  a := -s.b
  b := -s.a
  wide := by linarith [s.wide]
  K := s.K
  low := by linarith [s.high]
  high := by linarith [s.low]
  short := s.short
  cost := s.cost
  full := by
    intro w hw hl x hx
    exact s.full (-w) (by linarith) (by linarith) x hx

omit [NeZero n] in
theorem positive_strip (s : CylinderData p e Y) (free : Free Y) :
    ∃ t : CylinderData p e Y, 0<t.a := by
  by_cases ha : 0<s.a
  · exact ⟨s,ha⟩
  have hb : s.b<0 := by
    by_contra! h
    obtain ⟨T,ht,hn,hz⟩ := s.full 0 (by omega) h 0 s.Γ.zero_mem
    exact hn.ne_empty (free T (ht.trans s.sub) hz)
  exact ⟨reflect s,neg_pos.mpr hb⟩

theorem shrink_levels {v d L : ℕ} {a b : ℤ} (hv : 0<v) (hv' : v≤d)
    (ha : 0<a) (hw : a+L+d≤b) :
    ∃ lo hi : ℕ, 0<lo ∧ lo≤hi ∧ a≤(v:ℤ)*lo ∧ (v:ℤ)*hi≤b ∧
      (L:ℤ)≤v*((hi:ℤ)-lo+1) := by
  let V : ℤ := v
  let l := a/V + 1
  let u := b/V
  have hp : 0<V := by unfold V; exact_mod_cast hv
  have hl : 0<l := by unfold l; have := Int.ediv_nonneg ha.le hp.le; omega
  have hh : a≤V*l := by
    unfold l
    linarith [Int.ediv_add_emod a V,Int.emod_lt_of_pos a hp]
  have hu : V*u≤b := by simpa [mul_comm,u] using Int.ediv_mul_le b hp.ne'
  have hsize : (L:ℤ)≤V*(u-l+1) := by
    have hle : V≤(d:ℤ) := by unfold V; exact_mod_cast hv'
    unfold u l
    linarith [Int.ediv_add_emod b V,Int.emod_lt_of_pos b hp,
      Int.ediv_add_emod a V,Int.emod_nonneg a hp.ne']
  have hle : l≤u := by
    apply (Int.le_ediv_iff_mul_le hp).mpr
    have hd : V≤(d:ℤ) := by unfold V; exact_mod_cast hv'
    unfold l
    linarith [Int.ediv_mul_le a hp.ne',show (0:ℤ)≤L by positivity]
  refine ⟨l.toNat,u.toNat,by omega,by omega,?_⟩
  rw [Int.toNat_of_nonneg hl.le,Int.toNat_of_nonneg (hl.le.trans hle)]
  exact ⟨hh,hu,hsize⟩

end
end A002956.Shape
