import GeometricWindow
import WideRegular

namespace A002956.GeometricSieve
open Finset Filter Real Elementary Descent Records LiftedParts Sieve Euler SieveRates
noncomputable section

variable {g q b k : ℕ} {ε δ : ℝ}

/-- Two scale parameters suffice. The cap k²g is the one already used by
the positive-core sieve. The longer interval [1,96k] controls collisions. -/
structure Room (g q b k : ℕ) : Prop where
  height : 2 ≤ k
  range : 12*(16*k) < q
  cap : 8*(k*k*g) < q
  neg : b ≤ k*k*g

theorem Room.product (h : Room g q b k) (hg : 0<g) :
    ∃ R : ℕ, 6*R < q ∧ 2*q ≤ (16*k)*g*R ∧ 4*R*(k*k*g) < 16*k*q := by
  let R := 2*q / (16*k*g) + 1
  have hk := h.height
  have hq := h.range
  have lo : 2*q < (16*k*g)*R := Nat.lt_mul_div_succ _ (by positivity)
  have hi : (16*k*g)*R ≤ 2*q + (16*k*g) := by
    rw [show R = _ + 1 from rfl, mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hk' : k*g ≤ k*k*g := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  have hcap := h.cap
  have hkg : 2 ≤ k*g := hk.trans (Nat.le_mul_of_pos_right _ hg)
  have hs : (16*k*g)*R ≤ 4*q := by
    have htop : 16*k*g ≤ 2*q := by rw [mul_assoc]; omega
    omega
  refine ⟨R,?_,lo.le,?_⟩
  · have hs' : 32*R ≤ 4*q :=
      (Nat.mul_le_mul_right _ (show 32 ≤ 16*k*g by rw [mul_assoc]; omega)).trans hs
    omega
  · have := Nat.mul_le_mul_left k hs
    have hp : 0<k*q := Nat.mul_pos (by omega) (by omega)
    nlinarith

def refused (n q b k g : ℕ) : Finset (Counts n) :=
  failures (@size n q) (q+b) 2 (16*k*g) (smallTypes n q (6*(16*k))) ∪
    (restricted (@size n q) (q+b) 0 ∅).filter
      (fun v => ∃ i ∈ longTypes n q (k*k*g), 0<v i)

theorem regular_of_pass (h : Room g q b k) (hg : 0<g) (a : Local (g*q) q b)
    (pass : positive q a.val.val ∉ refused (g*q) q b k g) :
    Wide.Regular g q (16*k) (k*k*g) a.val.val := by
  classical
  let v := positive q a.val.val
  have hq : 0<q := by have := h.range; omega
  have hw (i : Fin (g*q)) := (size_bounds hq i).1
  have hb := h.neg
  have hc := h.cap
  refine ⟨by have := h.height; omega,h.range,h.cap,?_,?_,?_,h.product hg⟩
  · intro i hi
    by_cases hp : 0<rep q i.val
    · rw [abs_of_pos hp,← pos_size i hp]
      by_contra! big
      have hh : k*k*g<size q i := by exact_mod_cast big
      have hm : v ∈ Sieve.restricted (size q) (q+b) 0 ∅ :=
        (Sieve.mem_restricted _ hw _ _ _ _).mpr ⟨positive_mass a,by simp⟩
      have lt : i∈longTypes (g*q) q (k*k*g) := mem_filter.mpr ⟨mem_univ _,hh⟩
      apply pass
      exact mem_union_right _ (mem_filter.mpr ⟨hm,i,lt,by simp [v,positive,hp,Nat.pos_of_ne_zero hi]⟩)
    · have hneg := neg_entry a i
      rw [max_eq_right (by omega : 0 ≤ -rep q i.val)] at hneg
      have hm : (1:ℤ) ≤ a.val.val i := by omega
      rw [abs_of_nonpos (le_of_not_gt hp)]
      have hc' : (b:ℤ)≤↑(k*k*g : ℕ) := by exact_mod_cast hb
      nlinarith [mul_le_mul_of_nonneg_left hm (show 0≤ -rep q i.val by omega)]
  · by_contra! many
    apply pass
    refine mem_union_left _ ((Sieve.mem_failures _ hw _ _ _ _ _).mpr
      ⟨positive_mass a,many.trans (card_le_card ?_)⟩)
    intro i hi
    obtain ⟨hl,hs⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hl,?_⟩
    unfold positive
    split <;> omega
  · rw [a.property.2]
    omega

def irregular (g q b k : ℕ) :=
  Nat.card {a : Local (g*q) q b // ¬ Wide.Regular g q (16*k) (k*k*g) a.val.val}

theorem inject (hg : 0<g) (h : Room g q b k) :
    irregular g q b k ≤ Nat.card (Profile g b) * (refused (g*q) q b k g).card := by
  classical
  have room : 2*b<q := by have := h.cap; have := h.neg; omega
  let X := {a : Local (g*q) q b // ¬Wide.Regular g q (16*k) (k*k*g) a.val.val}
  let encode (a : X) : Profile g b × ↥(refused (g*q) q b k g) :=
    ⟨profile hg room a.val,positive q a.val.val.val,
      by by_contra hp; exact a.property (regular_of_pass h hg a.val hp)⟩
  have inj : Function.Injective encode := by
    intro a c e
    have hr := profile_determines_rest hg room (a:=a.val) (c:=c.val) (congrArg Prod.fst e)
    have hp : positive q a.val.val.val = positive q c.val.val.val :=
      congrArg Subtype.val (congrArg Prod.snd e)
    exact Subtype.ext (Subtype.ext (Subtype.ext ((split q a.val.val.val).symm.trans
      ((congrArg₂ (· + ·) hr hp).trans (split q c.val.val.val)))))
  have hh := Nat.card_le_card_of_injective encode inj
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=↥(refused (g*q) q b k g)),Fintype.card_coe] at hh
  exact hh

theorem refused_bound {n : ℕ} (hq : 0<q) {x : ℝ} (hx : 0<x) (hx' : x<1) :
    ((refused n q b k g).card : ℝ) ≤
      ((Nat.choose (smallTypes n q (6*(16*k))).card (16*k*g):ℝ)*(1-x^(6*(16*k)*2))^(16*k*g) +
        ∑ i ∈ longTypes n q (k*k*g), x^size q i) * (∏ i : Fin n, (1-x^size q i)⁻¹) / x^(q+b) := by
  have hw (i : Fin n) := (size_bounds hq i).1
  unfold refused
  rw [le_div_iff₀ (by positivity)]
  have ha := many_missing (size q) hw (q+b) 2 (6*(16*k)) (16*k*g) (smallTypes n q (6*(16*k)))
    (fun _ hi => (mem_filter.mp hi).2) hx hx'
  have hb := large_parts (size q) hw (q+b) (longTypes n q (k*k*g)) hx hx'
  rw [add_mul]
  apply le_trans _ (add_le_add ha hb)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_union_le _ _) (by positivity)

theorem room_of_bounds (he : 0<ε) (he' : ε≤1/4) (hd : 2*δ ≤ ε)
    (hg : 0<g) (hq : 0<q) (hb : (g:ℝ)*(1+b) ≤ δ*√↑(g*q))
    (hw : 384*width ε (g*q) ≤ ↑(g*q)) : Room g q b (height ε (g*q) g) := by
  let k := height ε (g*q) g
  have np : 0<g*q := by positivity
  have hlo : 2*(1+b) ≤ k := by
    apply (Nat.le_div_iff_mul_le hg).mpr
    apply Nat.le_floor
    push_cast
    unfold width
    linarith [mul_le_mul_of_nonneg_right hd (sqrt_nonneg (↑(g*q):ℝ))]
  have hkg : (g:ℝ)*k ≤ width ε (g*q) := (height_range he hg _).1
  have range : 384*k ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hg
    have hh := (mul_le_mul_of_nonneg_left hkg (by norm_num : (0:ℝ)≤384)).trans hw
    rw [← mul_assoc,mul_comm (384:ℝ),mul_assoc] at hh
    exact_mod_cast hh
  have sq : 16*(k*k*g) ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hg
    have hl : (g:ℝ)*k ≤ 1/4 * √↑(g*q) :=
      hkg.trans (mul_le_mul_of_nonneg_right he' (sqrt_nonneg _))
    have hs := pow_le_pow_left₀ (by positivity) hl 2
    rw [mul_pow (1/4:ℝ),Real.sq_sqrt (by positivity)] at hs
    have hh : (g:ℝ)*(16*(k*k*(g:ℝ))) ≤ ↑(g*q) := by linarith
    exact_mod_cast hh
  have hr : b ≤ k*k*g :=
    (show b≤k by omega).trans ((Nat.le_mul_of_pos_right _ (show 0<k by omega)).trans
      (Nat.le_mul_of_pos_right _ hg))
  change Room g q b k
  exact ⟨by omega,by omega,by omega,hr⟩

end
end A002956.GeometricSieve
