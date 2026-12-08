import CapRoom
import A002956.Enumeration
import A002956.Leading

/-! # The zero-defect contribution of a single secondary saddle -/
namespace A002956.Correction
noncomputable section
open Finset PositiveStencil

def rows (m n : ℕ) := n.divisors.filter (fun g => g ≤ m)

def defects (m g : ℕ) :=
  (Icc 1 m).filter (fun b => g + 2*((g*(b-1)+1)/2+1) ≤ m)

/-- The lower argument is q + b - u - g/24. -/
def center (n g b u : ℕ) := ((n/g:ℕ):ℝ) + b - u - (g:ℝ)/24

def rowWeight (n g : ℕ) : ℝ :=
  ((n/g).totient:ℝ) / ((g:ℝ) * Leading.main n)

def zeroTerm (n g j : ℕ) : ℝ :=
  (Nat.card {v : Counts g // ZeroFree v} : ℝ) *
    bessel g j (partitions g j) (center n g 0 0)

theorem row_mem {m n g : ℕ} (hg : g ∈ rows m n) : 0 < g ∧ g ∣ n ∧ g ≤ m := by
  obtain ⟨hd,hl⟩ := mem_filter.mp hg
  exact ⟨Nat.pos_of_mem_divisors hd,(Nat.mem_divisors.mp hd).1,hl⟩

theorem defect_le {m g b : ℕ} (hb : b ∈ defects m g) : g*b ≤ m := by
  obtain ⟨hx,hy⟩ := mem_filter.mp hb
  have he := (mem_Icc.mp hx).1
  rw [show g*b = g*(b-1) + g by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel he]]
  omega

theorem rowWeight_pos {n g : ℕ} (hn : 0 < n) (hg : 0 < g) (hd : g ∣ n) :
    0 < rowWeight n g := by
  have hq : 0 < n/g := Nat.div_pos (Nat.le_of_dvd hn hd) hg
  have ht : 0 < (n/g).totient := Nat.totient_pos.mpr hq
  have hn' : 0 < n.totient := Nat.totient_pos.mpr hn
  unfold rowWeight Leading.main
  positivity

theorem zero_nonneg {m n g j : ℕ} (hn : 2*m^2 ≤ n) (hg : g ∈ rows m n)
    (hj : 24*j < g) : 0 ≤ zeroTerm n g j := by
  obtain ⟨hp,hd,hl⟩ := row_mem hg
  have hx : 0 ≤ center n g 0 0 :=
    le_trans (by positivity) (room hn hp hd hl (by simp : g*0 ≤ m) (by simp : 0 ≤ g*0^2))
  exact mul_nonneg (Nat.cast_nonneg _) (bessel_positive hj _ [] _ hx)

theorem first_partition (g : ℕ) (hg : 0 < g) : 0 < partitions g 1 := by
  let i : Fin 1 × Fin g := (0,⟨0,hg⟩)
  let p : Colored g 1 := Pi.single i 1
  have hp : partWeight p = 1 := by
    unfold partWeight
    rw [sum_eq_single i]
    · simp [p,i,partSize]
    · intro j _ hji
      simp [p,Pi.single_eq_of_ne hji]
    · simp
  haveI : Nonempty {v : Colored g 1 // partWeight v = 1} := ⟨⟨p,hp⟩⟩
  exact Nat.card_pos

end
end A002956.Correction
