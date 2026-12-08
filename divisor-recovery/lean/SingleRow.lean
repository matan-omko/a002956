import RowDiameter
import WeightHull
import TotientDictionary
import FiberMinimax

/-! # The minimax characterization by a single fiber -/
namespace Minimax.Hull
open Finset Arithmetic
noncomputable section

variable {Y : Type*} (obs : ℕ → Y) {m : ℕ} {P : Finset ℕ}
  {f : ℕ → ℝ} {v : Finset ℕ → ℝ}

def candidates (m : ℕ) (P : Finset ℕ) : Finset ℕ := by
  classical
  exact (box m P).divisors.filter (fun z => obs m = obs z)

theorem candidates_nonempty (hm : 0 < m) (hp : ∀ p ∈ P, Nat.Prime p) :
    (candidates obs m P).Nonempty := by
  classical
  exact ⟨m,mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨dvd_mul_right _ _,(box_pos hm hp).ne'⟩,rfl⟩⟩

/-- Half the largest loss from the peak among its candidate witnesses. -/
def rowRadius (f : ℕ → ℝ) (hm : 0 < m) (hp : ∀ p ∈ P, Nat.Prime p) : ℝ :=
  (candidates obs m P).sup' (candidates_nonempty obs hm hp) (fun z => f m - f z) / 2

private theorem radius_le (hm : 0 < m) (hp : ∀ p ∈ P, Nat.Prime p) (r : ℝ) :
    rowRadius obs f hm hp ≤ r ↔
    ∀ z ∈ (box m P).divisors, obs m = obs z → f m - f z ≤ 2*r := by
  classical
  rw [rowRadius,div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm r,Finset.sup'_le_iff]
  simp only [candidates,mem_filter,and_imp]

private theorem feasible (r : ℝ) :
    (∃ g : Y → ℝ, ∀ x : ℕ, 0 < x → |f x - g (obs x)| ≤ r) ↔
      ∀ x y : ℕ, 0 < x → 0 < y → obs x = obs y → |f x - f y| ≤ 2*r := by
  simpa only [Subtype.forall] using
    FiberMinimax.feasible_iff (fun x : {n : ℕ // 0 < n} => obs x.val) (fun x => f x.val) r
      |>.trans (by exact ⟨fun h x y hx hy => h ⟨x,hx⟩ ⟨y,hy⟩,
        fun h x y => h x.val y.val x.property y.property⟩)

theorem Profile.minimax_iff (h : Profile m P f v) (hm : 0 < m) (hl : SubLoss P v)
    (hc : Compatible obs) (r : ℝ) :
    (∃ g : Y → ℝ, ∀ x : ℕ, 0 < x → |f x - g (obs x)| ≤ r) ↔
      rowRadius obs f hm h.primes ≤ r := by
  rw [feasible,h.diameter_iff hm hl hc,radius_le]

/-- Sharpness of the peak formula for every gcd-compatible observation
is equivalent to subadditivity of the profile loss. -/
theorem Profile.minimax_all_iff (h : Profile m P f v) (hm : 0 < m) :
    (∀ obs : ℕ → Set ℕ, Compatible obs → ∀ r : ℝ,
       (∃ g : Set ℕ → ℝ, ∀ x : ℕ, 0 < x → |f x - g (obs x)| ≤ r) ↔
       rowRadius obs f hm h.primes ≤ r) ↔ SubLoss P v := by
  refine ⟨fun hu => (h.subLoss_iff hm).mpr ?_, fun hl obs hc => h.minimax_iff obs hm hl hc⟩
  intro O hc R hb
  have he := hu O hc (R/2)
  rw [feasible,radius_le,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  exact he.mpr hb

/-- Every dictionary row is a valid target, including from outside the family
that generated the observations. -/
theorem dictionary_minimax (D : Dictionary) (hm : 0 < m) (hc : Compatible obs) (r : ℝ) :
    (∃ g : Y → ℝ, ∀ x : ℕ, 0 < x → |D.w m x - g (obs x)| ≤ r) ↔
      rowRadius obs (D.w m) hm (P := m.primeFactors)
        (fun _ hp => Nat.prime_of_mem_primeFactors hp) ≤ r := by
  obtain ⟨v,hv,hl⟩ := dictionary_profile D hm
  exact hv.minimax_iff obs hm hl hc r

def readings (S : Set ℕ) (x : ℕ) (d : S) : ℝ := w d.val x

theorem readings_compatible (S : Set ℕ) : Compatible (readings S) := by
  refine (compatible_iff _).mpr ⟨tests marks S,fun x y hx hy => ?_⟩
  rw [← weight_encodes.same_iff S hx hy]
  exact ⟨fun e d hd => congrFun e ⟨d,hd⟩, fun h => funext fun d => h d.val d.property⟩

/-- Optimal recovery of a single Euler row with arbitrary (even infinite) readings. -/
theorem single_row_minimax (S : Set ℕ) (hm : 0 < m) (r : ℝ) :
    (∃ g : (S → ℝ) → ℝ, ∀ x : ℕ, 0 < x → |w m x - g (readings S x)| ≤ r) ↔
      rowRadius (readings S) (w m) hm (P := m.primeFactors)
        (fun _ hp => Nat.prime_of_mem_primeFactors hp) ≤ r :=
  dictionary_minimax _ dict hm (readings_compatible S) r

end
end Minimax.Hull
