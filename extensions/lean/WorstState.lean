import StateInterval
import Mathlib.Data.Set.Finite.Lemmas

/-! # Attainment of the minimax radius on a finite set of observations -/
namespace Joint

variable {α : Type*} {W : ℕ → α} {z : ℕ → ℝ} {p N : ℕ} {B : ℝ}

/-- A maximizing state exists even if its endpoints are not attained. -/
theorem exists_worst_state_of_finite (h : {y | Realized W N y}.Finite)
    (hz : ∀ n, N ≤ n → |z n| ≤ B) :
    ∃ y, Realized W N y ∧ stateRad W z N y = radius W z N := by
  obtain ⟨y,hy,hmax⟩ := Set.exists_max_image {y | Realized W N y} (stateRad W z N)
    h ⟨W N,N,le_rfl,rfl⟩
  have hm := minimax (W := W) hz
  exact ⟨y,hy,le_antisymm ((fits_states_iff W hz _).mp hm.1 y hy)
    (hm.2 ((fits_states_iff W hz _).mpr hmax))⟩

theorem exists_worst_state (hp : 0 < p) (hw : Function.Periodic W p)
    (hz : ∀ n, N ≤ n → |z n| ≤ B) :
    ∃ y, Realized W N y ∧ stateRad W z N y = radius W z N := by
  refine exists_worst_state_of_finite (((Set.finite_Iio p).image W).subset ?_) hz
  rintro y ⟨n,_,hn⟩
  have he := hw.nat_mul (n / p) (n % p)
  rw [Nat.cast_id,Nat.mod_add_div'] at he
  exact ⟨n % p,Nat.mod_lt n hp,he.symm.trans hn⟩

end Joint
