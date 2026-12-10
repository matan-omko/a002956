import PointwiseTail

/-! # The uncorrected loss from a finite prefix and one period -/
namespace Joint

/-- When the decoder is zero the observations disappear. The periodic
part contributes one full cycle even if the prefix is empty. -/
theorem zero_list {c f : ℕ → ℝ} {p : ℕ} (hp : 0 < p) (hc : Function.Periodic c p)
    (N T : ℕ) :
    sSup {v | ∃ n, N ≤ n ∧ |cap f c T n| = v} =
      sSup ((fun i => |f i|) '' {n | N ≤ n ∧ n < T} ∪ (fun i => |c i|) '' Set.Iio p) := by
  apply congrArg sSup
  ext v
  constructor
  · rintro ⟨n,hn,rfl⟩
    by_cases ht : n < T
    · exact Or.inl ⟨n,⟨hn,ht⟩,by simp [cap, ht]⟩
    · have he := hc.nat_mul (n / p) (n % p)
      rw [Nat.cast_id, Nat.mod_add_div'] at he
      exact Or.inr ⟨n % p,Nat.mod_lt n hp,by simp only [cap, if_neg ht, he.symm]⟩
  · rintro (⟨n,⟨hn,ht⟩,rfl⟩ | ⟨n,_,rfl⟩)
    · exact ⟨n,hn,by simp [cap, ht]⟩
    · have h : max N T ≤ n + max N T * p :=
        (Nat.le_mul_of_pos_right _ hp).trans (Nat.le_add_left _ _)
      have ht := not_lt.mpr ((le_max_right N T).trans h)
      have he := hc.nat_mul (max N T) n
      rw [Nat.cast_id] at he
      exact ⟨_,(le_max_left N T).trans h,by simp only [cap, if_neg ht, he]⟩

end Joint

namespace A002956.Joint
noncomputable section
open Filter Real Minimax Minimax.A002956Result PolarEnvelope _root_.Joint

def profileModel (G : ℕ → ℝ) (s : ℕ) :=
  _root_.Joint.cap (residualOf G s) (coeff s) (finish s)

def modelRaw (G : ℕ → ℝ) (s N : ℕ) :=
  Tilt.tail (fun n => |profileModel G s n|) N

theorem raw_list (G : ℕ → ℝ) (s N : ℕ) {p : ℕ} (hp : 0 < p)
    (hc : Function.Periodic (coeff s) p) :
    modelRaw G s N = sSup ((fun i => |residualOf G s i|) '' {n | N ≤ n ∧ n < finish s}
      ∪ (fun i => |coeff s i|) '' Set.Iio p) :=
  zero_list hp hc N (finish s)

/-- Taking the uniform norm costs no extra error. -/
theorem raw_error_of {s N : ℕ} {ε : ℝ} {G : ℕ → ℝ}
    (h : ∀ n, N ≤ n → |Z s n - profileModel G s n| ≤ ε) :
    |raw s N - modelRaw G s N| ≤ ε := by
  have hb := bounded_of_close (fun n hn => Z_le_raw s (n:=n) hn) h
  have hm : modelRaw G s N ≤ ε + raw s N := by
    refine csSup_le ⟨_,N,le_rfl,rfl⟩ ?_
    rintro _ ⟨n,hn,rfl⟩
    exact hb n hn
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr ?_, sub_le_iff_le_add.mpr hm⟩
  refine csSup_le ⟨_,N,le_rfl,rfl⟩ ?_
  rintro _ ⟨n,hn,rfl⟩
  have hn' : |profileModel G s n| ≤ modelRaw G s N := by
    refine le_csSup ⟨ε + raw s N,?_⟩ ⟨n,hn,rfl⟩
    rintro _ ⟨j,hj,rfl⟩
    exact hb j hj
  have hh := abs_sub_le (Z s n) (profileModel G s n) 0
  rw [sub_zero, sub_zero] at hh
  exact hh.trans (add_le_add (h n hn) hn')

/-- Paper I, Corollary 6.4. The maximum in raw_list estimates the ordinary
tail error for every model satisfying the moment condition. -/
theorem finite_remainder {G : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (hg : ∀ s : ℕ, 0 < s → ∀ n : ℕ, 0 < n →
      X n ^ s * |Power.normalized n - G n| ≤ (C * √(s:ℝ))^s) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ s : ℕ in atTop, ∀ N : ℕ, 0 < N →
      |raw s N - modelRaw G s N| ≤ rate D s * raw s N := by
  obtain ⟨D,hD,h⟩ := pointwise_tail hc hg
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with s hs N hN
  exact raw_error_of (hs N hN)

end
end A002956.Joint
