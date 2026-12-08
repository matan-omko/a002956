import SignedWatson
import SignedReplace

/-! The same shifted partition fit controls both the exact Bessel model
and its elementary truncation by a uniform Cauchy estimate. -/
namespace A002956.Power.Gevrey
open Elementary Real Finset Filter Asymptotics
noncomputable section

theorem signed_principal {g d L : ℕ} {s : ℤ} (hg : 0 < g) (hd : g+2*d ≤ L)
    (hs : |(s:ℝ)| ≤ window g L) :
    ∃ a : ℕ → ℝ, (∀ i, |a i| ≤ |lead g| * 18^L * (radius g L)⁻¹^i) ∧
      Fit (fun q : ℕ => prefactor g q * partitionPart g ((q:ℤ)+s).toNat) a d ∧
      ∀ q t : ℕ, 0 < q → g ≤ t → (t:ℝ) = q+(s:ℝ) → 2*(1/√(q:ℝ)) ≤ radius g L →
        (|prefactor g q * Deep.basis g d t - ∑ i ∈ range (d+1), a i * (1/√(q:ℝ))^i| ≤
          2*(|lead g| * 18^L)*((1/√(q:ℝ))/radius g L)^(d+1)) ∧
        (|prefactor g q * PositiveStencil.bessel g 0 1 ((t:ℝ)-g/24) -
            ∑ i ∈ range (d+1), a i * (1/√(q:ℝ))^i| ≤
          |lead g| *972^L*((1/√(q:ℝ))/radius g L)^(d+1)) := by
  obtain ⟨a,ha,ht⟩ := signed_taylor hg hd hs
  refine ⟨a,ha,?_,fun q t hq hgt he hx => ?_⟩
  · apply (signed_fit_basis hg hd ht).transfer
    exact (replace_signed hg d s).neg_left.congr (fun q => by ring) (fun _ => rfl)
  · have h := ht q t hq hgt he hx
    exact ⟨h,signed_error hg hd hs hq hgt he hx h⟩

end
end A002956.Power.Gevrey
