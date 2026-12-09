import Window

namespace Tilt
noncomputable section
open Real Filter
open scoped Topology

variable {x S : ℕ → ℝ} {m j : ℕ} {u v a b L : ℝ}

theorem Law.beat (h : Law x S L) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (hg : profile L b * u ^ (a-b) < profile L a) :
    ∀ᶠ m in atTop, peak x S m (k b m) * u ^ ((k a m:ℝ)/m - (k b m:ℝ)/m) <
      peak x S m (k a m) :=
  ((h.peaks hb).mul (tendsto_const_nhds.rpow ((k_ratio ha).sub (k_ratio hb))
    (Or.inl hu.ne'))).eventually_lt (h.peaks ha) hg

def Inside (x : ℕ → ℝ) (m : ℕ) (u v : ℝ) (n : ℕ) :=
  u < scale m * x n ∧ scale m * x n < v

/-- Any upper bound on a narrow band already bounds the unrestricted supremum. -/
theorem Law.focus (h : Law x S L) (ha : 0 < a) (hu : 0 < u)
    (hu' : u < exp 1 * a * L) (hv : exp 1 * a * L < v) :
    ∀ᶠ m in atTop, ∀ B : ℝ, 0 ≤ B →
      (∀ n, Inside x m u v n → height x S m (k a m) n ≤ B) →
      peak x S m (k a m) ≤ B := by
  obtain ⟨b,hb,hba,hbl⟩ := left_gap h.hL ha hu hu'
  obtain ⟨c,hac,hcl⟩ := right_gap h.hL ha hv
  have hc := ha.trans hac
  have hv' := (hu.trans hu').trans hv
  filter_upwards [eventually_gt_atTop 1, (k_top ha).eventually (eventually_gt_atTop 0),
    (k_top hb).eventually h.bounded,(k_top hc).eventually h.bounded,
    h.beat ha hb hu hbl,h.beat ha hc hv' hcl] with m hm hi hbb hcb hl hr B hB hp
  by_contra! he
  let lb := peak x S m (k b m) * u ^ ((k a m:ℝ)/m - (k b m:ℝ)/m)
  let rb := peak x S m (k c m) * v ^ ((k a m:ℝ)/m - (k c m:ℝ)/m)
  have hmax : max B (max lb rb) < peak x S m (k a m) := max_lt he (max_lt hl hr)
  apply (not_le.mpr hmax)
  change norm m (k a m) (sSup (Set.range (mass x S (k a m)))) ≤ _
  refine norm_sup_le hm (Set.range_nonempty _) (le_max_of_le_left hB) ?_ ?_
  · rintro _ ⟨n,rfl⟩
    exact h.nn _ _
  rintro _ ⟨n,rfl⟩
  rcases le_or_gt (scale m * x n) u with hn|hn
  · exact le_max_of_le_right (le_max_of_le_left
      (h.compare hm hi hbb hu (.inl ⟨Nat.floor_mono
        (mul_le_mul_of_nonneg_right hba.le (by positivity)),hn⟩)))
  rcases le_or_gt v (scale m * x n) with ht|ht
  · exact le_max_of_le_right (le_max_of_le_right
      (h.compare hm hi hcb hv' (.inr ⟨Nat.floor_mono
        (mul_le_mul_of_nonneg_right hac.le (by positivity)),ht⟩)))
  exact le_max_of_le_left (hp n ⟨hn,ht⟩)

/-- Below the critical cutoff even the unrooted supremum is unchanged. -/
theorem Law.unchanged (h : Law x S L) {N : ℕ → ℕ}
    (hu : 0 < u) (hu' : u < exp 1 * L) (hN : ∀ᶠ m in atTop, scale m * x (N m) ≤ u) :
    ∀ᶠ m in atTop, tail (mass x S m) (N m) = moment x S m := by
  have h1 : u < exp 1 * 1 * L := by simpa
  have h2 : exp 1 * 1 * L < exp 1 * L + 1 := by linarith
  filter_upwards [eventually_gt_atTop 1,hN,h.bounded,h.focus one_pos hu h1 h2]
    with m hm hn hb hf
  have hk : k 1 m = m := by simp [k]
  rw [hk] at hf
  let T := tail (mass x S m) (N m)
  have hsub : {y | ∃ n, N m ≤ n ∧ mass x S m n = y} ⊆ Set.range (mass x S m) := by
    rintro _ ⟨n,_,rfl⟩; exact ⟨n,rfl⟩
  have ht : ∀ n, N m ≤ n → mass x S m n ≤ T :=
    fun n h' => le_csSup (hb.mono hsub) ⟨n,h',rfl⟩
  have ht0 := (h.nn m _).trans (ht _ le_rfl)
  have hm0 : 0 ≤ moment x S m := (h.nn m 0).trans (le_csSup hb ⟨0,rfl⟩)
  have hle := hf (norm m m T) (norm_nonneg hm m ht0) (fun n hin => by
    apply norm_mono hm m (h.nn _ _)
    apply ht
    by_contra! hbad
    exact (not_le.mpr hin.1)
      ((mul_le_mul_of_nonneg_left (h.mono hbad.le) (scale_pos hm).le).trans hn))
  refine le_antisymm (csSup_le_csSup hb (show {y | ∃ n, N m ≤ n ∧ mass x S m n = y}.Nonempty from ⟨mass x S m (N m),N m,le_rfl,rfl⟩) hsub) ?_
  have hm' : 0 < m := by omega
  change norm m m (moment x S m) ≤ _ at hle
  rw [norm_self hm,norm_self hm] at hle
  exact (Real.rpow_le_rpow_iff hm0 ht0 (by positivity : 0 < (m:ℝ)⁻¹)).mp
    (le_of_mul_le_mul_left hle (scale_pos hm))

end
end Tilt
