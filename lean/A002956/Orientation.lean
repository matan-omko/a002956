import A002956.Local

namespace A002956
namespace Orientation

/-- Two congruent integers at distance less than the modulus agree. -/
theorem lift_unique {a b q : ℤ} (hm : a ≡ b [ZMOD q]) (h : |b-a|<q) : a=b := by
  obtain ⟨k,hk⟩ := hm.dvd
  have hq := (abs_nonneg (b-a)).trans_lt h
  rw [hk, abs_mul, abs_of_pos hq] at h
  by_cases hz : k=0
  · simp [hz] at hk; omega
  · have h1 : 1 ≤ |k| := by have := abs_pos.mpr hz; omega
    nlinarith [mul_le_mul_of_nonneg_left h1 hq.le]

/-- A dense set in [1,J] realizes each difference d for which 2|S| > J+d. -/
theorem dense_difference (S : Finset ℕ) {J d : ℕ} (hs : S ⊆ Finset.Icc 1 J)
    (hn : J+d < 2*S.card) : ∃ j ∈ S, j+d ∈ S := by
  classical
  by_contra! h
  let U := S.image (fun j => j+d)
  have hcard : U.card = S.card :=
    Finset.card_image_of_injective S (fun _ _ e => Nat.add_right_cancel e)
  have dis : Disjoint S U := by
    apply Finset.disjoint_left.mpr
    intro x hx hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
    exact h j hj hx
  have sub : S ∪ U ⊆ Finset.Icc 1 (J+d) := by
    intro x hx
    obtain hx | hx := Finset.mem_union.mp hx
    · have hh := Finset.mem_Icc.mp (hs hx)
      exact Finset.mem_Icc.mpr ⟨hh.1,by omega⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      have hh := Finset.mem_Icc.mp (hs hj)
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hh := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, hcard, Nat.card_Icc] at hh
  omega

theorem small_differences {q u R : ℤ} (S : Finset ℕ) {J H : ℕ}
    (hS : S ⊆ Finset.Icc 1 J) (dense : J+H < 2*S.card)
    (hsmall : ∀ j ∈ S, ∃ z : ℤ, z ≡ u*(j:ℤ) [ZMOD q] ∧ |z|≤R) :
    ∀ d ≤ H, ∃ z : ℤ, z ≡ u*(d:ℤ) [ZMOD q] ∧ |z|≤2*R := by
  intro d hd
  obtain ⟨j,hj,hjd⟩ := dense_difference S hS (show J+d<2*S.card by omega)
  obtain ⟨a,ha,ha'⟩ := hsmall j hj
  obtain ⟨b,hb,hb'⟩ := hsmall (j+d) hjd
  refine ⟨b-a,?_,?_⟩
  · convert hb.sub ha using 1; push_cast; ring
  · linarith [abs_sub b a]

/-- Small representatives of successive multiples cannot wrap around the circle. -/
theorem no_wrap {q u R : ℤ} {H : ℕ} (hH : 1≤H) (hq : 3*R<q)
    (h : ∀ d ≤ H, ∃ z : ℤ, z ≡ u*(d:ℤ) [ZMOD q] ∧ |z|≤R) :
    ∃ v : ℤ, v ≡ u [ZMOD q] ∧ (H:ℤ)*|v| ≤ R := by
  classical
  obtain ⟨v,hv,hvR⟩ := h 1 hH
  simp at hv
  have run (k : ℕ) (hk : k≤H) : ∀ z : ℤ, z ≡ u*(k:ℤ) [ZMOD q] → |z|≤R → z = k*v := by
    induction k with
    | zero =>
      intro z hz hs
      simp only [Nat.cast_zero, mul_zero, zero_mul] at hz ⊢
      apply lift_unique hz
      simp only [zero_sub, abs_neg]
      have := abs_nonneg v
      omega
    | succ k ih =>
      obtain ⟨w,hw,hR⟩ := h k (by omega)
      intro z hz hZ
      have hh : w+v ≡ z [ZMOD q] := by
        apply Int.ModEq.trans _ hz.symm
        simpa [Nat.cast_succ, mul_add] using hw.add hv
      have he : w+v=z := lift_unique hh (by
        have h1 := abs_sub z (w+v)
        have h2 := abs_add_le w v
        linarith)
      rw [← he, ih (by omega) w hw hR]
      push_cast
      ring
  obtain ⟨w,hw,hwR⟩ := h H le_rfl
  rw [run H le_rfl w hw hwR,abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤H)] at hwR
  exact ⟨v,hv,hwR⟩

/-- Same-kernel uniqueness. Each element carries its two centered weights, s and t.
The stated inequalities are the finite regularity conditions needed for uniqueness. -/
theorem same_kernel {ι : Type*} [Fintype ι] (s t : ι → ℤ) (m : ι → ℕ)
    {q u R : ℤ} {H J : ℕ} (hH : 1≤H) (hq : 6*R<q) (qpos : 0<q)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 J) (dense : J+H<2*S.card)
    (small : ∀ j ∈ S, ∃ z : ℤ, z ≡ u*(j:ℤ) [ZMOD q] ∧ |z|≤R)
    (cap : ∀ i, m i ≠ 0 → 4*R*|s i| < (H:ℤ)*q)
    (center : ∀ i, m i ≠ 0 → 2*|t i|≤q)
    (action : ∀ i, t i ≡ u*s i [ZMOD q])
    (massS : ∑ i, s i*(m i:ℤ)=q) (massT : ∑ i, t i*(m i:ℤ)=q) :
    u ≡ 1 [ZMOD q] := by
  obtain ⟨v,hv,hvR⟩ := no_wrap hH (by linarith : 3*(2*R)<q)
    (small_differences S hS dense small)
  have eqs (i : ι) (hi : m i ≠ 0) : t i = v*s i := by
    have h1 := mul_le_mul_of_nonneg_right hvR (abs_nonneg (s i))
    have hcap := cap i hi
    have hsmall : 2*(|v| * |s i|)<q := by
      by_contra! hn
      have hh := mul_le_mul_of_nonneg_left hn (show (0:ℤ)≤H by positivity)
      nlinarith
    apply lift_unique ((action i).trans (hv.symm.mul_right _))
    have hd := abs_sub (v*s i) (t i)
    rw [abs_mul] at hd
    linarith [center i hi]
  have ht : (∑ i, t i*(m i:ℤ)) = v * ∑ i, s i*(m i:ℤ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : m i=0
    · simp [hi]
    · rw [eqs i hi, mul_assoc]
  rw [massS,massT] at ht
  have he : v=1 := by
    have : (v-1)*q=0 := by linarith
    rcases mul_eq_zero.mp this with hz | hz <;> omega
  simpa [he] using hv.symm

/-- A total absolute-weight budget discards only a bounded number of the
small weights. This supplies the dense set used in the congruence argument. -/
theorem regular_same_kernel {ι : Type*} [Fintype ι] (s t : ι→ℤ) (m : ι→ℕ)
    {q u R V : ℤ} {H J : ℕ} (hR : 0<R) (hH : 1≤H) (hq : 6*R<q) (qpos : 0<q)
    (W : Finset ℕ) (hW : W ⊆ Finset.Icc 1 J) (atWeight : ℕ→ι)
    (occ : ∀ j∈W, s (atWeight j)=(j:ℤ) ∧ m (atWeight j)≠0)
    (budget : ∑ i, |t i| * (m i:ℤ) ≤ V)
    (density : R*((J:ℤ)+H)+2*V < 2*R*W.card)
    (cap : ∀ i, m i≠0 → 4*R*|s i| < (H:ℤ)*q)
    (center : ∀ i, m i≠0 → 2*|t i|≤q)
    (action : ∀ i, t i ≡ u*s i [ZMOD q])
    (massS : ∑ i, s i*(m i:ℤ)=q) (massT : ∑ i, t i*(m i:ℤ)=q) : u ≡ 1 [ZMOD q] := by
  classical
  let S := W.filter fun j => |t (atWeight j)|≤R
  let bad := W \ S
  have hs : S⊆W := Finset.filter_subset _ _
  have hb : bad⊆W := Finset.sdiff_subset
  have card : bad.card + S.card = W.card := Finset.card_sdiff_add_card_eq_card hs
  have inj : Set.InjOn atWeight (↑bad) := by
    intro a ha b hh e
    have h1 := (occ a (hb ha)).1
    have h2 := (occ b (hb hh)).1
    rw [e,h2] at h1
    exact_mod_cast h1.symm
  have estimate : (bad.card:ℤ)*R ≤ V := calc
    _ = ∑ _j ∈ bad, R := by simp
    _ ≤ ∑ j ∈ bad, |t (atWeight j)| * (m (atWeight j):ℤ) := by
      apply Finset.sum_le_sum
      intro j hj
      have both := Finset.mem_sdiff.mp hj
      have costly : R < |t (atWeight j)| := by
        by_contra! h
        exact both.2 (Finset.mem_filter.mpr ⟨both.1,h⟩)
      have hm : (1:ℤ)≤m (atWeight j) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (occ j both.1).2
      nlinarith [mul_le_mul_of_nonneg_left hm (abs_nonneg (t (atWeight j)))]
    _ = ∑ i ∈ bad.image atWeight, |t i| * (m i:ℤ) := (Finset.sum_image (f := fun i => |t i| * (m i:ℤ)) inj).symm
    _ ≤ ∑ i, |t i| * (m i:ℤ) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => by positivity)
    _ ≤ _ := budget
  apply same_kernel s t m hH hq qpos S (hs.trans hW) _ _ cap center action massS massT
  · have hh : (bad.card:ℤ)+S.card=W.card := by exact_mod_cast card
    rw [← hh] at density
    have Hlt : R*((J:ℤ)+H) < R*(2*(S.card:ℤ)) := by nlinarith
    exact_mod_cast (lt_of_mul_lt_mul_left Hlt hR.le)
  · intro j hj
    obtain ⟨hmem,hsmall⟩ := Finset.mem_filter.mp hj
    exact ⟨t (atWeight j), by simpa [(occ j hmem).1] using action (atWeight j), hsmall⟩

/-- Every nontrivial translated fiber has a representative at circular distance
at least one quarter of the modulus. Summing differences around a permutation
avoids any assumption that the fiber has even cardinality. -/
theorem far_point {ι : Type*} [Fintype ι] [Nonempty ι] (perm : Equiv.Perm ι)
    (w : ι → ℤ) {q d : ℤ} (step : ∀ i, (w (perm i) - w i) ≡ d [ZMOD q])
    (nonzero : ¬d ≡ 0 [ZMOD q]) : ∃ i, q ≤ 4 * |w i| := by
  classical
  by_contra! near
  let i₀ : ι := Classical.choice ‹Nonempty ι›
  let k := w (perm i₀) - w i₀
  have bound (i : ι) : 2 * |w (perm i) - w i| < q := by
    linarith [abs_sub (w (perm i)) (w i), near (perm i), near i]
  have eq (i : ι) : w (perm i) - w i = k := by
    apply lift_unique ((step i).trans (step i₀).symm)
    have hk := bound i₀
    change 2*|k|<q at hk
    linarith [abs_sub k (w (perm i)-w i), bound i]
  have sumzero : ∑ i, (w (perm i) - w i) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp perm w, sub_self]
  simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sumzero
  have hpos : (0:ℤ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hk : k = 0 := (mul_eq_zero.mp sumzero).resolve_left (by omega)
  apply nonzero
  simpa only [← hk] using (step i₀).symm

/-- Five disjoint full fibers are incompatible with the total absolute-mass
budget of a second bounded-defect record, once its modulus exceeds 8B. -/
theorem five_fibers {ι τ : Type*} [Fintype ι] [Fintype τ] [Nonempty τ]
    (w : ι → ℤ) (slot : Fin 5 → τ → ι)
    (separate : ∀ j k x y, slot j x = slot k y → j=k)
    (perm : Fin 5 → Equiv.Perm τ) {q B : ℤ} (d : Fin 5 → ℤ)
    (step : ∀ j x, (w (slot j (perm j x)) - w (slot j x)) ≡ d j [ZMOD q])
    (nonzero : ∀ j, ¬ d j ≡ 0 [ZMOD q]) (budget : ∑ i, |w i| ≤ q+2*B) :
    q ≤ 8*B := by
  classical
  choose pick hp using fun j => far_point (perm j) (fun x => w (slot j x)) (step j) (nonzero j)
  let φ : Fin 5 → ι := fun j => slot j (pick j)
  have hi : Function.Injective φ := fun j k e => separate j k _ _ e
  have h₁ : (∑ j : Fin 5, q) ≤ ∑ j : Fin 5, 4*|w (φ j)| := Finset.sum_le_sum fun j _ => hp j
  have h₂ : (∑ j : Fin 5, |w (φ j)|) ≤ ∑ i, |w i| := by
    calc
      _ = ∑ i ∈ Finset.univ.image φ, |w i| := (Finset.sum_image (fun _ _ _ _ e => hi e)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => abs_nonneg _)
  rw [← Finset.mul_sum] at h₁
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₁
  norm_num at h₁
  linarith

end Orientation
end A002956
