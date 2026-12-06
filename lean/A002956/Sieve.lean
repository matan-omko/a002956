import A002956.Packets
import A002956.Partitions

namespace A002956.Sieve
open Finset
open Packets

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Partitions of mass s with fewer than D copies of every type in B. -/
noncomputable def restricted (w : α → ℕ) (s D : ℕ) (B : Finset α) : Finset (α → ℕ) :=
  (Fintype.piFinset (fun a => range (if a ∈ B then D else s+1))).filter (fun v => Packets.mass w v = s)

theorem mem_restricted (w : α → ℕ) (hw : ∀ a, 0<w a) (s D : ℕ)
    (B : Finset α) (v : α → ℕ) :
    v ∈ restricted w s D B ↔ Packets.mass w v=s ∧ ∀ a ∈ B, v a<D := by
  classical
  simp only [restricted,mem_filter,Fintype.mem_piFinset,mem_range]
  constructor
  · rintro ⟨hb,hm⟩
    exact ⟨hm,fun a ha => by simpa [ha] using hb a⟩
  · rintro ⟨hm,hb⟩
    refine ⟨fun a => ?_,hm⟩
    by_cases ha : a ∈ B
    · simpa [ha] using hb a ha
    · have hh := single_le_sum (s := Finset.univ) (f := fun i => w i*v i)
          (fun i _ => Nat.zero_le _) (mem_univ a)
      change w a*v a ≤ Packets.mass w v at hh
      have mult := Nat.le_mul_of_pos_left (v a) (hw a)
      simp only [if_neg ha]
      omega

/-- A bound valid at every finite size and every real 0 < x < 1.
Each marked type of weight at most K costs a factor 1-x^(K*D). -/
theorem fixed_set (w : α → ℕ) (hw : ∀ a, 0<w a) (s D K : ℕ)
    (B : Finset α) (small : ∀ a∈B, w a ≤ K) {x : ℝ} (h0 : 0<x) (h1 : x<1) :
    ((restricted w s D B).card:ℝ) * x^s ≤
      (1-x^(K*D))^B.card * ∏ a, (1-x^(w a))⁻¹ := by
  classical
  let r (a : α) := range (if a∈B then D else s+1)
  let box := Fintype.piFinset r
  let A := restricted w s D B
  have subset : A⊆box := Finset.filter_subset _ _
  have weights (v : α → ℕ) : (∏ a, (x^(w a))^(v a)) = x^(Packets.mass w v) := by
    simp only [← pow_mul,Finset.prod_pow_eq_pow_sum,Packets.mass]
  have eval : (A.card:ℝ)*x^s = ∑ v ∈ A, ∏ a, (x^(w a))^(v a) := by
    calc
      _ = ∑ _v ∈ A, x^s := by simp
      _ = _ := sum_congr rfl fun v hv => by
        rw [weights, ((mem_restricted w hw s D B v).mp hv).1]
  have factor (a : α) : ∑ j ∈ r a, (x^(w a))^j ≤
      (if a∈B then 1-x^(K*D) else 1) * (1-x^(w a))⁻¹ := by
    have hpow := pow_lt_one₀ h0.le h1 (hw a).ne'
    rw [← div_eq_mul_inv,le_div_iff₀ (by linarith)]
    dsimp [r]
    rw [geom_sum_mul_neg]
    by_cases hb : a∈B
    · simp only [if_pos hb,← pow_mul]
      have hh := Nat.mul_le_mul_right D (small a hb)
      exact sub_le_sub_left (pow_le_pow_of_le_one h0.le h1.le hh) _
    · simp only [if_neg hb]
      linarith [pow_nonneg (pow_nonneg h0.le (w a)) (s+1)]
  calc
    _ = _ := eval
    _ ≤ ∑ v ∈ box, ∏ a, (x^(w a))^(v a) :=
      sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => by positivity)
    _ = ∏ a, ∑ j ∈ r a, (x^(w a))^j := (prod_univ_sum r _).symm
    _ ≤ ∏ a, (if a∈B then 1-x^(K*D) else 1) * (1-x^(w a))⁻¹ :=
      prod_le_prod (fun _ _ => by positivity) (fun a _ => factor a)
    _ = _ := by
      rw [prod_mul_distrib]
      congr 1
      simp [prod_ite]

/-- All partitions for which at least r of the types in U have multiplicity <D. -/
noncomputable def failures (w : α → ℕ) (s D r : ℕ) (U : Finset α) : Finset (α → ℕ) :=
  (U.powersetCard r).biUnion (restricted w s D)

theorem mem_failures (w : α → ℕ) (hw : ∀ a, 0<w a) (s D r : ℕ)
    (U : Finset α) (v : α → ℕ) :
    v ∈ failures w s D r U ↔ Packets.mass w v=s ∧ r≤(U.filter (fun a => v a<D)).card := by
  classical
  simp only [failures,mem_biUnion,mem_powersetCard,mem_restricted w hw]
  constructor
  · rintro ⟨B,⟨hU,hB⟩,hm,hD⟩
    refine ⟨hm,hB ▸ card_le_card (show B ⊆ U.filter (fun a => v a<D) from
      fun a ha => mem_filter.mpr ⟨hU ha,hD a ha⟩)⟩
  · rintro ⟨hm,hr⟩
    obtain ⟨B,hB,br⟩ := Finset.exists_subset_card_eq hr
    exact ⟨B,⟨hB.trans (filter_subset _ _),br⟩,hm,fun a ha => (mem_filter.mp (hB ha)).2⟩

/-- The exact binomial prefactor counts the choices of failed types. -/
theorem many_missing (w : α → ℕ) (hw : ∀ a, 0<w a) (s D K r : ℕ)
    (U : Finset α) (small : ∀ a∈U, w a ≤ K) {x : ℝ} (h0 : 0<x) (h1 : x<1) :
    ((failures w s D r U).card:ℝ)*x^s ≤
      (Nat.choose U.card r : ℝ)*(1-x^(K*D))^r * ∏ a, (1-x^(w a))⁻¹ := by
  classical
  let C := U.powersetCard r
  let value := (1-x^(K*D))^r * ∏ a, (1-x^(w a))⁻¹
  have hh : (failures w s D r U).card ≤ ∑ B ∈ C, (restricted w s D B).card :=
    card_biUnion_le
  have hc : C.card = Nat.choose U.card r := card_powersetCard _ _
  calc
    _ ≤ (∑ B ∈ C, ((restricted w s D B).card:ℝ))*x^s := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hh
    _ = ∑ B ∈ C, ((restricted w s D B).card:ℝ)*x^s := sum_mul _ _ _
    _ ≤ ∑ _B ∈ C, value := by
      apply sum_le_sum
      intro B hB
      have hb := mem_powersetCard.mp hB
      simpa [value,hb.2] using fixed_set w hw s D K B (fun a ha => small a (hb.1 ha)) h0 h1
    _ = _ := by simp [value,hc,mul_assoc]

/-- Specialization to the actual indexed colored partitions used in E. -/
theorem colored_failures (g s D K r : ℕ) (U : Finset (Fin s × Fin g))
    (small : ∀ a∈U, partSize a.1 ≤ K) {x : ℝ} (h0 : 0<x) (h1 : x<1) :
    (Nat.card {p : Colored g s // partWeight p=s ∧
      r≤(U.filter (fun a => (p a).val<D)).card} : ℝ) * x^s ≤
      (Nat.choose U.card r : ℝ)*(1-x^(K*D))^r * ∏ a : Fin s × Fin g, (1-x^(partSize a.1))⁻¹ := by
  classical
  let w := fun a : Fin s × Fin g => partSize a.1
  let V := failures w s D r U
  let encode (p : {p : Colored g s // partWeight p=s ∧ r≤(U.filter (fun a => (p a).val<D)).card}) :
      {f // f ∈ V} :=
    ⟨fun a => (p.val a).val,(mem_failures w (fun a => size_pos a.1) s D r U _).mpr p.property⟩
  have inj : Function.Injective encode := by
    intro p t h
    exact Subtype.ext (funext fun a => Fin.ext (congrFun (congrArg Subtype.val h) a))
  have hcard := Nat.card_le_card_of_injective encode inj
  rw [Nat.card_eq_fintype_card (α := {f // f ∈ V}),Fintype.card_coe] at hcard
  apply le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (_ : ℝ)≤(V.card:ℝ)) (by positivity))
  exact many_missing w (fun a => size_pos a.1) s D K r U small h0 h1

/-- A union bound for the types appearing at least once. Removing one occurrence
of a gives a partition of s-w(a); the cost in the weighted count is x^w(a). -/
theorem large_parts (w : α → ℕ) (hw : ∀ a, 0<w a) (s : ℕ) (V : Finset α)
    {x : ℝ} (h0 : 0<x) (h1 : x<1) :
    (((restricted w s 0 ∅).filter (fun v => ∃ a∈V, 0<v a)).card:ℝ)*x^s ≤
      (∑ a ∈ V, x^(w a)) * ∏ a, (1-x^(w a))⁻¹ := by
  classical
  let A := restricted w s 0 ∅
  let used := fun a => A.filter (fun v => 0<v a)
  have cover : A.filter (fun v => ∃ a∈V, 0<v a) ⊆ V.biUnion used := by
    intro v hv
    obtain ⟨hm,a,ha,hpos⟩ := mem_filter.mp hv
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hm,hpos⟩⟩
  have per (a : α) : ((used a).card:ℝ)*x^s ≤ x^(w a) * ∏ i, (1-x^(w i))⁻¹ := by
    by_cases big : s<w a
    · have empty : used a = ∅ := by
        apply Finset.eq_empty_of_forall_not_mem
        intro v hv
        have both := mem_filter.mp hv
        have hm := ((mem_restricted w hw s 0 ∅ v).mp both.1).1
        have hh := single_le_sum (s := Finset.univ) (f := fun i => w i*v i)
          (fun i _ => Nat.zero_le _) (mem_univ a)
        change w a*v a ≤ Packets.mass w v at hh
        have low := Nat.le_mul_of_pos_right (w a) both.2
        omega
      rw [empty]
      simp only [card_empty,Nat.cast_zero,zero_mul]
      exact mul_nonneg (by positivity) (prod_nonneg fun i _ =>
        inv_nonneg.mpr (sub_nonneg.mpr (pow_le_one₀ h0.le h1.le)))
    · let remove (v : α → ℕ) := Function.update v a (v a-1)
      have eqn (v : α→ℕ) (h : 0<v a) : v = remove v + Pi.single a 1 := by
        funext i
        by_cases hi : i=a
        · subst i; simp [remove]; omega
        · simp [remove,hi,Pi.single_eq_of_ne hi]
      have maps {v : α→ℕ} (h : v∈used a) : remove v ∈ restricted w (s-w a) 0 ∅ := by
        have both := mem_filter.mp h
        have hm := ((mem_restricted w hw s 0 ∅ v).mp both.1).1
        have hadd : Packets.mass w (remove v + Pi.single a 1) = Packets.mass w (remove v) + w a := by
          simp [Packets.mass,mul_add,sum_add_distrib,Pi.single_apply,mul_ite,sum_ite_eq']
        rw [← eqn v both.2,hm] at hadd
        exact (mem_restricted w hw _ _ _ _).mpr ⟨by omega,by simp⟩
      have inj : Set.InjOn remove (used a) := by
        intro u hu v hv e
        exact (eqn u (mem_filter.mp hu).2).trans (e ▸ (eqn v (mem_filter.mp hv).2).symm)
      have cardle := card_le_card (show (used a).image remove ⊆ restricted w (s-w a) 0 ∅ by
        intro v hv
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
        exact maps hu)
      rw [card_image_of_injOn inj] at cardle
      have hb := fixed_set w hw (s-w a) 0 0 ∅ (by simp) h0 h1
      simp only [card_empty,pow_zero,one_mul] at hb
      have hs := Nat.sub_add_cancel (le_of_not_gt big)
      calc
        _ = x^(w a)*(((used a).card:ℝ)*x^(s-w a)) := by rw [mul_left_comm,← pow_add]; congr 2; omega
        _ ≤ x^(w a)*(((restricted w (s-w a) 0 ∅).card:ℝ)*x^(s-w a)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast cardle) (by positivity)) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have cardle := (card_le_card cover).trans card_biUnion_le
  calc
    _ ≤ (∑ a ∈ V, ((used a).card:ℝ))*x^s := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast cardle
    _ = _ := sum_mul _ _ _
    _ ≤ ∑ a ∈ V, x^(w a) * ∏ i, (1-x^(w i))⁻¹ := sum_le_sum fun a _ => per a
    _ = _ := (sum_mul _ _ _).symm

end A002956.Sieve
