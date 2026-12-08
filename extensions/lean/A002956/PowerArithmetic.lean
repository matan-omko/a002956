import A002956.PowerPeriod

namespace A002956.Power
open Finset
noncomputable section

def mark (d n : ℕ) : ℝ := if d∣n then 1 else 0

theorem mark_periodic {d p : ℕ} (h : d ∣ p) : Function.Periodic (mark d) p := by
  intro n; simp only [mark,Nat.dvd_add_left h]

/-- The squarefree kernel of a positive integer. -/
def rad (g : ℕ) := ∏ p ∈ g.primeFactors, p

theorem rad_dvd (g : ℕ) : rad g ∣ g := Nat.prod_primeFactors_dvd g

theorem rad_pos (g : ℕ) : 0 < rad g :=
  prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)

/-- Exactly the indices satisfying this gcd condition can contribute on the
progression d*n+r. This also covers a constant progression. -/
theorem visible_iff {g : ℕ} (hg : 0<g) (d r : ℕ) :
    (∃ n : ℕ, g∣d*n+r) ↔ g.gcd d∣r := by
  constructor
  · rintro ⟨n,hn⟩
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right g d) n)).mp
      ((Nat.gcd_dvd_left _ _).trans hn)
  · rintro ⟨b,rfl⟩
    haveI : NeZero g := ⟨hg.ne'⟩
    have he : (d : ZMod g) * (d : ZMod g)⁻¹ = ↑(g.gcd d) := by
      rw [ZMod.mul_inv_eq_gcd,ZMod.val_natCast,← Nat.gcd_rec g d]
    refine ⟨(-(d : ZMod g)⁻¹ * b).val,?_⟩
    rw [← Nat.modEq_zero_iff_dvd,← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_zero,ZMod.natCast_zmod_val]
    rw [← mul_assoc,mul_neg,he,neg_mul,neg_add_cancel]

private def stepFactor (p : ℕ) : ℝ := 1-(p:ℝ)⁻¹

theorem w_factors {g : ℕ} (hg : 0<g) (q : ℕ) :
    w g (g*q) = (∏ p ∈ (g.gcd q).primeFactors, stepFactor p) / (g.totient:ℝ) := by
  have hd : 0<g.gcd q := Nat.gcd_pos_of_pos_left q hg
  have ht : (0:ℝ)<g.totient := by exact_mod_cast Nat.totient_pos.mpr hg
  have he : ((g.gcd q).totient:ℝ) = (g.gcd q:ℝ) *
      ∏ p ∈ (g.gcd q).primeFactors, stepFactor p := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors (g.gcd q))
    simpa [stepFactor] using h
  rw [w_mul hg,he]
  field_simp
  ring

private theorem support_eq {g : ℕ} (hg : 0<g) (q k : ℕ) (h : rad g∣k) :
    (g.gcd (q+k)).primeFactors = (g.gcd q).primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors,Nat.dvd_gcd_iff,
    (Nat.gcd_pos_of_pos_left (q+k) hg).ne',(Nat.gcd_pos_of_pos_left q hg).ne',
    ne_eq,not_false_eq_true,and_true]
  by_cases hp : p.Prime ∧ p∣g
  · have hpk : p∣k :=
      (dvd_prod_of_mem (fun p : ℕ => p)
        (Nat.mem_primeFactors.mpr ⟨hp.1,hp.2,hg.ne'⟩)).trans h
    rw [Nat.dvd_add_left hpk]
  · tauto

theorem w_rad_periodic {g : ℕ} (hg : 0<g) : Function.Periodic (w g) (g*rad g) := by
  intro n
  by_cases h : g∣n
  · obtain ⟨q,rfl⟩ := h
    rw [← mul_add,w_factors hg,w_factors hg,support_eq hg q _ dvd_rfl]
  · rw [w_of_not_dvd h,w_of_not_dvd (fun hd => h
      ((Nat.dvd_add_left (dvd_mul_right _ _)).mp hd))]

/-- Changing just one prime in the gcd support changes the weight. -/
theorem change_prime {g p q b : ℕ} (hg : 0<g) (hp : p ∈ g.primeFactors)
    (hq : p∣q) (hb : ¬p∣b) (ho : ∀ ℓ ∈ g.primeFactors, ℓ≠p → ℓ∣b) :
    w g (g*q) ≠ w g (g*(q+b)) := by
  have he : p ∈ (g.gcd q).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
      Nat.dvd_gcd (Nat.mem_primeFactors.mp hp).2.1 hq,(Nat.gcd_pos_of_pos_left q hg).ne'⟩
  have hn : p ∉ (g.gcd (q+b)).primeFactors := fun h =>
    hb ((Nat.dvd_add_right hq).mp ((Nat.dvd_gcd_iff.mp (Nat.mem_primeFactors.mp h).2.1).2))
  have hs : (g.gcd q).primeFactors = insert p (g.gcd (q+b)).primeFactors := by
    ext ℓ
    by_cases hl : ℓ=p
    · subst ℓ; simp [he]
    rw [mem_insert,or_iff_right hl]
    by_cases hm : ℓ ∈ g.primeFactors
    · simp only [Nat.mem_primeFactors,Nat.dvd_gcd_iff,Nat.dvd_add_left (ho ℓ hm hl),
        (Nat.gcd_pos_of_pos_left q hg).ne',(Nat.gcd_pos_of_pos_left (q+b) hg).ne',
        ne_eq,not_false_eq_true,and_true]
    · exact iff_of_false
        (fun h => hm (Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) hg.ne' h))
        (fun h => hm (Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) hg.ne' h))
  have ht : (0:ℝ)<g.totient := by exact_mod_cast Nat.totient_pos.mpr hg
  have hf : stepFactor p < 1 := by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    exact sub_lt_self _ (by positivity)
  have hpos : 0 < ∏ ℓ ∈ (g.gcd (q+b)).primeFactors, stepFactor ℓ := by
    apply prod_pos
    intro ℓ hℓ
    have h1 : (1:ℝ)<ℓ := by exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).one_lt
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h1)
  rw [w_factors hg,w_factors hg,hs,prod_insert hn]
  exact (div_lt_div_of_pos_right (mul_lt_of_lt_one_left hpos hf) ht).ne

/-- If the weight on g*(q+b*n) is constant, every prime of g must divide b.
For a missing prime p we hit zero mod p and then move by a multiple of all
the other primes, changing just the p-factor. -/
private theorem constant_step {g q b : ℕ} (hg : 0<g)
    (h : ∀ t : ℕ, w g (g*(b*t+q)) = w g (g*q)) : rad g∣b := by
  apply prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp))
  intro p hp
  by_contra hb
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hc := (hpr.coprime_iff_not_dvd.mpr hb).gcd_eq_one
  obtain ⟨t,ht⟩ := (visible_iff hpr.pos b q).mpr (by rw [hc]; exact one_dvd _)
  let u := ∏ ℓ ∈ g.primeFactors.erase p, ℓ
  have hu : ¬p∣u := by
    intro hd
    obtain ⟨ℓ,hℓ,hpl⟩ := ((Nat.prime_iff.mp hpr).dvd_finset_prod_iff (fun n => n)).mp hd
    exact (mem_erase.mp hℓ).1
      ((Nat.prime_of_mem_primeFactors (mem_erase.mp hℓ).2).dvd_iff_eq hpr.ne_one |>.mp hpl)
  have hnb : ¬p∣b*u := fun hd => (hpr.dvd_mul.mp hd).elim hb hu
  have ho (ℓ : ℕ) (hℓ : ℓ∈g.primeFactors) (hne : ℓ≠p) : ℓ ∣ b*u :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => i) (mem_erase.mpr ⟨hne,hℓ⟩)) _
  apply change_prime hg hp ht hnb ho
  rw [show b*t+q+b*u=b*(t+u)+q by ring,h,h]

/-- A visible weight retains precisely its ambient period divided by its gcd
with the stride. An invisible weight vanishes on the whole progression. -/
theorem w_affine_periodic_iff {g : ℕ} (hg : 0<g) (d r p : ℕ) :
    Function.Periodic (fun n => w g (d*n+r)) p ↔ (g.gcd d ∣ r → g*rad g ∣ d*p) := by
  constructor
  · intro h hv
    obtain ⟨n,q,hq⟩ := (visible_iff hg d r).mpr hv
    have ht (t : ℕ) : w g (d*p*t+g*q) = w g (g*q) := by
      rw [← hq,show d*p*t+(d*n+r) = d*(n+t*p)+r by ring]
      exact h.nat_mul t n
    have hd : g∣d*p := by
      by_contra hn
      have hp : 0 < w g (g*q) := by
        have h₀ := Nat.gcd_pos_of_pos_left q hg
        have h₁ := Nat.totient_pos.mpr h₀
        have h₂ := Nat.totient_pos.mpr hg
        rw [w_mul hg]; positivity
      have ht' := ht 1
      rw [mul_one,w_of_not_dvd (fun hh => hn ((Nat.dvd_add_left (dvd_mul_right g q)).mp hh))]
        at ht'
      exact hp.ne ht'
    obtain ⟨b,hb⟩ := hd
    rw [hb]
    apply mul_dvd_mul_left
    apply constant_step (q:=q) hg
    intro t
    rw [mul_add,← mul_assoc,← hb]
    exact ht t
  · intro h
    by_cases hv : g.gcd d ∣ r
    · intro n
      change w g (d*(n+p)+r) = _
      rw [mul_add,add_right_comm]
      obtain ⟨k,hk⟩ := h hv
      rw [hk,mul_comm _ k]
      exact (w_rad_periodic hg).nat_mul k (d*n+r)
    · have hz (n : ℕ) : w g (d*n+r) = 0 :=
        w_of_not_dvd (fun hn => hv ((visible_iff hg d r).mp ⟨n,hn⟩))
      intro n
      exact (hz _).trans (hz n).symm

theorem w_periodic_iff {g p : ℕ} (hg : 0<g) :
    Function.Periodic (w g) p ↔ g*rad g ∣ p := by
  simpa using w_affine_periodic_iff hg 1 0 p

/-- A period can be tested at the diagonal of the smallest index where
divisibility fails. The support condition prevents larger terms entering
that test after cancelling a single prime from a common period. -/
private theorem period_all (s : Finset ℕ) (u : ℕ → ℝ) (F : ℕ → ℕ → ℝ)
    (D : ℕ → ℕ) (hs : ∀ g ∈ s, 0<g)
    (hD : ∀ g, 0<g → 0<D g)
    (hz : ∀ g n, ¬g∣n → F g n = 0)
    (hf : ∀ g m, 0<g → D g ∣ m → Function.Periodic (F g) m)
    (ht : ∀ g m, 0<g → (∀ t : ℕ, F g (g+t*m) = F g g) → D g ∣ m)
    (hc : ∀ {g h m ℓ t : ℕ}, 0<h → ℓ.Prime → D g ∣ ℓ*m → ¬D g ∣ m →
      D h ∣ ℓ*m → h ∣ g+t*m → h ∣ g) {p : ℕ} :
    Function.Periodic (fun n => ∑ g ∈ s, u g * F g n) p ↔
      ∀ g ∈ s, u g ≠ 0 → D g ∣ p := by
  classical
  constructor
  · intro hp
    let Good (r : ℕ) := 0<r ∧ ∀ g ∈ s, u g ≠ 0 → D g ∣ r*p
    have ex : ∃ r, Good r := ⟨∏ g ∈ s, D g, prod_pos (fun g h => hD g (hs g h)),
      fun g h _ => dvd_mul_of_dvd_left (dvd_prod_of_mem D h) p⟩
    let r := Nat.find ex
    have hr : Good r := Nat.find_spec ex
    suffices r = 1 by simpa [this] using hr.2
    by_contra hne
    obtain ⟨ℓ,hℓ,k,hk⟩ := Nat.exists_prime_and_dvd hne
    have hk0 : 0<k := Nat.pos_of_ne_zero (fun e => hr.1.ne' (by rw [hk,e,mul_zero]))
    apply Nat.find_min ex (show k<r by rw [hk]; exact lt_mul_of_one_lt_left hk0 hℓ.one_lt)
    refine ⟨hk0,?_⟩
    let m := k*p
    have hd (j) (hj : j ∈ s) (hu : u j ≠ 0) : D j ∣ ℓ*m := by
      simpa only [hk,mul_assoc,m] using hr.2 j hj hu
    let bad := s.filter (fun j => u j ≠ 0 ∧ ¬D j ∣ m)
    intro i hi hui
    change D i ∣ m
    by_contra h
    have hb : bad.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hui,h⟩⟩
    let g := bad.min' hb
    obtain ⟨hg,hu,hn⟩ := mem_filter.mp (show g ∈ bad from min'_mem bad hb)
    apply hn
    apply ht g m (hs g hg)
    intro t
    have he : ∑ j ∈ s, u j * (F j (g+t*m) - F j g) = 0 := by
      simp only [mul_sub,sum_sub_distrib,sub_eq_zero]
      exact (hp.nat_mul k).nat_mul t g
    rw [sum_eq_single_of_mem g hg] at he
    · exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hu)
    intro j hj hne
    by_cases hj0 : u j = 0
    · rw [hj0,zero_mul]
    by_cases hdj : D j ∣ m
    · rw [show F j (g+t*m) = F j g from (hf j m (hs j hj) hdj).nat_mul t g,
        sub_self,mul_zero]
    have hjg : ¬j∣g := fun hjg => hne (le_antisymm (Nat.le_of_dvd (hs g hg) hjg)
      (min'_le bad j (mem_filter.mpr ⟨hj,hj0,hdj⟩)))
    rw [hz _ _ hjg,hz _ _ (fun a => hjg (hc (hs j hj) hℓ (hd g hg hu) hn
      (hd j hj hj0) a)),sub_self,mul_zero]
  · intro h n
    apply sum_congr rfl
    intro g hg
    by_cases hu : u g=0
    · rw [hu,zero_mul,zero_mul]
    · rw [hf _ _ (hs g hg) (h _ hg hu) n]

/-- The least period of a finite sum of divisibility indicators is the lcm
of the denominators with nonzero coefficients. -/
theorem mark_periodic_sum_iff (s : Finset ℕ) (u : ℕ → ℝ) (hs : ∀ g ∈ s, 0<g)
    {p : ℕ} : Function.Periodic (fun n => ∑ g ∈ s, u g * mark g n) p ↔
      ∀ g ∈ s, u g ≠ 0 → g∣p := by
  apply period_all s u mark id hs (fun _ h => h) (fun _ _ h => if_neg h)
    (fun _ _ _ h => mark_periodic h)
  · intro g m _ he
    simpa [mark,Nat.dvd_add_right (dvd_refl g)] using he 1
  · intro g h m ℓ t _ hℓ hg hn hh ht
    change g ∣ ℓ*m at hg
    change ¬g ∣ m at hn
    change h ∣ ℓ*m at hh
    obtain ⟨b,hb⟩ := hg
    have hb' : ¬ ℓ ∣ b := by
      rintro ⟨a,rfl⟩
      exact hn ⟨a,Nat.eq_of_mul_eq_mul_left hℓ.pos (by rw [hb]; ring)⟩
    have hx : h ∣ g*ℓ := by
      apply (Nat.dvd_add_left (show h ∣ t*(ℓ*m) from dvd_mul_of_dvd_right hh t)).mp
      convert dvd_mul_of_dvd_left ht ℓ using 1
      ring
    have hy : h ∣ g*b := hb ▸ (show h∣ℓ*m from hh)
    simpa only [Nat.gcd_mul_left,(hℓ.coprime_iff_not_dvd.mpr hb').gcd_eq_one,
      mul_one] using Nat.dvd_gcd hx hy

/-- No cancellation between the weights at different indices can shorten
the lcm of their individual least periods. -/
theorem periodic_sum_iff (s : Finset ℕ) (u : ℕ → ℝ) (hs : ∀ g ∈ s, 0<g)
    {p : ℕ} : Function.Periodic (fun n => ∑ g ∈ s, u g * w g n) p ↔
      ∀ g ∈ s, u g ≠ 0 → g * rad g ∣ p := by
  apply period_all s u w (fun g => g*rad g) hs (fun g h => Nat.mul_pos h (rad_pos g))
    (fun _ _ h => w_of_not_dvd h) (fun _ _ hg h => (w_periodic_iff hg).mpr h)
  · intro g m hg he
    have ha : Function.Periodic (fun n => w g (m*n+g)) 1 := by
      intro n
      simp only [mul_comm m,add_comm _ g,he]
    simpa using (w_affine_periodic_iff hg m g 1).mp ha (Nat.gcd_dvd_left _ _)
  · intro g h m ℓ t hh hℓ _ _ hd ht
    have hd' : h ∣ m := by
      by_cases hv : ℓ ∣ h
      · apply Nat.dvd_of_mul_dvd_mul_left hℓ.pos
        rw [mul_comm ℓ h]
        exact (mul_dvd_mul_left h (dvd_prod_of_mem (fun p => p)
          (Nat.mem_primeFactors.mpr ⟨hℓ,hv,hh.ne'⟩))).trans hd
      exact (hℓ.coprime_iff_not_dvd.mpr hv).symm.dvd_of_dvd_mul_left
        ((dvd_mul_right h (rad h)).trans hd)
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hd' t)).mp ht

theorem top_period {k p : ℕ} (hk : 0<k) (u : ℕ → ℝ) (hu : u k ≠ 0)
    (h : Function.Periodic (fun n => ∑ g ∈ Icc 1 k, u g * w g n) p) : k * rad k ∣ p :=
  (periodic_sum_iff _ u (fun _ hi => (mem_Icc.mp hi).1)).mp h k
    (mem_Icc.mpr ⟨hk,le_rfl⟩) hu

end
end A002956.Power
