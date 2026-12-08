import LinearClass
import LinearUnitary
import Mathlib.NumberTheory.Divisors

/-!
# Linear minimax for arbitrary collections of divisor rows

A centered product attains the lower bound using precisely the proper
unitary divisors of the target. Conversely, saturation of the extractor
forces those rows even when arbitrarily many other rows are allowed.
-/

namespace Minimax.Dictionary
open Finset
noncomputable section

variable (D : Dictionary) {m : ℕ}

private theorem prime_center {p e : ℕ} (hp : p.Prime) (he : 0 < e) (n : ℕ) :
    |D.w (p^e) n - D.radius (p^e)| ≤ D.radius (p^e) := by
  rw [D.radius_pow hp he, abs_le]
  have h := D.bounds hp he
  by_cases hd : p^e ∣ n
  · by_cases hu : p^(e+1) ∣ n
    · rw [D.tail hp he hu]; constructor <;> linarith
    · rw [D.peak hp he hd hu]; constructor <;> linarith
  · rw [D.zero hd]; constructor <;> linarith

/-- A residual of fixed leading coefficient, with exact support. -/
theorem centered_product (hm : 0 < m) :
    ∃ v : ℕ → ℝ, v m = 1 ∧
      (∀ g, g ∣ m → (v g ≠ 0 ↔ g.Coprime (m/g))) ∧
      ∀ n, |∑ g ∈ m.divisors, v g * D.w g n| ≤ D.radius m := by
  induction m using Nat.recOnPrimePow with
  | h0 => omega
  | h1 =>
    refine ⟨fun _ => 1, rfl, fun g hg => ?_, fun n => ?_⟩
    · simp [Nat.eq_one_of_dvd_one hg]
    · simp [D.one,radius]
  | h a p e hp hpa he ih =>
    let q := p^e
    have hq : 0 < q := pow_pos hp.pos _
    have ha : 0 < a := Nat.pos_of_ne_zero fun h => hpa (h ▸ dvd_zero p)
    have hc : q.Coprime a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left _
    obtain ⟨v,hv,hs,hi⟩ := ih ha
    let c := D.radius q
    have hcp : 0 < c := D.radius_pos hq
    let u := fun g => ∑ d ∈ a.divisors,
      ((if g = q*d then v d else 0) - (if g = d then c * v d else 0))
    have hqa (b : ℕ) : ¬q*b ∣ a := fun hd =>
      hpa ((dvd_pow_self p he.ne').trans (dvd_of_mul_right_dvd hd))
    have upper (b : ℕ) (hb : b ∣ a) : u (q*b) = v b := by
      simp [u, sum_sub_distrib, Nat.mul_right_inj hq.ne', sum_ite_eq,
        Nat.mem_divisors,hqa b,hb,ha.ne']
    have lower (b : ℕ) (hb : b ∣ a) : u b = -(c * v b) := by
      have hne (d : ℕ) : b ≠ q*d := fun h => hqa d (h ▸ hb)
      simp [u, sum_sub_distrib,hne,sum_ite_eq,Nat.mem_divisors,hb,ha.ne']
    refine ⟨u,(upper a dvd_rfl).trans hv,?_,?_⟩
    · intro g hg
      rw [unitary_split hp he ha hpa hg]
      constructor
      · intro h
        by_cases hga : g ∣ a
        · rw [lower g hga,neg_ne_zero,mul_ne_zero_iff] at h
          exact Or.inl ⟨hga,(hs g hga).mp h.2⟩
        obtain ⟨d,hd,hn⟩ := exists_ne_zero_of_sum_ne_zero h
        have hd' := (Nat.mem_divisors.mp hd).1
        rw [if_neg (show g ≠ d from fun h => hga (h ▸ hd')),sub_zero] at hn
        split_ifs at hn with heq
        · exact Or.inr ⟨d,hd',(hs d hd').mp hn,heq⟩
        · contradiction
      · rintro (⟨hga,hg'⟩|⟨b,hb,hb',rfl⟩)
        · rw [lower g hga,neg_ne_zero]
          exact mul_ne_zero hcp.ne' ((hs g hga).mpr hg')
        · exact (upper b hb).symm ▸ (hs b hb).mpr hb'
    · intro n
      have hu : (∑ g ∈ (q*a).divisors, u g * D.w g n) =
          (D.w q n - c) * (∑ d ∈ a.divisors, v d * D.w d n) := by
        simp only [u, sum_mul]
        rw [sum_comm, mul_sum]
        apply sum_congr rfl
        intro d hd
        have hd' := (Nat.mem_divisors.mp hd).1
        have h₁ : q*d ∈ (q*a).divisors :=
          Nat.mem_divisors.mpr ⟨mul_dvd_mul_left q hd',hm.ne'⟩
        have h₂ : d ∈ (q*a).divisors :=
          Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right hd' q,hm.ne'⟩
        simp only [sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq', if_pos h₁, if_pos h₂,
          D.mul hq (Nat.pos_of_mem_divisors hd) (Nat.Coprime.of_dvd_right hd' hc)]
        ring
      rw [hu, abs_mul,D.radius_mul hq ha hc]
      exact mul_le_mul (D.prime_center hp he n) (hi n) (abs_nonneg _) hcp.le

variable {D} {S : Set ℕ} {f : ℕ → ℝ}

/-- If two extremal residuals have equal leading coefficient, their values
coincide on every divisor. The average cannot lose any amplitude there. -/
theorem Extractor.unique (E : D.Extractor m) {x y : ℕ → ℝ} {r : ℝ}
    (hx : ∀ n, n ∣ m → |x n| ≤ r) (hy : ∀ n, n ∣ m → |y n| ≤ r)
    (ex : E.L x = r) (ey : E.L y = r) : ∀ n, n ∣ m → x n = y n := by
  have hb : ∀ n, n ∣ m → |(x+y) n| ≤ r+r := fun n hn =>
    (abs_add_le _ _).trans (add_le_add (hx n hn) (hy n hn))
  have hr := (abs_nonneg _).trans (hx m dvd_rfl)
  have sat := (E.tight (x+y) (r+r) hb).2 (by
    rw [map_add,ex,ey,abs_of_nonneg (add_nonneg hr hr)])
  intro n hn
  have he := sat n hn
  rw [Pi.add_apply, abs_eq (add_nonneg hr hr)] at he
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hx n hn)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hy n hn)
  rcases he with h|h <;> linarith

variable (D)

/-- Every sharp linear predictor uses all proper unitary divisors, even if
the bound is assumed only on the divisor box of m. -/
theorem linear_necessary (hm : 0 < m) (hS : m ∉ S) (hf : D.Linear S f)
    (hb : ∀ n : ℕ, n ∣ m → |D.w m n - f n| ≤ D.radius m) :
    ∀ d : ℕ, d ∣ m → d.Coprime (m/d) → d ≠ m → d ∈ S := by
  obtain ⟨E⟩ := D.extractor_exists hm
  obtain ⟨v,hv,hs,hi⟩ := D.centered_product hm
  let y := fun n => ∑ g ∈ m.divisors, v g * D.w g n
  have he := E.unique (x:=D.w m - f) (y:=y) hb (fun n _ => hi n)
    (by rw [map_sub,E.delta,if_pos rfl,hf.killed hS E,sub_zero])
    (by rw [show E.L y = _ from E.sum m.divisors v (Nat.mem_divisors_self _ hm.ne'),hv,one_mul])
  intro d hd hc hdm
  by_contra hdS
  have hp := Nat.pos_of_dvd_of_pos hd hm
  obtain ⟨F⟩ := D.extractor_exists hp
  have hev := F.congr (f := D.w m - f) (g := y) (fun n hn => he n (hn.trans hd))
  rw [map_sub,F.delta,if_neg hdm.symm,hf.killed hdS F,sub_zero,
    show F.L y = _ from F.sum m.divisors v (Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩)] at hev
  exact (mul_ne_zero ((hs d hd).mpr hc) (D.radius_pos hp).ne') hev.symm

/-- Sharp linear approximation holds exactly when all proper unitary
divisors are retained. Unrelated rows, even multiples of m, cannot help. -/
theorem linear_sharp_iff (hm : 0 < m) (hS : m ∉ S) :
    (∃ f, D.Linear S f ∧ ∀ n, |D.w m n - f n| ≤ D.radius m) ↔
    ∀ d : ℕ, d ∣ m → d.Coprime (m/d) → d ≠ m → d ∈ S := by
  classical
  constructor
  · rintro ⟨f,hf,hb⟩
    exact D.linear_necessary hm hS hf (fun n _ => hb n)
  intro h
  obtain ⟨v,hv,hs,hi⟩ := D.centered_product hm
  let s := (m.divisors.erase m).filter (fun g => v g ≠ 0)
  have hsub : ↑s ⊆ S := by
    intro g hg
    obtain ⟨hg',hn⟩ := mem_filter.mp hg
    obtain ⟨hne,hd⟩ := mem_erase.mp hg'
    have hd' := (Nat.mem_divisors.mp hd).1
    exact h g hd' ((hs g hd').mp hn) hne
  refine ⟨_,⟨s,fun g => -v g,hsub,rfl⟩,fun n => ?_⟩
  simp only [s,neg_mul,sum_neg_distrib,sub_neg_eq_add,sum_filter]
  have aux (g : ℕ) : (if v g ≠ 0 then v g * D.w g n else 0) = v g * D.w g n := by
    split <;> simp_all only [not_not,zero_mul]
  simp only [aux]
  have hr := hi n
  rw [← add_sum_erase _ _ (Nat.mem_divisors_self _ hm.ne'),hv,one_mul] at hr
  exact hr

end
end Minimax.Dictionary
