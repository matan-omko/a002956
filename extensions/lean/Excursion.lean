import Fibers
import TiltDefs

/-! A single recurrent profile controls the minimax radius at either scale. -/

namespace Joint
open Filter
open scoped Topology
noncomputable section

variable {α : Type*} {W : ℕ → α} {z c p : ℕ → ℝ}
  {X : ℕ} {A B δ : ℝ}

private theorem ts_le {u : ℕ → ℝ} (hu : ∀ n, X ≤ n → u n ≤ B) :
    Tilt.tail u X ≤ B := by
  apply csSup_le (show {a | ∃ n, X ≤ n ∧ u n = a}.Nonempty from ⟨_,X,le_rfl,rfl⟩)
  rintro _ ⟨n,hn,rfl⟩
  exact hu n hn

private theorem le_ts {u : ℕ → ℝ} (hu : ∀ n, X ≤ n → u n ≤ B) (n : ℕ) (hn : X ≤ n) :
    u n ≤ Tilt.tail u X := by
  refine le_csSup ⟨B,?_⟩ ⟨n,hn,rfl⟩
  rintro _ ⟨i,hi,rfl⟩
  exact hu i hi

/-- Every tail predictor has the same accuracy on the limiting profile. -/
theorem profile_fit (hr : Returns W c)
    (hlim : Tendsto (fun n => z n - c n) atTop (𝓝 0))
    {r : ℝ} {f : α → ℝ} (h : ∀ n, X ≤ n → |z n - f (W n)| ≤ r)
    (n : ℕ) : |c n - f (W n)| ≤ r := by
  apply le_of_forall_sub_le
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds _ hε))
  obtain ⟨m,hm,hw,hc⟩ := hr n (max X N)
  have ha : |z m - c m| < ε := by
    simpa [Metric.mem_ball,Real.dist_eq] using hN m ((le_max_right _ _).trans hm)
  rw [hw,hc]
  have htri := abs_sub_le (c m) (z m) (f (W m))
  rw [abs_sub_comm (c m) (z m)] at htri
  linarith [h m ((le_max_left _ _).trans hm)]

/-- Every tail contains the asymptotic price. A uniform perturbation only
increases the price by its own size. -/
theorem near_limit (hr : Returns W c)
    (hlim : Tendsto (fun n => z n - c n) atTop (𝓝 0))
    (hc : ∀ n, |c n| ≤ B) (hδ : ∀ n, X ≤ n → |z n - c n| ≤ δ) :
    radius W c 1 ≤ radius W z X ∧ radius W z X ≤ radius W c 1 + δ := by
  have hm := minimax (W := W) (X := 1) (fun n _ => hc n)
  have hz : ∀ n, X ≤ n → |z n| ≤ δ+B := by
    intro n hn
    simpa only [sub_add_cancel] using (abs_add_le (z n - c n) (c n)).trans
      (add_le_add (hδ n hn) (hc n))
  have ht := minimax (W := W) hz
  constructor
  · obtain ⟨f,hf⟩ := ht.1
    exact hm.2 ⟨f,fun n _ => profile_fit hr hlim hf n⟩
  · obtain ⟨g,hg⟩ := hm.1
    refine ht.2 ⟨g,fun n hn => ?_⟩
    obtain ⟨m,hm',hw,he⟩ := hr n 1
    have hg' : |c n - g (W n)| ≤ radius W c 1 := by rw [hw,he]; exact hg m hm'
    linarith [abs_sub_le (z n) (c n) (g (W n)), hδ n hn]

/-- For a target bounded below by −B, every near-maximizer shares its fiber
with a recurrent value of size at most B. The constant here is one. -/
theorem near_abs (hr : Returns W c)
    (hlim : Tendsto (fun n => z n - c n) atTop (𝓝 0))
    (hc : ∀ n, |c n| ≤ B) (hneg : ∀ n, X ≤ n → -B ≤ z n)
    (hb : ∀ n, X ≤ n → |z n| ≤ A) :
    |2 * radius W z X - Tilt.tail (fun n => |z n|) X| ≤ B := by
  have hm := minimax (W := W) hb
  obtain ⟨f,hf⟩ := hm.1
  have hup : Tilt.tail (fun n => |z n|) X ≤ 2 * radius W z X + B := by
    apply ts_le
    intro n hn
    have h := abs_sub_le (z n) (f (W n)) (c n)
    rw [abs_sub_comm (f (W n)) (c n)] at h
    have ha : |z n| ≤ |z n - c n| + |c n| := by
      simpa only [sub_add_cancel] using abs_add_le (z n - c n) (c n)
    linarith [hc n,hf n hn,profile_fit hr hlim hf n]
  have htop : Fits W z X ((Tilt.tail (fun n => |z n|) X + B) / 2) := by
    apply fits_iff.mpr
    intro n m hn hm' _
    linarith [le_ts (u := fun i => |z i|) hb n hn,le_abs_self (z n),hneg m hm']
  have hmin : radius W z X ≤ (Tilt.tail (fun n => |z n|) X + B) / 2 := hm.2 htop
  rw [abs_le]
  constructor <;> linarith

/-- The same bound after approximating the target by nonnegative moments. -/
theorem near_positive (hr : Returns W c)
    (hlim : Tendsto (fun n => z n - c n) atTop (𝓝 0))
    (hc : ∀ n, |c n| ≤ B) (hp : ∀ n, X ≤ n → 0 ≤ p n)
    (hclose : ∀ n, X ≤ n → |z n - p n| ≤ B) (hb : ∀ n, X ≤ n → p n ≤ A) :
    |2 * radius W z X - Tilt.tail p X| ≤ 2*B := by
  have hdiff (n : ℕ) (hn : X ≤ n) : |(|z n|) - p n| ≤ B := by
    simpa only [abs_of_nonneg (hp n hn)] using
      (abs_abs_sub_abs_le_abs_sub (z n) (p n)).trans (hclose n hn)
  have hz : ∀ n, X ≤ n → |z n| ≤ A+B := by
    intro n hn
    linarith [(abs_le.mp (hdiff n hn)).2,hb n hn]
  have hneg : ∀ n, X ≤ n → -B ≤ z n := by
    intro n hn
    linarith [(abs_le.mp (hclose n hn)).1,hp n hn]
  have h := near_abs hr hlim hc hneg hz
  have hi : Tilt.tail (fun n => |z n|) X ≤ Tilt.tail p X + B := by
    apply ts_le
    intro n hn
    linarith [(abs_le.mp (hdiff n hn)).2,le_ts hb n hn]
  have lo : Tilt.tail p X ≤ Tilt.tail (fun n => |z n|) X + B := by
    apply ts_le
    intro n hn
    linarith [(abs_le.mp (hdiff n hn)).1,le_ts (u := fun i => |z i|) hz n hn]
  rw [abs_le] at h ⊢
  constructor <;> linarith

end
end Joint
