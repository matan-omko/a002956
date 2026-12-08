import A002956.PowerLocal

/-! Carry a pointwise approximation together with a fixed-row fit. The
latter is used only for coefficient identification, so its implicit
constant need not be uniform. -/
namespace A002956.Correction
open Power Filter Asymptotics Real Finset
noncomputable section

def Matched (q d : ℕ) (f : ℕ → ℝ) (v E : ℝ) : Prop :=
  ∃ a, Fit f a d ∧ |v - ∑ i ∈ range (d+1), a i * (1/√(q:ℝ))^i| ≤ E

namespace Matched
variable {q d : ℕ} {f f' : ℕ → ℝ} {v E v' E' : ℝ}

theorem exact_zero (h : 0 ≤ E) : Matched q d (fun _ => 0) 0 E := by
  refine ⟨fun _ => 0,?_,by simpa⟩
  simp only [Fit,zero_mul,sum_const_zero,sub_self]
  exact isBigO_zero _ _

theorem mono (h : Matched q d f v E) (he : E ≤ E') : Matched q d f v E' := by
  obtain ⟨a,ha,hb⟩ := h
  exact ⟨a,ha,hb.trans he⟩

theorem add (h : Matched q d f v E) (h' : Matched q d f' v' E') :
    Matched q d (fun k => f k + f' k) (v+v') (E+E') := by
  obtain ⟨a,ha,hb⟩ := h
  obtain ⟨b,hc,hd⟩ := h'
  unfold Fit at ha hc
  refine ⟨fun i => a i+b i, (ha.add hc).congr (fun k => ?_) (fun k => rfl),?_⟩
  · simp only [add_mul,sum_add_distrib]; ring
  · simp only [add_mul,sum_add_distrib,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add hb hd)

theorem mul (h : Matched q d f v E) (c : ℝ) :
    Matched q d (fun k => c*f k) (c*v) (|c| * E) := by
  obtain ⟨a,ha,hb⟩ := h
  unfold Fit at ha
  refine ⟨fun i => c*a i, (ha.const_mul_left c).congr (fun k => ?_) (fun k => rfl),?_⟩
  · simp only [mul_assoc,← mul_sum,mul_sub]
  · simp only [mul_assoc,← mul_sum,← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg c)

theorem sum {ι : Type*} (S : Finset ι) {F : ι → ℕ → ℝ} {V : ι → ℝ}
    (h : ∀ i ∈ S, Matched q d (F i) (V i) E) :
    Matched q d (fun k => ∑ i ∈ S, F i k) (∑ i ∈ S, V i) (S.card*E) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (exact_zero (q:=q) (d:=d) (le_refl (0:ℝ)))
  | @insert i S hi ih =>
    simp only [sum_insert hi,card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm ((S.card:ℝ)*E)]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem identify {a : ℕ → ℝ} (h : Matched q d f v E) (fit : Fit f' a d)
    (he : (fun k : ℕ => f k - f' k) =O[atTop] (fun k : ℕ => (1/√(k:ℝ))^(d+1))) :
    |v - ∑ i ∈ range (d+1), a i * (1/√(q:ℝ))^i| ≤ E := by
  obtain ⟨b,hb,hc⟩ := h
  have hu {i : ℕ} (hi : i ≤ d) := (hb.transfer he).unique fit hi
  rwa [sum_congr (s₁:=range (d+1)) rfl (fun i hi =>
    congrArg (fun z => z*(1/√(q:ℝ))^i) (hu (Nat.le_of_lt_succ (mem_range.mp hi))))] at hc
end Matched
end
end A002956.Correction
