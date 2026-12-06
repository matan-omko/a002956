import A002956.CoefficientAvoid

namespace A002956.Transfer
open Finset Sieve LiftedParts Differences
noncomputable section
variable {α σ : Type} [Fintype α] [DecidableEq α]

/-- The unrestricted level of vectors of mass m. -/
def level (w : α → ℕ) (m : ℕ) := restricted w m 1 ∅

theorem mem_level {w : α → ℕ} (hw : ∀ i, 0<w i) (m : ℕ) (v : α → ℕ) :
    v ∈ level w m ↔ Packets.mass w v=m := by
  simp [level, mem_restricted w hw]

/-- Filtered weighted sums equal unfiltered ones at the shifted mass. -/
theorem peel {w : α → ℕ} (hw : ∀ i, 0<w i) (i : α) (a m : ℕ) (f : (α → ℕ) → ℝ)
    (inv : ∀ v : α → ℕ, f (v+Pi.single i a) = f v) :
    (∑ v ∈ level w m, if a≤v i then f v else 0) =
      if a*w i≤m then ∑ v ∈ level w (m-a*w i), f v else 0 := by
  let shift := fun v : α → ℕ => v+Pi.single i a
  have mass (v : α → ℕ) : Packets.mass w (shift v) = Packets.mass w v+a*w i := by
    simp [shift,Packets.mass,mul_add,sum_add_distrib,Pi.single_apply,mul_ite,sum_ite_eq',mul_comm a]
  rw [← sum_filter]
  by_cases h : a*w i≤m
  · rw [if_pos h]
    have he : (level w m).filter (fun v => a≤v i) = (level w (m-a*w i)).image shift := by
      ext v
      rw [mem_filter,mem_image,mem_level hw]
      constructor
      · rintro ⟨hv,ha⟩
        let u := v-Pi.single i a
        have hu : shift u=v := by
          funext j
          by_cases hj : j=i
          · subst j; simp [shift,u]; omega
          · simp [shift,u,Pi.single_eq_of_ne hj]
        refine ⟨u,(mem_level hw _ _).mpr ?_,hu⟩
        have hh := mass u
        rw [hu,hv] at hh
        omega
      · rintro ⟨u,hu,rfl⟩
        rw [mass,(mem_level hw _ _).mp hu,Nat.sub_add_cancel h]
        exact ⟨rfl,by simp [shift]⟩
    have hi : Function.Injective shift := fun _ _ e => add_right_cancel e
    rw [he,sum_image hi.injOn]
    exact sum_congr rfl (fun v _ => inv v)
  rw [if_neg h]
  apply sum_eq_zero
  intro v hv
  obtain ⟨hm,ha⟩ := mem_filter.mp hv
  have hi := single_le_sum (s:=univ) (fun j => fun _ => Nat.zero_le (w j*v j)) (mem_univ i)
  apply False.elim
  apply h
  rw [Nat.mul_comm a]
  exact (Nat.mul_le_mul_left _ ha).trans (hi.trans_eq ((mem_level hw _ _).mp hm))

def run (step : α → σ → σ) : List α → (α → ℕ) → σ → σ
  | [], _, s => s
  | i::L, v, s => run step L v ((step i)^[v i] s)

omit [Fintype α] [DecidableEq α] in
theorem run_eq (step : α → σ → σ) {x y : α → ℕ} {L : List α}
    (eq : ∀ i∈L, x i=y i) (s : σ) : run step L x s = run step L y s := by
  induction L generalizing s with
  | nil => rfl
  | cons i L ih =>
    rw [run,run,eq i List.mem_cons_self]
    exact ih (fun j hj => eq j (List.mem_cons_of_mem _ hj)) _

theorem telescoping (f : ℕ → ℝ) (a k : ℕ) :
    f (min k a) = f 0 + ∑ j ∈ range k, if j+1≤a then f (j+1)-f j else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,← add_assoc,← ih]
    split
    · next h => rw [min_eq_left h,min_eq_left (by omega : k≤a)]; ring
    · next h => rw [min_eq_right (by omega : a≤k+1),min_eq_right (by omega : a≤k),add_zero]

theorem stable {f : σ → σ} (s : σ) {k : ℕ} (h : f^[k+1] s = f^[k] s) (a : ℕ) :
    f^[min k a] s = f^[a] s := by
  by_cases ha : a≤k
  · rw [min_eq_right ha]
  rw [min_eq_left (by omega : k≤a)]
  have eq : f (f^[k] s) = f^[k] s := by simpa only [Function.iterate_succ_apply'] using h
  conv_rhs => rw [← Nat.sub_add_cancel (by omega : k≤a),Function.iterate_add_apply]
  exact (Function.iterate_fixed eq _).symm

/-- Clearing each geometric denominator leaves the first differences of
the scores for successive multiplicities. A cap at a stationary state
gives a finite recurrence without any approximation. -/
def evaluate (w cap : α → ℕ) (step : α → σ → σ) (score : σ → ℝ) (f : ℕ → ℝ) :
    List α → σ → ℕ → ℝ
  | [], s, m => f m * score s
  | i::L, s, m =>
    evaluate w cap step score f L s m +
      ∑ j ∈ range (cap i), if (j+1)*w i≤m then
        evaluate w cap step score f L ((step i)^[j+1] s) (m-(j+1)*w i) -
        evaluate w cap step score f L ((step i)^[j] s) (m-(j+1)*w i) else 0

theorem evaluate_eq {w : α → ℕ} (hw : ∀ i, 0<w i)
    (cap : α → ℕ) (step : α → σ → σ)
    (done : ∀ i s, (step i)^[cap i+1] s=(step i)^[cap i] s)
    (score : σ → ℝ) (f : ℕ → ℝ) {N : ℕ}
    (base : ∀ m, m≤N → R w ∅ m=f m) (L : List α) (nodup : L.Nodup)
    (s : σ) (m : ℕ) (hm : m≤N) :
    (∑ v ∈ level w m, score (run step L v s)) = evaluate w cap step score f L s m := by
  induction L generalizing m s with
  | nil =>
    simp only [run,evaluate,sum_const,nsmul_eq_mul,← base m hm]
    rfl
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp nodup
    let part := fun j (v : α → ℕ) => score (run step L v ((step i)^[j] s))
    have point (v : α → ℕ) : score (run step (i::L) v s) = score (run step L v s) +
        ∑ j ∈ range (cap i), if j+1≤v i then part (j+1) v-part j v else 0 := by
      have e := telescoping (fun j => part j v) (v i) (cap i)
      unfold part at e ⊢
      rw [stable s (done i s),Function.iterate_zero_apply] at e
      exact e
    simp_rw [point]
    rw [sum_add_distrib,sum_comm (s:=level w m),evaluate,ih hL s m hm]
    congr 1
    apply sum_congr rfl
    intro j _
    have peel' := peel hw i (j+1) m (fun v => part (j+1) v-part j v) (by
      intro v
      have eq (t : σ) : run step L (v+Pi.single i (j+1)) t=run step L v t := by
        apply run_eq
        intro a ha
        have hne : a≠i := fun h => hi (h ▸ ha)
        simp [Pi.single_eq_of_ne hne]
      simp only [part,eq])
    rw [peel']
    split
    · rw [sum_sub_distrib]
      unfold part
      rw [ih hL _ _ (by omega),ih hL _ _ (by omega)]
    · rfl

variable {g q : ℕ}

/-- A new copy of weight j and color c updates the attainable subset pairs
with mass at most b. Retain pairs already reachable before that copy. -/
def addPair (b j : ℕ) (c : ZMod g) (X : ℕ → ZMod g → Prop) (m : ℕ) (r : ZMod g) :=
  X m r ∨ (m≤b ∧ j≤m ∧ X (m-j) (r-c))

theorem add_stops {j : ℕ} (hj : 0<j) (b : ℕ) (c : ZMod g) (X : ℕ → ZMod g → Prop) :
    (addPair b j c)^[b/j+1] X=(addPair b j c)^[b/j] X := by
  let T := addPair b j c
  have eq (k m : ℕ) (r : ZMod g) (hm : m<(k+1)*j ∨ b<m) :
      T^[k+1] X m r=T^[k] X m r := by
    induction k generalizing m r with
    | zero =>
      have h : m<j ∨ b<m := by simpa using hm
      simp only [Function.iterate_one,Function.iterate_zero_apply,T,addPair]
      exact propext (or_iff_left (by omega))
    | succ k ih =>
      rw [Function.iterate_succ_apply' T (k+1)]
      have ht : m<(k+1+1)*j ∨ b<m := hm
      rw [Nat.add_mul,one_mul] at ht
      by_cases h : m≤b ∧ j≤m
      · have he := ih (m-j) (r-c) (by omega)
        have ha : T^[k+1] X m r ↔ T^[k] X m r ∨ (m≤b ∧ j≤m ∧ T^[k] X (m-j) (r-c)) := by
          rw [Function.iterate_succ_apply' T k]
          rfl
        change (T^[k+1] X m r ∨ (m≤b ∧ j≤m ∧ T^[k+1] X (m-j) (r-c))) = _
        rw [he,ha]
        simp only [or_assoc,or_self]
      · have clean (Y : ℕ → ZMod g → Prop) : T Y m r = Y m r := by
          exact propext (or_iff_left (fun hs => h ⟨hs.1,hs.2.1⟩))
        exact clean _
  funext m r
  apply eq
  have h := Nat.lt_mul_div_succ b hj
  rw [mul_comm] at h
  omega

theorem colored_transfer (hq : 0<q) (b : ℕ) (C : Fin (g*q) → ZMod g)
    (score : (ℕ → ZMod g → Prop) → ℝ) (L : List (Fin (g*q))) (nodup : L.Nodup)
    (s : ℕ → ZMod g → Prop) :
    (∑ v ∈ level (size q) q, score (run (fun i => addPair b (size q i) (C i)) L v s)) =
      evaluate (size q) (fun i => b / size q i) (fun i => addPair b (size q i) (C i))
        score (partitionPart g) L s q :=
  evaluate_eq (fun i => (size_bounds hq i).1) _ _
    (fun i => add_stops (size_bounds hq i).1 b (C i)) _ _
    (fun _ hm => restrict_empty hq hm) L nodup s q le_rfl

end
end A002956.Transfer
