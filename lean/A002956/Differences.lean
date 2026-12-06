import A002956.Sieve
import A002956.Asymptotic

namespace A002956.Differences
open Sieve Finset
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {w : α → ℕ}

def R (w : α → ℕ) (B : Finset α) (s : ℕ) : ℝ := (restricted w s 1 B).card

theorem mass_add (w : α → ℕ) (a : α) (v : α → ℕ) :
    Packets.mass w (v + Pi.single a 1) = Packets.mass w v + w a := by
  simp [Packets.mass,mul_add,sum_add_distrib,Pi.single_apply,mul_ite,sum_ite_eq']

theorem recurrence (hw : ∀ a, 0<w a) {a : α} {B : Finset α} (ha : a∉B) (s : ℕ) :
    R w B (s+w a) = R w B s + R w (insert a B) (s+w a) := by
  let f (v : α → ℕ) := v + Pi.single a 1
  have inj : Function.Injective f := fun _ _ e => add_right_cancel e
  let U := (restricted w s 1 B).image f
  let V := restricted w (s+w a) 1 (insert a B)
  have pos (v : α → ℕ) : 0 < f v a := by simp [f]
  have dis : Disjoint U V := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have h := ((mem_restricted w hw _ _ _ _).mp hy).2 a (mem_insert_self _ _)
    exact (not_lt_of_ge (pos v)) h
  have eq : restricted w (s+w a) 1 B = U ∪ V := by
    ext x
    rw [mem_restricted w hw,mem_union]
    constructor
    · rintro ⟨h,hB⟩
      by_cases hx : x a=0
      · right
        refine (mem_restricted w hw _ _ _ _).mpr ⟨h,?_⟩
        intro b hb
        rcases mem_insert.mp hb with rfl|hb
        · omega
        · exact hB b hb
      left
      let v := x - Pi.single a (1:ℕ)
      have hv : f v=x := by
        funext b
        by_cases he : b=a
        · subst b; simp [f,v]; omega
        · simp [f,v,Pi.single_eq_of_ne he]
      refine mem_image.mpr ⟨v,(mem_restricted w hw _ _ _ _).mpr ⟨?_,?_⟩,hv⟩
      · apply Nat.add_right_cancel (m:=w a)
        rw [← mass_add]
        exact (congrArg (Packets.mass w) hv).trans h
      · intro b hb
        exact lt_of_le_of_lt (Nat.sub_le _ _) (hB b hb)
    · rintro (h|h)
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        obtain ⟨hm,hB⟩ := (mem_restricted w hw _ _ _ _).mp hv
        refine ⟨by rw [show f v = _ from rfl,mass_add,hm],?_⟩
        intro b hb
        have ne : b≠a := fun e => ha (e ▸ hb)
        simpa [f,Pi.single_eq_of_ne ne] using hB b hb
      · obtain ⟨hm,hB⟩ := (mem_restricted w hw _ _ _ _).mp h
        exact ⟨hm,fun b hb => hB b (mem_insert_of_mem hb)⟩
  unfold R
  rw [eq,card_union_of_disjoint dis,show U.card = _ from card_image_of_injective _ inj,Nat.cast_add]

theorem mono (hw : ∀ a, 0<w a) {B : Finset α} {e : α} (he : w e=1) (h : e∉B) :
    Monotone (R w B) := by
  apply monotone_nat_of_le_succ
  intro t
  have hh := recurrence hw h t
  rw [he] at hh
  rw [hh]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem recover_one (hw : ∀ a, 0<w a) {B : Finset α} {e a : α}
    (he : w e=1) (h : e∉B) (ha : a∉B) (hp : 1<w a)
    (s M : ℕ) : R w (insert a B) s * ((M:ℝ)+1) ≤ R w B (s+M*w a) := by
  have hn : e ∉ insert a B := by simp [h,show e≠a by intro q; rw [q] at he; omega]
  have mon := mono hw he hn
  induction M with
  | zero =>
    simp only [Nat.cast_zero,zero_add,mul_one,zero_mul,add_zero]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro v hv
    obtain ⟨hv,hb⟩ := (mem_restricted w hw _ _ _ _).mp hv
    exact (mem_restricted w hw _ _ _ _).mpr ⟨hv,fun b h' => hb b (mem_insert_of_mem h')⟩
  | succ M ih =>
    rw [Nat.succ_mul,← add_assoc,recurrence hw ha,Nat.cast_succ,mul_add _ _ 1,mul_one]
    exact add_le_add ih (mon (by omega))

theorem step (hw : ∀ a, 0<w a) {B : Finset α} {a b : α}
    (ha : a∉B) (hb : b∉B) (hab : w b=w a+1) (k s : ℕ) (hs : w a≤s) :
    delta (R w B) (k+1) s =
      delta (R w (insert b B)) k (s+1) - delta (R w (insert a B)) k s := by
  induction k generalizing s with
  | zero =>
    have h1 := recurrence hw ha (s-w a)
    have h2 := recurrence hw hb (s-w a)
    rw [Nat.sub_add_cancel hs] at h1
    rw [hab,← add_assoc,Nat.sub_add_cancel hs] at h2
    simp only [delta]; linarith
  | succ k ih =>
    rw [delta,ih _ (by omega),ih _ hs]
    conv_rhs => lhs; rw [delta]
    conv_rhs => rhs; rw [delta]
    ring

/-- The k-th difference requires k distinct absent types. Each recurrence
branches into two choices of a forbidden size and leaves size one available. -/
theorem bound (hw : ∀ a, 0<w a) {e : α} (he : w e=1) (k M : ℕ)
    (types : ∀ j : ℕ, 2≤j → j≤2*k+1 → ∃ a, w a=j)
    (B : Finset α) (clear : ∀ a ∈ B, 2*k+1 < w a)
    (s N : ℕ) (hs : 2*k≤s) (room : s+k+M*(k*(2*k+1))≤N) :
    |delta (R w B) k s| * ((M:ℝ)+1)^k ≤ 2^k * R w B N := by
  induction k generalizing B s N with
  | zero =>
    have h : e∉B := by intro h; have := clear e h; omega
    have hp : 0≤R w B s := Nat.cast_nonneg _
    simp only [delta,pow_zero,mul_one,one_mul,abs_of_nonneg hp]
    exact mono hw he h (by omega)
  | succ k ih =>
    obtain ⟨a,ha⟩ := types (2*k+2) (by omega) (by omega)
    obtain ⟨b,hb⟩ := types (2*k+3) (by omega) (by omega)
    have fresh (x : α) (h : w x≤2*k+3) : x∉B := by
      intro hx; have := clear x hx; omega
    have ne : e∉B := fresh _ (by omega)
    let T := s+1+k+M*(k*(2*k+1))
    have aux (x : α) (hx : 2*k+1 < w x) (hy : w x≤2*k+3)
        (t : ℕ) (ht : s≤t) (ht' : t≤s+1) :
        |delta (R w (insert x B)) k t| * ((M:ℝ)+1)^(k+1) ≤ 2^k * R w B N := by
      have good : ∀ z ∈ insert x B, 2*k+1 < w z := by
        intro z hz
        rcases mem_insert.mp hz with rfl|h
        · exact hx
        · have := clear z h; omega
      have small := ih (fun j l u => types j l (by omega)) _ good t T (by omega) (by unfold T; omega)
      have cap : T + M*w x ≤ N := by
        unfold T
        rw [add_assoc,← Nat.mul_add]
        have h : k*(2*k+1)+w x ≤ (k+1)*(2*(k+1)+1) := by nlinarith
        exact le_trans (Nat.add_le_add (by omega) (Nat.mul_le_mul_left M h)) room
      have big := (recover_one hw he ne (fresh _ hy) (by omega) T M).trans (mono hw he ne cap)
      rw [pow_succ ((M:ℝ)+1),← mul_assoc]
      apply (mul_le_mul_of_nonneg_right small (by positivity : (0:ℝ)≤M+1)).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left big (by positivity)
    rw [step hw (fresh a (by omega)) (fresh b (by omega)) (by omega) k s (by omega)]
    apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity : (0:ℝ)≤((M:ℝ)+1)^(k+1))).trans
    rw [add_mul,pow_succ (2:ℝ),mul_right_comm ((2:ℝ)^k) 2 _,mul_two]
    exact add_le_add (aux b (by omega) (by omega) _ (by omega) (by omega))
      (aux a (by omega) (by omega) _ (by omega) (by omega))

end
end A002956.Differences
