import A002956.Basic
namespace A002956.Packets

/-- A fixed alphabet of positive colored part types. -/
def mass {α : Type*} [Fintype α] (w : α → ℕ) (v : α → ℕ) := ∑ a, w a*v a
def Level {α : Type*} [Fintype α] (w : α → ℕ) (s : ℕ) := {v : α → ℕ // mass w v=s}

theorem finite_level {α : Type*} [Fintype α] {w : α → ℕ} (hw : ∀ a, 0<w a) (s : ℕ) :
    Finite (Level w s) := by
  classical
  have bound (v : Level w s) (a : α) : v.val a ≤ s := by
    have hh := Finset.single_le_sum (s := Finset.univ) (fun i _ => Nat.zero_le (w i*v.val i))
      (Finset.mem_univ a)
    change _ ≤ mass w v.val at hh
    rw [v.property] at hh
    exact (Nat.le_mul_of_pos_left _ (hw a)).trans hh
  let encode (v : Level w s) (a : α) : Fin (s+1) := ⟨v.val a,Nat.lt_succ_of_le (bound v a)⟩
  apply Finite.of_injective encode
  intro x y h
  exact Subtype.ext (funext fun a => congrArg Fin.val (congrFun h a))

def avoids {α : Type*} {r : ℕ} (P : Fin r → α → ℕ) (v : α → ℕ) :=
  ∀ j, ∃ a, v a < P j a

def augment {α : Type*} {r M : ℕ} (P : Fin r → α → ℕ)
    (pad : (Fin r → Fin (M+1)) → α → ℕ) (v : α → ℕ) (k : Fin r → Fin (M+1)) (a : α) :=
  v a + (∑ j, (k j).val * P j a) + pad k a

/-- Disjoint supports let the image recover the number of copies of each
forbidden packet, even when a packet includes repeated copies of a single type. -/
theorem recover {α : Type*} {r M : ℕ} (P : Fin r → α → ℕ)
    (dis : ∀ j l a, j ≠ l → P j a ≠ 0 → P l a = 0)
    (pad : (Fin r → Fin (M+1)) → α → ℕ)
    (free : ∀ k j a, P j a ≠ 0 → pad k a = 0)
    {x y : α → ℕ} (hx : avoids P x) (hy : avoids P y) {k l : Fin r → Fin (M+1)}
    (he : augment P pad x k = augment P pad y l) : k=l ∧ x=y := by
  classical
  have coord (v : α → ℕ) (c : Fin r → Fin (M+1)) (j : Fin r) (a : α) (hj : P j a ≠ 0) :
      augment P pad v c a = v a + (c j).val*P j a := by
    unfold augment
    rw [free c j a hj,add_zero,Finset.sum_eq_single j]
    · intro z _ h
      simp [dis j z a (Ne.symm h) hj]
    · simp
  have le {v v' : α → ℕ} (hv' : avoids P v') {c c' : Fin r → Fin (M+1)}
      (e : augment P pad v c=augment P pad v' c') (j : Fin r) : (c j).val≤(c' j).val := by
    obtain ⟨a,ha⟩ := hv' j
    have hp : P j a ≠ 0 := by omega
    have eq := congrFun e a
    rw [coord _ _ j a hp,coord _ _ j a hp] at eq
    by_contra! h
    have hh := Nat.mul_le_mul_right (P j a) (show (c' j).val+1≤(c j).val by omega)
    rw [Nat.add_mul,one_mul] at hh
    omega
  have hk : k=l := funext fun j => Fin.ext (le_antisymm (le hy he j) (le hx he.symm j))
  refine ⟨hk,?_⟩
  subst l
  funext a
  have hh := congrFun he a
  unfold augment at hh
  omega

/-- The cardinality estimate before any asymptotics. Each forbidden-packet
constraint costs a factor M+1 by injecting into partitions at a larger mass. -/
theorem count_bound {α : Type*} [Fintype α] {r M s N : ℕ} (w : α → ℕ) (hw : ∀ a, 0<w a)
    (P : Fin r → α → ℕ) (dis : ∀ j l a, j ≠ l → P j a ≠ 0 → P l a=0)
    (pad : (Fin r → Fin (M+1)) → α → ℕ) (free : ∀ k j a, P j a≠0 → pad k a=0)
    (budget : ∀ k, s + (∑ j, (k j).val*mass w (P j)) + mass w (pad k) = N) :
    Nat.card {v : Level w s // avoids P v.val} * (M+1)^r ≤ Nat.card (Level w N) := by
  classical
  letI := finite_level hw N
  let f (z : {v : Level w s // avoids P v.val} × (Fin r → Fin (M+1))) : Level w N := by
    refine ⟨augment P pad z.1.val.val z.2,?_⟩
    have h := budget z.2
    change (∑ a, w a * (_ + _ + _)) = N
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    change mass w z.1.val.val + (∑ a, ∑ j, w a*((z.2 j).val*P j a)) + mass w (pad z.2) = N
    rw [z.1.val.property, Finset.sum_comm]
    convert h using 2
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp [mass,Finset.mul_sum,mul_left_comm]
  have hi : Function.Injective f := by
    rintro ⟨x,k⟩ ⟨y,l⟩ e
    obtain ⟨hk,he⟩ := recover P dis pad free x.property y.property (congrArg Subtype.val e)
    exact Prod.ext (Subtype.ext (Subtype.ext he)) hk
  have hle := Nat.card_le_card_of_injective f hi
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card (α := Fin _),Fintype.card_fin] using hle

/-- Two unused consecutive part sizes fill every residual mass of at least J². -/
private theorem pad_two {J x : ℕ} (hJ : 0<J) (hx : J*J≤x) :
    J*(x/J-x%J)+(J+1)*(x%J)=x := by
  have hd : J≤x/J := (Nat.le_div_iff_mul_le hJ).mpr hx
  have hr := Nat.mod_lt x hJ
  have hle := Nat.mul_le_mul_left J (show x%J≤x/J by omega)
  have hm := Nat.mod_add_div x J
  rw [Nat.mul_sub, Nat.add_mul, one_mul]
  omega

private theorem mass_single {α : Type*} [Fintype α] [DecidableEq α]
    (w : α→ℕ) (a : α) (k : ℕ) : mass w (Pi.single a k) = w a*k := by
  simp [mass,Pi.single_apply,mul_ite,Finset.sum_ite_eq']

/-- Explicit finite bound for disjoint forbidden multisets, with no padding
hypothesis. At M=floor(sqrt s), the injection supplies the power s^(-r/2)
once the partition counts at s and s+O(sqrt s) are compared. -/
theorem two_spare_sizes {α : Type*} [Fintype α] {r M s J : ℕ} (w : α→ℕ)
    (hw : ∀ a, 0<w a) (P : Fin r → α → ℕ)
    (dis : ∀ j l a, j≠l → P j a≠0 → P l a=0)
    (a₀ a₁ : α) (h₀ : w a₀=J) (h₁ : w a₁=J+1)
    (free₀ : ∀ j, P j a₀=0) (free₁ : ∀ j, P j a₁=0) :
    Nat.card {v : Level w s // avoids P v.val} * (M+1)^r ≤
      Nat.card (Level w (s + J*J + M*∑ j, mass w (P j))) := by
  classical
  let deficit (k : Fin r → Fin (M+1)) := ∑ j, (M-(k j).val)*mass w (P j)
  let X (k : Fin r → Fin (M+1)) := J*J+deficit k
  let pad (k : Fin r → Fin (M+1)) : α→ℕ :=
    Pi.single a₀ (X k/J-X k%J) + Pi.single a₁ (X k%J)
  apply count_bound w hw P dis pad
  · intro k j a ha
    have e₀ : a≠a₀ := by rintro rfl; exact ha (free₀ j)
    have e₁ : a≠a₁ := by rintro rfl; exact ha (free₁ j)
    simp [pad,Pi.single_eq_of_ne e₀,Pi.single_eq_of_ne e₁]
  · intro k
    have hmass : mass w (pad k) = X k := by
      change mass w (Pi.single a₀ _ + Pi.single a₁ _) = _
      have hadd (x y : α→ℕ) : mass w (x+y)=mass w x+mass w y := by
        simp [mass,Nat.mul_add,Finset.sum_add_distrib]
      rw [hadd,mass_single,mass_single,h₀,h₁]
      exact pad_two (h₀ ▸ hw a₀) (Nat.le_add_right _ _)
    have htotal : (∑ j, (k j).val*mass w (P j)) + deficit k = M*∑ j, mass w (P j) := by
      unfold deficit
      rw [← Finset.sum_add_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt_succ (k j).isLt)]
    rw [hmass]
    unfold X
    omega

end A002956.Packets
