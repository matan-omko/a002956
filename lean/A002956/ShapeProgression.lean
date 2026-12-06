import A002956.ShapeShort

namespace A002956.Shape
open Finset
noncomputable section

theorem population {s h p L B d J Z : ℕ} (hb : 0<B) 
    (hd : 64*(h*p)*(2*L+1) ≤ B*s) (room : B*J*d ≤ Z) (wide : Z≤2*L+1) :
    32*(h*J*((2*L/Z+1)*(p*d))) ≤ s := by
  have he : (2*L/Z+1)*Z ≤ 2*(2*L+1) := by
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (2*L) Z
    omega
  apply Nat.le_of_mul_le_mul_left _ hb
  calc
    _ = 32*(h*p)*((2*L/Z+1)*(B*J*d)) := by ring
    _ ≤ 32*(h*p)*((2*L/Z+1)*Z) := by gcongr
    _ ≤ 32*(h*p)*(2*(2*L+1)) := Nat.mul_le_mul_left _ he
    _ = 64*(h*p)*(2*L+1) := by ring
    _ ≤ _ := hd

/-- Complete two-scale horizontal argument. The second bin width is
B*J*d, so the points chosen there already have equal residues modulo d.
The case of too few horizontal levels uses homogeneous groups instead. -/
theorem horizontal (α G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    Horizontal α G := by
  classical
  intro w t Y L h B J M b nz hb hj hp density big size length bj
  by_cases small : 2*L+1<B
  · exact short_run b nz hb hp big size bj small
  have hM : 0<M := (show 0<100*B^3*J by positivity).trans_le big
  have y1 : 0<B*M := Nat.mul_pos hb hM
  have ym : M≤B*M := Nat.le_mul_of_pos_left _ hb
  have sb : 10*(B*M) ≤ Y.card := by simpa only [mul_assoc] using size
  have seed : h*((2*L/B+1)*Fintype.card G)+B*(2*M)<Y.card := by
    have h0 := population (d:=1) (J:=1) (Z:=B) hb density (by simp) (by omega)
    simp only [mul_one] at h0
    linarith
  obtain ⟨A,ha,ca,u,z,d,hd,ds,p⟩ := first_run b hb hM seed
  have hb2 := ds.trans (Nat.le_self_pow (by decide : 2≠0) B)
  by_cases done : 10*Fintype.card G*(L+1)<M
  · exact ⟨A,ha,by omega,u,z,d,M,hd,hb2,done,p⟩
  let Z := B*J*d
  have hz : 0<Z := by unfold Z; positivity
  have hmz : 100*B*Z ≤ M := by
    apply le_trans _ big
    unfold Z
    calc
      _ ≤ 100*B*(B*J*B) := by gcongr
      _ = _ := by ring
  have hw : Z ≤ 2*L+1 := by
    apply le_of_not_gt
    intro hz'
    have hx : 10*Fintype.card G*(L+1) ≤ 10*B*Z := by gcongr; omega
    have h' : 0<B*Z := Nat.mul_pos hb hz
    linarith
  have room : Z ≤ d*(M+1) := by
    have h1 : Z ≤ 100*B*Z := Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : M+1≤d*(M+1) := Nat.le_mul_of_pos_left _ hd
    omega
  have enlarged : h*J*((2*L/Z+1)*(Fintype.card G*d)) + A.card + 2*M < Y.card := by
    have h0 := population hb density (le_refl (B*J*d)) hw
    change 32*(h*J*((2*L/Z+1)*(Fintype.card G*d))) ≤ Y.card at h0
    omega
  obtain ⟨C,hc,cs,v,a,l,r,span⟩ := enlarge b hd hz hj p ha room M enlarged
  refine ⟨C,hc,by omega,v,a,d,l,hd,hb2,?_,r⟩
  apply Nat.lt_of_mul_lt_mul_left
  calc
    d*(10*Fintype.card G*(L+1)) ≤ B*(10*B*(L+1)) := by gcongr
    _ = 10*B^2*(L+1) := by ring
    _ < M*J := length
    _ ≤ _ := le_trans (Nat.le_add_left _ _) span

end
end A002956.Shape
