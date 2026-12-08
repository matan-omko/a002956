import A002956.Blocks

namespace A002956.Balance
open Finset LiftedParts Packets
noncomputable section
variable {g q b r M n : ℕ}

def spanCost (g b r : ℕ) := r*((b+r+1)*g)

theorem packet_count (hg : 0<g) (hq : 1<q)
    (x : Fin r → Fin (g*q)) (inj : Function.Injective x)
    (val : ∀ j, (x j).val=b+2+j.val) (room : 2*(b+r+1)<q) (M : ℕ) :
    Nat.card {v : Level (@size (g*q) q) (q+b) // ∀ j, v.val (x j)<g} * (M+1)^r ≤
      partitions g (q+b+M*spanCost g b r) := by
  let P (j : Fin r) : Counts (g*q) := Pi.single (x j) g
  let i : Fin (g*q) := ⟨1,hq.trans_le (Nat.le_mul_of_pos_left _ hg)⟩
  let T := M*spanCost g b r
  let bill (k : Fin r → Fin (M+1)) := ∑ j, (k j).val*Packets.mass (size q) (P j)
  let pad (k : Fin r → Fin (M+1)) : Counts (g*q) := Pi.single i (T-bill k)
  have hit (j : Fin r) (a : Fin (g*q)) (h : P j a≠0) : a=x j := by
    apply Classical.byContradiction
    intro ne
    simp [P,Pi.single_eq_of_ne ne] at h
  have dis (j l : Fin r) (a : Fin (g*q)) (h : j≠l) (hh : P j a≠0) : P l a=0 :=
    Pi.single_eq_of_ne (by rw [hit j a hh]; exact inj.ne h) _
  have free (k : Fin r → Fin (M+1)) (j : Fin r) (a : Fin (g*q)) (hh : P j a≠0) :
      pad k a=0 := by
    have e : a≠i := by
      rw [hit j a hh]
      intro eq
      have ht := congrArg Fin.val eq
      rw [val] at ht
      change b+2+j.val=1 at ht; omega
    exact Pi.single_eq_of_ne e _
  have single (a : Fin (g*q)) (l : ℕ) :
      Packets.mass (size q) (Pi.single a l) = size q a*l := by
    simp [Packets.mass,Pi.single_apply,mul_ite,sum_ite_eq']
  have bound (k : Fin r → Fin (M+1)) : bill k ≤ T := by
    calc
      _ ≤ ∑ _j : Fin r, M*((b+r+1)*g) := by
        apply sum_le_sum
        intro j _
        have h : size q (x j) = b+2+j.val := by
          rw [size,val,Nat.mod_eq_of_lt (by omega),if_neg (by omega)]
        unfold P
        rw [single,h]
        exact Nat.mul_le_mul (Nat.le_of_lt_succ (k j).isLt) (Nat.mul_le_mul_right _ (by omega))
      _ = T := by simp [T,spanCost]; ring
  have budget (k : Fin r → Fin (M+1)) :
      q+b + (∑ j, (k j).val*Packets.mass (size q) (P j)) + Packets.mass (size q) (pad k) = q+b+T := by
    have si : size q i=1 := by simp [size,i,Nat.mod_eq_of_lt hq]
    change q+b+bill k+Packets.mass (size q) (Pi.single i (T-bill k))=_
    rw [single,si,one_mul,add_assoc,Nat.add_sub_of_le (bound k)]
  letI := finite_level (fun a : Fin (g*q) => (size_bounds (by omega : 0<q) a).1) (q+b)
  let f (v : {v : Level (@size (g*q) q) (q+b) // ∀ j, v.val (x j)<g}) :
      {v : Level (@size (g*q) q) (q+b) // avoids P v.val} :=
    ⟨v.val,fun j => ⟨x j,by simpa [P] using v.property j⟩⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext
    (congrArg (fun z : {v : Level (@size (g*q) q) (q+b) // avoids P v.val} => z.val) h)
  apply (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective f hi)).trans
  apply (Packets.count_bound _ (fun a => (size_bounds (by omega : 0<q) a).1)
    P dis pad free budget).trans
  exact level_le_partitions (by omega) rfl (by omega)

theorem make_pairs (hg : 2≤g) (room : 2*(b+r+1)<q) :
    ∃ p : Pairs g q b r, ∀ j, (p.x j).val=b+2+j.val := by
  have h := Nat.mul_le_mul_right q hg
  let x (j : Fin r) : Fin (g*q) := ⟨b+2+j.val,by omega⟩
  let y (j : Fin r) : Fin (g*q) := ⟨b+2+j.val+q,by omega⟩
  have xi : Function.Injective x := by
    intro i j e
    have := congrArg Fin.val e; dsimp [x] at this; exact Fin.ext (by omega)
  have yi : Function.Injective y := by
    intro i j e
    have := congrArg Fin.val e; dsimp [y] at this; exact Fin.ext (by omega)
  have sep (i j : Fin r) : x i≠y j := by
    intro e
    have := congrArg Fin.val e; dsimp [x,y] at this; omega
  have rx (j : Fin r) : rep q (x j).val = ((b+2+j.val:ℕ):ℤ) := by
    rw [rep_eq_centered,show (x j).val=b+2+j.val from rfl,Nat.mod_eq_of_lt (by omega),
      if_neg (by omega),sub_zero]
  refine ⟨⟨x,y,xi,yi,sep,fun _ => rfl,fun j => by rw [rx]; omega,?_⟩,fun _ => rfl⟩
  intro j
  rw [rep_eq_centered,rep_eq_centered]
  simp only [y,x,Nat.add_mod_right]

theorem balance_bound (hg : 0<g) (room : 2*(b+r+1)<q) (M : ℕ) :
    |(localCount g b q:ℝ)-(freeCount g b q:ℝ)/g| *((M:ℝ)+1)^r ≤
      (Nat.card (Ledger g b):ℝ)*partitionPart g (q+b+M*spanCost g b r) := by
  have hq : 0<q := by omega
  by_cases h : 2≤g
  · obtain ⟨p,hx⟩ := make_pairs h room
    let D := {v : Level (@size (g*q) q) (q+b) // ∀ j, v.val (p.x j)<g}
    letI := finite_level (fun a : Fin (g*q) => (size_bounds hq a).1) (q+b)
    let f (v : p.Partial) : Ledger g b × D :=
      ((encode hg hq v.val).1,⟨(encode hg hq v.val).2,by
        intro j
        have small : v.val.val (p.x j)<g :=
          lt_of_not_ge (fun e => v.property ⟨j,e.trans (Nat.le_add_right _ _)⟩)
        change positive q v.val.val (p.x j)<g
        simpa [positive,show 0<rep q (p.x j).val by have := p.high j; omega] using small⟩)
    have hi : Function.Injective f := by
      intro v w e
      exact Subtype.ext (encode_inj hg hq (congrArg (fun z : Ledger g b × D => (z.1,z.2.val)) e))
    have hc := Nat.card_le_card_of_injective f hi
    rw [Nat.card_prod] at hc
    have hh := Nat.mul_le_mul_right ((M+1)^r) hc
    rw [mul_assoc] at hh
    have hfin := hh.trans (Nat.mul_le_mul_left _ (packet_count hg (by omega) _ p.xinj hx room M))
    apply (mul_le_mul_of_nonneg_right (p.discrepancy hg (by omega)) (by positivity : (0:ℝ)≤((M:ℝ)+1)^r)).trans
    unfold partitionPart
    exact_mod_cast hfin
  · have eg : g=1 := by omega
    subst g
    have e : localCount 1 b q=freeCount 1 b q := by
      rw [local_card _ (by omega : b<q)]
      exact Nat.card_congr (show {v : Pool 1 b q // 1*q ∣ weight v.val} ≃ Pool 1 b q from
        ⟨Subtype.val,fun v => ⟨v,dvd_trans (show 1*q∣q by simp) (quotient_dvd v)⟩,fun _ => rfl,fun _ => rfl⟩)
    rw [e,Nat.cast_one,div_one,sub_self,abs_zero,zero_mul]
    unfold partitionPart; positivity

end
end A002956.Balance
