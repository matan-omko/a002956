import A002956.DeepProfileOrder
import A002956.CoefficientPacked
import A002956.LargePairLedgerFast

/-! # Packed evaluation of an entire shift polynomial

Carry the sum of absolute coefficient bounds through the tree. Evaluating at
a sufficiently large integer base then certifies the entire polynomial up
to trailing zeroes. All computations are checked by kernel reduction. -/
namespace A002956.Transfer.Radix
open DeepProfile ProfileRow
def base : ℤ := 2^72

def code : List ℤ → ℤ
  | [] => 0
  | x::xs => x + base * code xs

def size : List ℤ → ℕ
  | [] => 0
  | x::xs => x.natAbs + size xs

private theorem size_sum (p q : List ℤ) : size (sumPoly p q) ≤ size p + size q := by
  induction p generalizing q with
  | nil => simp [sumPoly,size]
  | cons x p ih =>
    cases q with
    | nil => simp [sumPoly,size]
    | cons y q =>
      simp only [sumPoly,size]
      have := Int.natAbs_add_le x y
      have := ih q
      omega

private theorem code_sum (p q : List ℤ) : code (sumPoly p q) = code p + code q := by
  induction p generalizing q with
  | nil => simp [sumPoly,code]
  | cons x p ih =>
    cases q with
    | nil => simp [sumPoly,code]
    | cons y q => rw [sumPoly,code,ih,code,code]; ring

private theorem shift (p : List ℤ) (d : ℕ) :
    code (shiftPoly d p) = base^d * code p ∧ size (shiftPoly d p) = size p := by
  unfold shiftPoly
  induction d with
  | zero => simp
  | succ d ih => simp [List.replicate_succ,code,size,ih.1,ih.2,pow_succ',mul_assoc]

private theorem negative (p : List ℤ) :
    code (p.map Neg.neg) = -code p ∧ size (p.map Neg.neg) = size p := by
  induction p with
  | nil => simp [code,size]
  | cons x p ih => simp [code,size,ih.1,ih.2,add_comm]

abbrev Pair := ℤ × ℕ
def Represents (w : Pair) (p : List ℤ) : Prop := code p = w.1 ∧ size p ≤ w.2

def fuse (j : ℕ) (p : ℕ → Pair) : ℕ → Pair × Pair
  | 0 => let c := p 0; (c,c)
  | a+1 =>
    let prev := fuse j p a
    let c := p (a+1)
    ((prev.1.1 + base^((a+1)*j)*(c.1-prev.2.1),prev.1.2+c.2+prev.2.2),c)

theorem fuse_correct (j : ℕ) {p : ℕ → Pair} {q : ℕ → List ℤ}
    (h : ∀ k, Represents (p k) (q k)) (k : ℕ) :
    Represents (fuse j p k).1 (chain j q k).1 ∧ (fuse j p k).2 = p k := by
  induction k with
  | zero => exact ⟨h 0,rfl⟩
  | succ k ih =>
    rw [fuse,chain_spec]
    simp only [ih.2]
    have hi := ih.1
    rw [chain_spec] at hi
    simp only [Represents] at hi
    rw [combine]
    refine ⟨⟨?_, ?_⟩,True.intro⟩
    · rw [code_sum,(shift _ _).1,polyDiff,code_sum,(negative _).1,hi.1,
        (h _).1,(h _).1,sub_eq_add_neg]
    · apply (size_sum _ _).trans
      rw [(shift _ _).2,polyDiff]
      have hu := size_sum (q (k+1)) ((q k).map Neg.neg)
      rw [(negative _).2] at hu
      have := (h k).2
      have := (h (k+1)).2
      omega

def fast (g b : ℕ) (score : ℕ → ℕ) : List (Fin b × Fin g) → ℕ → Pair
  | [], X => (score X,score X)
  | i::L, X =>
    if 0<b ∧ fullBool g b (readBits g X) = true then (0,0) else
    (fuse (i.1.val+1) (fun k =>
      forceNat (fast g b score L) ((stepBits g b (i.1.val+1) i.2.val)^[k] X)) (b/(i.1.val+1))).1

theorem fast_correct (g b : ℕ) (score : ℕ → ℕ) (L : List (Fin b × Fin g)) (X : ℕ) :
    Represents (fast g b score L X) (runBits g b score L X) := by
  induction L generalizing X with
  | nil => simp [fast,runBits,Represents,code,size]
  | cons i L ih =>
    rw [fast,runBits]
    split
    · exact ⟨rfl,le_rfl⟩
    · simp only [force_eq]
      exact (fuse_correct _ (fun _ => ih _) _).1

private theorem zeroes (p : List ℤ) (hc : code p = 0) (hs : (size p:ℤ) < base)
    (s : ℤ) (j : ℕ) : DeepNewton.coeff (descending s p) j = 0 := by
  induction p generalizing s with
  | nil => simp [descending,DeepNewton.coeff]
  | cons x p ih =>
    rw [code] at hc
    rw [size] at hs
    have hx : x=0 := by
      have ht : base ∣ x := ⟨-code p,by linarith⟩
      by_contra h
      have hn := Int.le_of_dvd (abs_pos.mpr h) (show base ∣ |x| by simpa using ht)
      rw [←Int.natCast_natAbs] at hn
      omega
    rw [hx,zero_add] at hc
    rw [descending,DeepNewton.coeff_cons,ih ((mul_eq_zero.mp hc).resolve_left (by decide)) (by omega)]
    simp [hx]

private theorem subtract (p q : List ℤ) (s : ℤ) (j : ℕ) :
    DeepNewton.coeff (descending s (sumPoly p q)) j =
      DeepNewton.coeff (descending s p) j + DeepNewton.coeff (descending s q) j := by
  induction p generalizing q s with
  | nil => simp [sumPoly,descending,DeepNewton.coeff]
  | cons x p ih =>
    cases q with
    | nil => simp [sumPoly,descending,DeepNewton.coeff]
    | cons y q =>
      simp only [sumPoly,descending,DeepNewton.coeff_cons,ih,Int.cast_add]
      ring

private theorem opp (p : List ℤ) (s : ℤ) (j : ℕ) :
    DeepNewton.coeff (descending s (p.map Neg.neg)) j =
      -DeepNewton.coeff (descending s p) j := by
  induction p generalizing s with
  | nil => simp [descending,DeepNewton.coeff]
  | cons x p ih =>
    simp only [List.map_cons,descending,DeepNewton.coeff_cons,ih,Int.cast_neg]
    ring

def pack (g b : ℕ) := fast g b (ledgerFast g b) ((List.finRange b).product (List.finRange g)) 1

theorem certify {g b : ℕ} [NeZero g] (q : List ℤ)
    (h : (pack g b).1 = code q ∧ ((pack g b).2:ℤ) + size q < base) (j : ℕ) :
    DeepNewton.coeff (stencil g b) j = DeepNewton.coeff (descending b q) j := by
  rw [stencil,Transfer.fast_correct,←show ledgerFast g b = ledgerBits g b from funext ledgerFast_eq_bits]
  have hp : Represents (pack g b) (packedPoly g b (ledgerFast g b)) :=
    fast_correct _ _ _ _ _
  let p := packedPoly g b (ledgerFast g b)
  have hc : code (sumPoly p (q.map Neg.neg)) = 0 := by
    rw [code_sum,(negative _).1, show code p = code q from hp.1.trans h.1,add_neg_cancel]
  have hs := size_sum p (q.map Neg.neg)
  rw [(negative _).2] at hs
  have hz := zeroes _ hc (by have := hp.2; unfold p at *; omega) b j
  rw [subtract,opp,←sub_eq_add_neg,sub_eq_zero] at hz
  exact hz

end A002956.Transfer.Radix
