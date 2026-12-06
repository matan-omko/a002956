import A002956.CoefficientRun

namespace A002956.Transfer

/-- Bit index m*g+d is the pair with mass m and residue -d. -/
def readBits (g X m d : ℕ) : Bool := X.testBit (m*g+d%g)

/-- Repeated mask with the k low bits selected in each g-bit row. -/
def stripes (g k : ℕ) : ℕ → ℕ
  | 0 => 2^k-1
  | b+1 => (2^k-1) ||| (stripes g k b <<< g)

/-- Independently rotate each row so that entry d reads the previous d+c. -/
def turnBits (g b c X : ℕ) : ℕ :=
  let t := c%g
  let mask := stripes g (g-t) b
  ((X >>> t) &&& mask) ||| ((X <<< (g-t)) &&& (mask ^^^ (2^((b+1)*g)-1)))

def pushBits (g b w c X : ℕ) : ℕ := X ||| (turnBits g b c X >>> (w*g))

def stepBits (g b j c X : ℕ) : ℕ :=
  X ||| ((turnBits g b c X <<< (j*g)) &&& (2^((b+1)*g)-1))

def forceNat {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | k+1 => f (k+1)

def runBits (g b : ℕ) (score : ℕ → ℕ) : List (Fin b × Fin g) → ℕ → List ℤ
  | [], X => [(score X:ℤ)]
  | i::L, X =>
    if 0<b ∧ fullBool g b (readBits g X) = true then [] else
    (chain (i.1.val+1) (fun k =>
      forceNat (runBits g b score L) ((stepBits g b (i.1.val+1) i.2.val)^[k] X)) (b/(i.1.val+1))).1


theorem stripes_correct {g k b m d : ℕ} (hk : k ≤ g) (hm : m ≤ b) (hd : d < g) :
    (stripes g k b).testBit (m*g+d) = decide (d < k) := by
  induction b generalizing m with
  | zero =>
    have he : m = 0 := by omega
    simp [he,stripes]
  | succ b ih =>
    cases m with
    | zero => simp [stripes,show ¬d≥g by omega]
    | succ m =>
      have h1 : ¬((m+1)*g+d < k) := by rw [Nat.succ_mul]; omega
      have h2 : (m+1)*g+d ≥ g := by rw [Nat.succ_mul]; omega
      have h3 : (m+1)*g+d-g = m*g+d := by rw [Nat.succ_mul]; omega
      simp only [stripes,Nat.testBit_or,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,
        decide_eq_false h1,decide_eq_true h2,h3,Bool.true_and,Bool.false_or]
      exact ih (by omega)

theorem bitIndex_lt {g b m d : ℕ} (hm : m ≤ b) (hd : d < g) :
    m*g+d < (b+1)*g := by
  have h := Nat.mul_le_mul_right g hm
  rw [Nat.succ_mul]
  omega

theorem turnBits_correct {g b : ℕ} [NeZero g] (c X m d : ℕ) (hm : m ≤ b) :
    readBits g (turnBits g b c X) m d = readBits g X m (d+c) := by
  have hg := NeZero.pos g
  have hd := Nat.mod_lt d hg
  have hc := Nat.mod_lt c hg
  have ha := bitIndex_lt hm hd
  simp only [readBits,turnBits,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true ha,
    stripes_correct (Nat.sub_le _ _) hm hd]
  rw [Nat.add_mod d c g]
  by_cases ht : d%g < g-c%g
  · rw [Nat.mod_eq_of_lt (by omega : d%g+c%g<g),show c%g+(m*g+d%g)=m*g+(d%g+c%g) by omega]
    simp [ht]
  · have ho : (d%g+c%g)%g = d%g+c%g-g := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [ho,show m*g+d%g-(g-c%g)=m*g+(d%g+c%g-g) by omega]
    simp [ht,show m*g+d%g≥g-c%g by omega]

theorem pushBits_correct {g b : ℕ} [NeZero g] (w c X m d : ℕ) (hm : m+w ≤ b) :
    readBits g (pushBits g b w c X) m d =
      (readBits g X m d || readBits g X (m+w) (d+c)) := by
  rw [← turnBits_correct c X (m+w) d hm]
  simp only [readBits,pushBits,Nat.testBit_or,Nat.testBit_shiftRight,
    show w*g+(m*g+d%g)=(m+w)*g+d%g by rw [Nat.add_mul]; omega]

theorem stepBits_correct {g : ℕ} [NeZero g] (b j c X : ℕ) :
    readBits g (stepBits g b j c X) = stepBool g b j c (readBits g X) := by
  funext m d
  have hg := NeZero.pos g
  have hd := Nat.mod_lt d hg
  have hi : (m*g+d%g < (b+1)*g) ↔ m ≤ b := by
    refine ⟨fun h => ?_,fun h => bitIndex_lt h hd⟩
    by_contra! hs
    have : (b+1)*g ≤ m*g := Nat.mul_le_mul_right g hs
    omega
  have hj : (m*g+d%g ≥ j*g) ↔ j ≤ m := by
    refine ⟨fun h => ?_,fun h => (Nat.mul_le_mul_right g h).trans (Nat.le_add_right _ _)⟩
    by_cases hs : j ≤ m
    · exact hs
    have hw := bitIndex_lt (le_refl m) hd
    have : (m+1)*g ≤ j*g := Nat.mul_le_mul_right g (by omega)
    omega
  simp only [readBits,stepBits,stepBool,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one,hi,hj]
  by_cases hm : m ≤ b
  · by_cases h : j ≤ m
    · have he := turnBits_correct (g:=g) (b:=b) c X (m-j) d (by omega)
      unfold readBits at he
      have hw : m*g+d%g-j*g=(m-j)*g+d%g := by
        have := Nat.mul_le_mul_right g h
        rw [Nat.sub_mul]; omega
      simp [hm,h,hw,he]
    · simp [h]
  · simp [hm]

theorem initialBits_correct (g : ℕ) [NeZero g] : readBits g 1 = initialBool g := by
  funext m d
  apply Bool.eq_iff_iff.mpr
  simp [readBits,initialBool,Nat.testBit_one_eq_true_iff_self_eq_zero,NeZero.ne g]

end A002956.Transfer
