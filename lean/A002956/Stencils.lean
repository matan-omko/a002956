import A002956.Asymptotic
namespace A002956.Newton

abbrev Coeffs := List ℚ

def plus : Coeffs → Coeffs → Coeffs
  | [], y => y
  | x, [] => x
  | a::x, b::y => (a+b)::plus x y

def times (a : ℚ) (v : Coeffs) : Coeffs := v.map (a*·)

noncomputable def eval (f : ℕ → ℝ) (n : ℕ) : Coeffs → ℝ
  | [] => 0
  | a::v => (a:ℝ)*f n + eval f (n+1) v

theorem eval_plus (f : ℕ → ℝ) (n : ℕ) (a b : Coeffs) :
    eval f n (plus a b) = eval f n a + eval f n b := by
  induction a generalizing b n with
  | nil => simp [plus,eval]
  | cons a xs ih =>
    cases b with
    | nil => simp [plus,eval]
    | cons b ys => simp only [plus, eval, Rat.cast_add, ih]; ring

theorem eval_times (f : ℕ → ℝ) (n : ℕ) (a : ℚ) (v : Coeffs) :
    eval f n (times a v) = (a:ℝ) * eval f n v := by
  induction v generalizing n with
  | nil => simp [times,eval]
  | cons b v ih =>
    change ((a*b:ℚ):ℝ)*f n + eval f (n+1) (times a v) = _
    rw [ih]; simp only [Rat.cast_mul, eval]; ring

def basis : ℕ → Coeffs
  | 0 => [1]
  | t+1 => 0 :: basis t

theorem eval_basis (f : ℕ → ℝ) (n t : ℕ) : eval f n (basis t) = f (n+t) := by
  induction t generalizing n with
  | zero => simp [basis,eval]
  | succ t ih => simp [basis,eval,ih]; congr 1; omega

def diffForm : ℕ → ℕ → Coeffs
  | 0, t => basis t
  | j+1, t => plus (diffForm j (t+1)) (times (-1) (diffForm j t))

theorem eval_diff (f : ℕ → ℝ) (n j t : ℕ) :
    eval f n (diffForm j t) = delta f j (n+t) := by
  induction j generalizing t with
  | zero => exact eval_basis _ _ _
  | succ j ih => simp [diffForm, eval_plus, eval_times, ih, delta, Nat.add_assoc, sub_eq_add_neg]

abbrev Term := ℚ × ℕ × ℕ

def compile : List Term → Coeffs
  | [] => []
  | (c,j,t)::xs => plus (times c (diffForm j t)) (compile xs)

theorem eval_compile (f : ℕ → ℝ) (n : ℕ) (xs : List Term) :
    eval f n (compile xs) = (xs.map fun (c,j,t) => (c:ℝ)*delta f j (n+t)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => obtain ⟨c,j,t⟩ := x; simp [compile,eval_plus,eval_times,eval_diff,ih]

end A002956.Newton
