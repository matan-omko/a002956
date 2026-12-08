import A002956.IndividualJet

/-! Rescale the inverse square root variable by λ or 1/λ, where λ=c√g.
Both substitutions give polynomials, at each Taylor degree, in a single
transcendental parameter.  At zero the surviving germ is either the Watson
polynomial or a single exponential. -/
namespace A002956.Power.Specialize
open Filter Topology Finset Elementary
noncomputable section

def lam (g : ℕ) := H g * Real.sqrt 24
def shift (g s : ℕ) := (24*(s:ℝ)-g)/24
def Y (g s : ℕ) (l r x : ℝ) := 1 + shift g s * l * r * x^2

def model (g d s : ℕ) (l r x : ℝ) :=
  ((Y g s l r x)⁻¹)^B g *
    Real.exp (l * shift g s * x * (Real.sqrt (Y g s l r x) + 1)⁻¹) *
    ∑ h ∈ range (d+1), Watson.coefficient g h * (r*x*(Real.sqrt (Y g s l r x))⁻¹)^h

theorem lam_pos {g : ℕ} (hg : 0<g) : 0 < lam g := by unfold lam H; positivity

theorem watson_rat (t : ℝ) (g h : ℕ) :
    Rel t (Watson.coefficient g h) (Watson.coefficient g h) := by
  rw [Watson.coefficient_formula,term]
  have hh : (Rat.cast (∏ i ∈ range h, (((g:ℚ)+2)^2 - (2*((i:ℚ)+1)-1)^2)) : ℝ) =
      ∏ i ∈ range h, (((g:ℝ)+2)^2 - (2*((i:ℝ)+1)-1)^2) := by
    rw [Rat.cast_prod]
    apply prod_congr rfl
    intro i _
    push_cast
    rfl
  rw [←hh]
  apply Rel.mul _ (Rel.rat t _)
  simpa using Rel.rat t ((-1:ℚ)^h / (Nat.factorial h * (8*1)^h))

theorem model_jet {t l r l' r' : ℝ} (hl : Rel t l l') (hr : Rel t r r')
    (g d s n : ℕ) : Jet t n (model g d s l r) (model g d s l' r') := by
  have hs : Rel t (shift g s) (shift g s) := by
    simpa [shift] using Rel.rat t ((24*(s:ℚ)-g)/24)
  have hb : Rel t (B g) (B g) := by
    simpa [B,colorOrder] using Rel.rat t (((g:ℚ)-1)/4+1)
  have hx := Jet.var t n
  have hi := Jet.const n (Rel.one t)
  have hy : Jet t n (Y g s l r) (Y g s l' r') :=
    hi.add ((Jet.const n ((hs.mul hl).mul hr)).mul (hx.pow 2))
  have hz := hy.sqrt (by simp [Y]) (by simp [Y])
  have hw := (hz.add hi).inv (by norm_num [Y]) (by norm_num [Y])
    (by simpa [Y] using Rel.rat t ((1+1)⁻¹))
  have hu := hz.inv (by simp [Y]) (by simp [Y]) (by simp [Y,Rel.one])
  have hv := (hy.inv (by simp [Y]) (by simp [Y]) (by simp [Y,Rel.one])).rpow
    (by simp [Y]) (by simp [Y]) hb
  have he := (((Jet.const n (hl.mul hs)).mul hx).mul hw).exp (by simp) (by simp)
  have ha := ((Jet.const n hr).mul hx).mul hu
  apply (hv.mul he).mul
  apply Jet.sum
  intro j
  exact (Jet.const n (watson_rat t g j)).mul (ha.pow j)

theorem model_low (g d s : ℕ) :
    model g d s 0 1 = fun x => ∑ h ∈ range (d+1), Watson.coefficient g h * x^h := by
  funext x
  simp [model,Y]

theorem model_high (g d s : ℕ) :
    model g d s 1 0 = fun x => Real.exp (((24*(s:ℝ)-g)/48)*x) := by
  funext x
  simp [model,Y,sum_range_succ',Watson.coefficient_zero]
  unfold shift
  ring

theorem scale_model {g : ℕ} (hg : 0<g) (d s : ℕ) {u : ℝ} (hu : 0<u) :
    (fun x => shape g d s x) =ᶠ[𝓝 0]
      fun x => Leading.amplitude g * model g d s (lam g*u) (u/lam g) (u⁻¹*x) := by
  have hl := lam_pos hg
  have hr : ContinuousAt (R g s) 0 := by unfold R; fun_prop
  filter_upwards [hr.eventually (lt_mem_nhds (by norm_num [R] : 0<R g s 0))] with x hx
  let y := Y g s (lam g*u) (u/lam g) (u⁻¹*x)
  have hR : R g s x = 24*y := by
    unfold y Y R shift
    field_simp
    ring
  have hy : 0<y := by change 0<R g s x at hx; linarith
  have hS : Real.sqrt (R g s x) = Real.sqrt 24 * Real.sqrt y := by
    rw [hR,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 24)]
  have hB : (1/R g s x)^B g = (1/24:ℝ)^B g * (y⁻¹)^B g := by
    rw [hR,show (1:ℝ)/(24*y)=1/24*y⁻¹ by ring,Real.mul_rpow (by norm_num) (by positivity)]
  have hG : gap g s x = lam g*u * shift g s * (u⁻¹*x) * (Real.sqrt y+1)⁻¹ := by
    rw [gap,hS,lam,shift,←mul_add_one]
    field_simp
    ring_nf
    norm_num [Real.sq_sqrt]
    ring
  have hA : x/(H g * Real.sqrt (R g s x)) = u/lam g * (u⁻¹*x)*(Real.sqrt y)⁻¹ := by
    rw [hS,lam]
    have hh : 0 < H g := by unfold H; positivity
    field_simp
    ring
  simp only [shape,hB,hG,hA,Leading.amplitude,model]
  dsimp only [y]
  ring

end
end A002956.Power.Specialize
