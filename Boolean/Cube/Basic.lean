import Mathlib.Analysis.RCLike.Basic

/-!
# The Boolean cube and Walsh characters

Basic objects for Fourier analysis on the uniform Boolean cube `Ω ι = ι → Bool`: the sign
encoding `sgn`, the Walsh characters `χ S`, the uniform average `avg`, the inner product `ip`
(notation `⟪f, g⟫`) and the norm `l2norm`.
-/

namespace Boolean.Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable section

/-- The discrete Boolean cube `{0,1}^ι`, represented as Boolean-valued functions on an index
type `ι`. -/
abbrev Ω (ι : Type*) := ι → Bool

/-- The sign encoding `sgn : Bool → ℝ` mapping `false ↦ +1` and `true ↦ -1`.
This is the standard encoding for Fourier analysis on the Boolean cube. -/
@[simp] def sgn : Bool → ℝ := fun b => if b then (-1 : ℝ) else (1 : ℝ)
@[simp] lemma sgn_true  : sgn true  = (-1 : ℝ) := rfl
@[simp] lemma sgn_false : sgn false = (1 : ℝ)  := rfl

/-- The Walsh character `χ_S : Ω ι → ℝ` defined by `χ_S(x) = ∏_{i ∈ S} sgn(x_i)`.
These form an orthonormal basis for functions on the Boolean cube. -/
def χ (S : Finset ι) (x : Ω ι) : ℝ :=
  ∏ i ∈ S, sgn (x i)

/-- Uniform average (expectation) over the Boolean cube:
`avg f = (1/|Ω|) ∑_x f(x) = 𝔼_{x ~ Unif(Ω)} [f(x)]`. -/
def avg (f : Ω ι → ℝ) : ℝ :=
  (1 : ℝ) / (Fintype.card (Ω ι)) * ∑ x : Ω ι, f x

lemma avg_linear (a : ℝ) (f g : Ω ι → ℝ) :
  avg (fun x => a * f x + g x) = a * avg f + avg g := by
  simp only [avg]
  rw [Finset.sum_add_distrib]
  conv_lhs => arg 2; rw [← Finset.mul_sum]
  ring

lemma avg_le_avg {f g : Ω ι → ℝ} (h : ∀ x, f x ≤ g x) :
  avg f ≤ avg g := by
  simp only [avg]
  apply mul_le_mul_of_nonneg_left
  · exact Finset.sum_le_sum (fun x _ => h x)
  · positivity

/-- The inner product on functions `Ω ι → ℝ` defined by `⟪f, g⟫ = 𝔼[f · g]`. -/
def ip (f g : Ω ι → ℝ) : ℝ := avg (fun x => f x * g x)

notation "⟪" f ", " g "⟫" => ip f g

/-- The L² norm induced by `ip`: `‖f‖₂ = √⟪f, f⟫`. -/
def l2norm (f : Ω ι → ℝ) : ℝ := Real.sqrt (ip f f)

end

end Boolean.Cube
