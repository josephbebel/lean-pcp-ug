import Gaussian.Borell.Common
import Gaussian.Borell.J.NoiseStability
import Gaussian.Calculus.Gradient.Basic
import Gaussian.Measure.Basic
import Gaussian.Measure.Variance

/-!
# Hypothesis bundles for the one-function argument of Section 6

Structures collecting the standing assumptions of Section 6 ("Optimal dependence on `ρ`") of
Mossel–Neeman, *Robust optimality of Gaussian noise stability*: a `C³` function on `ℝⁿ` whose
first three derivatives grow at most polynomially, with values in `[0,1]` (or in `[ε, 1-ε]`) and
Gaussian mean `1/2`, together with the parameters `ρ`, `δ`, `r` of the argument
(`Section6Context`).
-/

namespace Gaussian.RobustBorell

open _root_.MeasureTheory

variable {n : ℕ}

/-- The first partial derivatives of `f` grow at most polynomially:
`|∂ᵢ f(y)| ≤ C (1 + ‖y‖^m)` for some `C > 0`, `m ≥ 0`. -/
def Section6GradGrowth (n : ℕ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
    ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m)

/-- The second partial derivatives of `f` grow at most polynomially:
`|∂ⱼ ∂ᵢ f(y)| ≤ C (1 + ‖y‖^m)` for some `C > 0`, `m ≥ 0`. -/
def Section6HessGrowth (n : ℕ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
    ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖ ^ m)

/-- The third partial derivatives of `f` grow at most polynomially:
`|∂ₖ ∂ⱼ ∂ᵢ f(y)| ≤ C (1 + ‖y‖^m)` for some `C > 0`, `m ≥ 0`. -/
def Section6ThirdGrowth (n : ℕ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
    ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤
      C * (1 + ‖y‖ ^ m)

/-- A measurable `C³` function on `ℝⁿ` whose first, second and third partial derivatives grow at
most polynomially. -/
structure SmoothGrowth3Input (n : ℕ) where
  f : (Fin n → ℝ) → ℝ
  measurable : Measurable f
  smooth : ContDiff ℝ 3 f
  gradGrowth : Section6GradGrowth n f
  hessGrowth : Section6HessGrowth n f
  thirdGrowth : Section6ThirdGrowth n f

/-- A `SmoothGrowth3Input` with values in `[0,1]`. -/
structure BoundedSmoothGrowth3Input (n : ℕ) extends SmoothGrowth3Input n where
  range01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1

/-- A `BoundedSmoothGrowth3Input` with Gaussian mean `1/2`. -/
structure BoundedMeanHalfInput (n : ℕ) extends BoundedSmoothGrowth3Input n where
  mean_half : gaussianMean n f = 1 / 2

/-- A uniform margin `ε ∈ (0, 1/2]` with `ε ≤ F.f ≤ 1 - ε` everywhere. -/
structure Section6UniformInterior {n : ℕ} (F : BoundedSmoothGrowth3Input n) where
  ε : ℝ
  pos : 0 < ε
  le_half : ε ≤ 1 / 2
  uniform : ∀ x, ε ≤ F.f x ∧ F.f x ≤ 1 - ε

/--
The standing assumptions of the one-function argument of Section 6 of Mossel–Neeman: a smooth
`[0,1]`-valued `f` of mean `1/2` with a uniform interior margin and positive variance, a
correlation `ρ ∈ (0,1)` at which the noise stability of `f` is within `δ > 0` of Borell's optimum
`J(1/2, 1/2; ρ)`, an exponent `r ∈ (0,1)` with `β = r/(1-r) ≤ 1/6` and `6 β k_t² ≤ 1` for all
`t ∈ (0,1)`, and the condition that the expected gradient of `v_t f` is nonzero for every
`t ∈ (0,1)`.

Since `k_t t = (e^{2t} - 1)^{-1/2}` tends to `∞` as `t → 0`, the field `hβL` cannot hold for any
`r > 0`, so this structure has no instances.
-/
structure Section6Context (n : ℕ) where
  F : BoundedMeanHalfInput n
  interior : Section6UniformInterior F.toBoundedSmoothGrowth3Input
  ρ : ℝ
  hρ : 0 < ρ ∧ ρ < 1
  δ : ℝ
  hδ : 0 < δ
  r : ℝ
  hr0 : 0 < r
  hr1 : r < 1
  hVar : 0 < gaussianVariance' n F.f
  hβ_le : (r / (1 - r)) ≤ (1 / 6 : ℝ)
  hβL : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 6 * (r / (1 - r)) * (k_t t) ^ 2 ≤ 1
  h_near_opt : gaussianNoiseStabilityJ' n ρ F.f F.f ≥ borellJ (1 / 2) (1 / 2) ρ - δ
  hg_nonzero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (expectedGradient (n := n) (v_t t F.f)) ≠ 0

namespace SmoothGrowth3Input

lemma smooth_two (F : SmoothGrowth3Input n) : ContDiff ℝ 2 F.f :=
  F.smooth.of_le (by norm_num)

lemma smooth_one (F : SmoothGrowth3Input n) : ContDiff ℝ 1 F.f :=
  F.smooth.of_le (by norm_num)

lemma continuous (F : SmoothGrowth3Input n) : Continuous F.f :=
  F.smooth.continuous

end SmoothGrowth3Input

namespace BoundedSmoothGrowth3Input

lemma smooth_two (F : BoundedSmoothGrowth3Input n) : ContDiff ℝ 2 F.f :=
  F.toSmoothGrowth3Input.smooth_two

lemma smooth_one (F : BoundedSmoothGrowth3Input n) : ContDiff ℝ 1 F.f :=
  F.toSmoothGrowth3Input.smooth_one

lemma continuous (F : BoundedSmoothGrowth3Input n) : Continuous F.f :=
  F.toSmoothGrowth3Input.continuous

lemma nonneg (F : BoundedSmoothGrowth3Input n) : ∀ x, 0 ≤ F.f x :=
  fun x => (F.range01 x).1

lemma le_one (F : BoundedSmoothGrowth3Input n) : ∀ x, F.f x ≤ 1 :=
  fun x => (F.range01 x).2

end BoundedSmoothGrowth3Input

namespace BoundedMeanHalfInput

lemma smooth_two (F : BoundedMeanHalfInput n) : ContDiff ℝ 2 F.f :=
  F.toBoundedSmoothGrowth3Input.smooth_two

lemma smooth_one (F : BoundedMeanHalfInput n) : ContDiff ℝ 1 F.f :=
  F.toBoundedSmoothGrowth3Input.smooth_one

lemma continuous (F : BoundedMeanHalfInput n) : Continuous F.f :=
  F.toBoundedSmoothGrowth3Input.continuous

lemma nonneg (F : BoundedMeanHalfInput n) : ∀ x, 0 ≤ F.f x :=
  F.toBoundedSmoothGrowth3Input.nonneg

lemma le_one (F : BoundedMeanHalfInput n) : ∀ x, F.f x ≤ 1 :=
  F.toBoundedSmoothGrowth3Input.le_one

end BoundedMeanHalfInput

namespace Section6UniformInterior

lemma strict {F : BoundedSmoothGrowth3Input n} (I : Section6UniformInterior F) :
    ∀ x, 0 < F.f x ∧ F.f x < 1 := by
  intro x
  have hx := I.uniform x
  constructor
  · exact lt_of_lt_of_le I.pos hx.1
  · exact lt_of_le_of_lt hx.2 (by linarith [I.pos])

end Section6UniformInterior

namespace Section6Context

/-- The function of the context. -/
abbrev f (S : Section6Context n) : (Fin n → ℝ) → ℝ :=
  S.F.f

/-- The uniform interior margin of the context. -/
abbrev I (S : Section6Context n) :
    Section6UniformInterior S.F.toBoundedSmoothGrowth3Input :=
  S.interior

lemma strict (S : Section6Context n) :
    ∀ x, 0 < S.f x ∧ S.f x < 1 :=
  S.interior.strict

end Section6Context

end Gaussian.RobustBorell
