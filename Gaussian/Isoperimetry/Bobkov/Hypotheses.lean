import Gaussian.Isoperimetry.Bobkov.FunctionalInequality
open Finset

/-!
# Hypothesis bundles for Bobkov's inequality

Structures collecting the uniform interior, smoothness and polynomial-growth hypotheses on a
function `f : GaussianSpaceEuc n → ℝ` that the Ornstein–Uhlenbeck semigroup proof of Bobkov's
functional inequality uses repeatedly, with projection lemmas for each hypothesis.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n : ℕ}

/-- Uniform interior bounds for `f`: an explicit `ε ∈ (0, 1/2]` with `ε ≤ f x ≤ 1 - ε` for
all `x`. The range bound `0 ≤ f ≤ 1` and the open bound `0 < f < 1` follow (`range01`,
`interior`). -/
structure BobkovUniformInteriorData {n : ℕ} (f : GaussianSpaceEuc n → ℝ) where
  ε : ℝ
  ε_pos : 0 < ε
  ε_le_half : ε ≤ 1 / 2
  uniform : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε

namespace BobkovUniformInteriorData

/-- Uniform interior data built from an existence statement, choosing the `ε`. -/
noncomputable def ofExists {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    BobkovUniformInteriorData f :=
  { ε := Classical.choose h
    ε_pos := (Classical.choose_spec h).1
    ε_le_half := (Classical.choose_spec h).2.1
    uniform := (Classical.choose_spec h).2.2 }

lemma exists_uniform {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovUniformInteriorData f) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε :=
  ⟨h.ε, h.ε_pos, h.ε_le_half, h.uniform⟩

lemma range01 {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovUniformInteriorData f) :
    ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
  intro x
  have hx := h.uniform x
  constructor
  · exact le_trans (le_of_lt h.ε_pos) hx.1
  · have hε_nonneg : 0 ≤ h.ε := le_of_lt h.ε_pos
    linarith [hx.2]

lemma interior {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovUniformInteriorData f) :
    ∀ x, 0 < f x ∧ f x < 1 := by
  intro x
  have hx := h.uniform x
  constructor
  · exact lt_of_lt_of_le h.ε_pos hx.1
  · have hε_pos := h.ε_pos
    linarith [hx.2]

end BobkovUniformInteriorData

/-- Polynomial growth of `f` and of its Euclidean coordinate partial derivatives `eGrad` of
orders 1 through 4: each is bounded by `C * (1 + ‖y‖ ^ m)`, with constants `C > 0`, `m ≥ 0`
that may depend on the order. -/
structure BobkovDerivativeGrowthData {n : ℕ} (f : GaussianSpaceEuc n → ℝ) : Prop where
  growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y.ofLp‖ ^ m)
  grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
    ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖ ^ m)
  hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
    ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖ ^ m)
  third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
    ∀ i j k y,
      ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤
        C * (1 + ‖y.ofLp‖ ^ m)
  fourth_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
    ∀ i j k l y,
      ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤
        C * (1 + ‖y.ofLp‖ ^ m)

/-- `f` is `C⁵` and satisfies `BobkovDerivativeGrowthData`. -/
structure BobkovSmoothGrowthData {n : ℕ} (f : GaussianSpaceEuc n → ℝ) : Prop where
  smooth : ContDiff ℝ 5 f
  derivativeGrowth : BobkovDerivativeGrowthData f

namespace BobkovSmoothGrowthData

lemma smooth4 {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovSmoothGrowthData f) : ContDiff ℝ 4 f :=
  h.smooth.of_le (by norm_num)

lemma smooth3 {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovSmoothGrowthData f) : ContDiff ℝ 3 f :=
  h.smooth.of_le (by norm_num)

lemma smooth2 {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovSmoothGrowthData f) : ContDiff ℝ 2 f :=
  h.smooth.of_le (by norm_num)

lemma growth {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovSmoothGrowthData f) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y.ofLp‖ ^ m) :=
  h.derivativeGrowth.growth

lemma grad_growth {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovSmoothGrowthData f) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖ ^ m) :=
  h.derivativeGrowth.grad_growth

lemma hess_growth {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovSmoothGrowthData f) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖ ^ m) :=
  h.derivativeGrowth.hess_growth

lemma third_growth {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovSmoothGrowthData f) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y,
        ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤
          C * (1 + ‖y.ofLp‖ ^ m) :=
  h.derivativeGrowth.third_growth

lemma fourth_growth {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovSmoothGrowthData f) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k l y,
        ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤
          C * (1 + ‖y.ofLp‖ ^ m) :=
  h.derivativeGrowth.fourth_growth

end BobkovSmoothGrowthData

/-- The hypotheses on `f` needed to differentiate along the Ornstein–Uhlenbeck semigroup in the
proof of Bobkov's inequality: uniform interior bounds, `C⁵` smoothness, and polynomial growth
of the partial derivatives up to order 4. -/
structure BobkovDifferentiationData {n : ℕ} (f : GaussianSpaceEuc n → ℝ) where
  uniformInterior : BobkovUniformInteriorData f
  smoothGrowth : BobkovSmoothGrowthData f

namespace BobkovDifferentiationData

lemma range01 {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovDifferentiationData f) :
    ∀ x, 0 ≤ f x ∧ f x ≤ 1 :=
  h.uniformInterior.range01

lemma interior {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovDifferentiationData f) :
    ∀ x, 0 < f x ∧ f x < 1 :=
  h.uniformInterior.interior

lemma exists_uniform {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovDifferentiationData f) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε :=
  h.uniformInterior.exists_uniform

lemma smooth {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovDifferentiationData f) : ContDiff ℝ 5 f :=
  h.smoothGrowth.smooth

lemma smooth4 {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovDifferentiationData f) : ContDiff ℝ 4 f :=
  h.smoothGrowth.smooth4

lemma smooth3 {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovDifferentiationData f) : ContDiff ℝ 3 f :=
  h.smoothGrowth.smooth3

lemma smooth2 {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovDifferentiationData f) : ContDiff ℝ 2 f :=
  h.smoothGrowth.smooth2

lemma growth {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovDifferentiationData f) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y.ofLp‖ ^ m) :=
  h.smoothGrowth.growth

lemma grad_growth {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovDifferentiationData f) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖ ^ m) :=
  h.smoothGrowth.grad_growth

lemma hess_growth {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovDifferentiationData f) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖ ^ m) :=
  h.smoothGrowth.hess_growth

lemma third_growth {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovDifferentiationData f) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y,
        ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤
          C * (1 + ‖y.ofLp‖ ^ m) :=
  h.smoothGrowth.third_growth

lemma fourth_growth {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovDifferentiationData f) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k l y,
        ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤
          C * (1 + ‖y.ofLp‖ ^ m) :=
  h.smoothGrowth.fourth_growth

end BobkovDifferentiationData

/-- Polynomial-growth bounds `‖iteratedFDeriv ℝ k f x‖ ≤ C_k * (1 + ‖x‖ ^ m)` for `k = 1, 2, 3`,
with positive constants `C₁, C₂, C₃` and a common exponent `m ≥ 0`. -/
structure BobkovIteratedFDerivGrowthData {n : ℕ} (f : GaussianSpaceEuc n → ℝ) where
  C₁ : ℝ
  C₂ : ℝ
  C₃ : ℝ
  m : ℝ
  C₁_pos : 0 < C₁
  C₂_pos : 0 < C₂
  C₃_pos : 0 < C₃
  m_nonneg : 0 ≤ m
  bound1 : ∀ x, ‖iteratedFDeriv ℝ 1 f x‖ ≤ C₁ * (1 + ‖x‖ ^ m)
  bound2 : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂ * (1 + ‖x‖ ^ m)
  bound3 : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ C₃ * (1 + ‖x‖ ^ m)

/-- Hypotheses of the time-ball domination lemmas of
`Gaussian.Isoperimetry.Bobkov.TimeBallDomination` (bounds uniform in the time `s` on a ball
around `t`): uniform interior bounds, `C⁴` smoothness and `BobkovIteratedFDerivGrowthData`. -/
structure BobkovTimeBallGrowthData {n : ℕ} (f : GaussianSpaceEuc n → ℝ) where
  uniformInterior : BobkovUniformInteriorData f
  smooth4 : ContDiff ℝ 4 f
  iteratedGrowth : BobkovIteratedFDerivGrowthData f

/-- All hypotheses on `f` used in the semigroup proof of Bobkov's inequality:
`BobkovDifferentiationData` together with `BobkovIteratedFDerivGrowthData`. -/
structure BobkovHardAnalysisData {n : ℕ} (f : GaussianSpaceEuc n → ℝ) where
  differentiation : BobkovDifferentiationData f
  iteratedGrowth : BobkovIteratedFDerivGrowthData f

namespace BobkovHardAnalysisData

/-- The uniform interior bounds contained in the hypothesis bundle. -/
def uniformInterior {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovHardAnalysisData f) : BobkovUniformInteriorData f :=
  h.differentiation.uniformInterior

lemma smoothGrowth {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovHardAnalysisData f) : BobkovSmoothGrowthData f :=
  h.differentiation.smoothGrowth

lemma smooth {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovHardAnalysisData f) : ContDiff ℝ 5 f :=
  h.differentiation.smooth

/-- The hypotheses of the time-ball domination lemmas, extracted from the full bundle. -/
def timeBallGrowth {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (h : BobkovHardAnalysisData f) : BobkovTimeBallGrowthData f :=
  { uniformInterior := h.uniformInterior
    smooth4 := h.differentiation.smooth4
    iteratedGrowth := h.iteratedGrowth }

end BobkovHardAnalysisData

end Gaussian
