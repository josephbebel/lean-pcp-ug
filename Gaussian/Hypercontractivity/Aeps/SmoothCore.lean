import Gaussian.Hypercontractivity.Aeps.GeneratorStep
import Gaussian.Hypercontractivity.Gross.Euclidean

/-!
# Smooth inputs and the smooth `A_ε` statements

This file defines the class of smooth inputs for Gross's argument (`MooGaussianAεSmoothInput`:
`[0,1]`-valued `C³` functions whose first three derivatives grow at most polynomially) and states,
for such inputs and `t ∈ (0, T)`, the three local facts about `A_ε(t) = E[(P_t f + ε)^{q(t)}]`:

* `MooGaussianAεSmoothRawDerivativeStep`: the derivative of `A_ε` in terms of the raw drift
  `∫ u^(q-1) L u dγ`;
* `MooGaussianAεSmoothGeneratorCancellationStep`: the raw drift equals `-(q-1) ∫ u^(q-2) Γ(u) dγ`;
* `MooGaussianAεSmoothLogSobolevStep`: `Ent(u^q) ≤ (q²/2) ∫ u^(q-2) Γ(u) dγ`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

variable {T : ℝ}

/-- A smooth input on `ℝⁿ`: `f` takes values in `[0,1]`, is `C³`, and its first, second and third
partial derivatives are bounded by `C (1 + ‖y‖^m)` for some `C > 0`, `m ≥ 0`. These are the
hypotheses under which the Ornstein–Uhlenbeck derivative and integration-by-parts lemmas
apply. -/
structure MooGaussianAεSmoothInput
    (n : ℕ) (f : (Fin n → ℝ) → ℝ) : Prop where
  range : ∀ x, 0 ≤ f x ∧ f x ≤ 1
  smooth : ContDiff ℝ 3 f
  grad_growth :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m)
  hess_growth :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖ ^ m)
  third_growth :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖ ^ m)

/-- The raw derivative formula: for every smooth input `f`, `ε > 0` and `t ∈ (0, T)`, `A_ε` is
differentiable at `t` with derivative `q'(t) E[u^q log u] + q(t) ∫ u^(q-1) L u dγ`, where
`u = P_t f + ε` and `q = q(t)`. -/
def MooGaussianAεSmoothRawDerivativeStep (T : ℝ) : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    MooGaussianAεSmoothInput n f →
    0 < ε →
    ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ∃ A',
        HasDerivAt (gaussianAε n f ε) A' t ∧
        A' =
          deriv gaussianGrossQ t *
            gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) +
          gaussianGrossQ t *
            gaussianGrossRawDriftEuc n (gaussianUεEuc n f ε t) (gaussianGrossQ t)

/-- The generator-cancellation identity: for every smooth input `f`, `ε > 0` and `t ∈ (0, T)`,
`R = -(q-1) D` with `R = ∫ u^(q-1) L u dγ` and `D = ∫ u^(q-2) Γ(u) dγ`, where `u = P_t f + ε`. -/
def MooGaussianAεSmoothGeneratorCancellationStep (T : ℝ) : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    MooGaussianAεSmoothInput n f →
    0 < ε →
    ∀ t ∈ Set.Ioo (0 : ℝ) T,
      gaussianGrossRawDriftEuc n (gaussianUεEuc n f ε t) (gaussianGrossQ t) =
        -(gaussianGrossQ t - 1) *
          gaussianGrossDirichletEuc n (gaussianUεEuc n f ε t) (gaussianGrossQ t)

/-- The entropy bound: for every smooth input `f`, `ε > 0` and `t ∈ (0, T)`,
`Ent(u^q) ≤ (q²/2) ∫ u^(q-2) Γ(u) dγ`, where `u = P_t f + ε` and `q = q(t)`. -/
def MooGaussianAεSmoothLogSobolevStep (T : ℝ) : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    MooGaussianAεSmoothInput n f →
    0 < ε →
    ∀ t ∈ Set.Ioo (0 : ℝ) T,
      gaussianGrossEntropy n (gaussianUε n f ε t) (gaussianGrossQ t) ≤
        ((gaussianGrossQ t) ^ 2 / 2) *
          gaussianGrossDirichletEuc n (gaussianUεEuc n f ε t) (gaussianGrossQ t)

end

end Gaussian
