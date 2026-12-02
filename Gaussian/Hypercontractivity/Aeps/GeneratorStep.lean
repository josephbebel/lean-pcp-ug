import Gaussian.Hypercontractivity.Aeps.LogBound
import Gaussian.Hypercontractivity.Gross.Dirichlet
import Gaussian.BakryLedoux.DifferentialIneq

/-!
# Generator form of the `A_ε` local step

This file states the local step of Gross's argument with the derivative of
`A_ε(t) = E[(P_t f + ε)^{q(t)}]` written through an Ornstein–Uhlenbeck drift term, and shows it
implies `MooGaussianAεLocalStep`. The drift is tied to the Dirichlet quantity by the cancellation
identity

`∫ q u^(q-1) Lu = - q(q-1) ∫ u^(q-2) Γ(u)`,

which comes from the generator chain rule for `u^q` and `∫ Lg dγ = 0`.

The propositions here quantify over all nonnegative `f` and `t ∈ (0, log √2)`, with no smoothness
or integrability assumption; they are not proved in this generality. The smooth-input versions
are in `Gaussian.Hypercontractivity.Aeps.SmoothCore`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- The local step in generator form: for every nonnegative `f`, `ε > 0` and
`t ∈ (0, log √2)` there are `A'`, `B`, `D` with `A_ε'(t) = A'`, `A_ε(t) > 0`,
`A' = q'(t) E[u^q log u] + q(t) B`, `B = -(q(t)-1) D` and `Ent(u^q) ≤ (q(t)²/2) D`, where
`u = P_t f + ε`. -/
def MooGaussianAεGeneratorLocalStep : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    (∀ x, 0 ≤ f x) →
    0 < ε →
    ∀ t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)),
      ∃ A' B D,
        HasDerivAt (gaussianAε n f ε) A' t ∧
        0 < gaussianAε n f ε t ∧
        A' =
          deriv gaussianGrossQ t *
            gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) +
          gaussianGrossQ t * B ∧
        B = -(gaussianGrossQ t - 1) * D ∧
        gaussianGrossEntropy n (gaussianUε n f ε t) (gaussianGrossQ t) ≤
          ((gaussianGrossQ t)^2 / 2) * D

theorem mooGaussianAεLocalStep_of_generatorLocalStep
    (hstep : MooGaussianAεGeneratorLocalStep) :
    MooGaussianAεLocalStep := by
  intro n f ε hf_nonneg hε t ht
  rcases hstep (n := n) f ε hf_nonneg hε t ht with ⟨A', B, D, hA', hApos, hAeq, hB, hEnt⟩
  refine ⟨A', D, hA', hApos, ?_, hEnt⟩
  rw [hAeq, hB]
  ring

/-- The derivative part of the local step alone: for every nonnegative `f`, `ε > 0` and
`t ∈ (0, log √2)`, `A_ε(t) > 0` and `A_ε'(t) = q'(t) E[u^q log u] + q(t) B` for some `B`. -/
def MooGaussianAεDerivativeDriftStep : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    (∀ x, 0 ≤ f x) →
    0 < ε →
    ∀ t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)),
      ∃ A' B,
        HasDerivAt (gaussianAε n f ε) A' t ∧
        0 < gaussianAε n f ε t ∧
        A' =
          deriv gaussianGrossQ t *
            gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) +
          gaussianGrossQ t * B

/-- The local step with the drift named `R`: the same proposition as
`MooGaussianAεGeneratorLocalStep`, up to renaming the drift variable. -/
def MooGaussianAεRawIntegralStep : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    (∀ x, 0 ≤ f x) →
    0 < ε →
    ∀ t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)),
      ∃ A' R D,
        HasDerivAt (gaussianAε n f ε) A' t ∧
        0 < gaussianAε n f ε t ∧
        A' =
          deriv gaussianGrossQ t *
            gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) +
          gaussianGrossQ t * R ∧
        R = -(gaussianGrossQ t - 1) * D ∧
        gaussianGrossEntropy n (gaussianUε n f ε t) (gaussianGrossQ t) ≤
          ((gaussianGrossQ t)^2 / 2) * D

/-- The drift/entropy part of the local step alone: for every nonnegative `f`, `ε > 0` and
`t ∈ (0, log √2)` there are `B`, `D` with `B = -(q(t)-1) D` and `Ent(u^q) ≤ (q(t)²/2) D`. As
stated, `B` is unconstrained otherwise, so the proposition only asks for some `D` satisfying the
entropy bound. -/
def MooGaussianAεDriftEntropyStep : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    (∀ x, 0 ≤ f x) →
    0 < ε →
    ∀ t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)),
      ∃ B D,
        B = -(gaussianGrossQ t - 1) * D ∧
        gaussianGrossEntropy n (gaussianUε n f ε t) (gaussianGrossQ t) ≤
          ((gaussianGrossQ t)^2 / 2) * D

theorem mooGaussianAεGeneratorLocalStep_of_rawIntegral
    (hraw : MooGaussianAεRawIntegralStep) :
    MooGaussianAεGeneratorLocalStep := by
  intro n f ε hf_nonneg hε t ht
  rcases hraw (n := n) f ε hf_nonneg hε t ht with ⟨A', R, D, hA', hApos, hAeq, hR, hEnt⟩
  exact ⟨A', R, D, hA', hApos, hAeq, hR, hEnt⟩

end

end Gaussian
