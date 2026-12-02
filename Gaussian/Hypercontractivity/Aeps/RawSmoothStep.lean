import Gaussian.Hypercontractivity.Aeps.SmoothCore

/-!
# Assembling the smooth `A_ε` step

`MooGaussianAεRawIntegralStep` (in `Gaussian.Hypercontractivity.Aeps.GeneratorStep`) is stated
for arbitrary nonnegative inputs `f : (Fin n → ℝ) → ℝ`. The Ornstein–Uhlenbeck derivative and
integration-by-parts lemmas of this library apply to smooth inputs with polynomial-growth control
(`MooGaussianAεSmoothInput`), so this file states the local step for such inputs and assembles
it from three ingredients:

1. the raw derivative identity with the concrete drift integral;
2. generator cancellation for that same drift;
3. the Gaussian log-Sobolev / entropy bound.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

variable {T : ℝ}

/-- The smooth-input local step in generator form: for every smooth input `f`, `ε > 0` and
`t ∈ (0, T)` there are `A'`, `B`, `D` with `A_ε'(t) = A'`,
`A' = q'(t) E[u^q log u] + q(t) B`, `B = -(q(t) - 1) D` and `Ent(u^q) ≤ (q(t)²/2) D`, where
`u = P_t f + ε`. -/
def MooGaussianAεGeneratorLocalSmoothStep (T : ℝ) : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    MooGaussianAεSmoothInput n f →
    0 < ε →
    ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ∃ A' B D,
        HasDerivAt (gaussianAε n f ε) A' t ∧
        A' =
          deriv gaussianGrossQ t *
            gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) +
          gaussianGrossQ t * B ∧
        B = -(gaussianGrossQ t - 1) * D ∧
        gaussianGrossEntropy n (gaussianUε n f ε t) (gaussianGrossQ t) ≤
          ((gaussianGrossQ t) ^ 2 / 2) * D

/-- The smooth-input local step at one `(f, ε, t)`, with the drift `R` taken to be the raw drift
`∫ u^(q-1) L u dγ` and `D` the Dirichlet term `∫ u^(q-2) Γ(u) dγ`, so that the derivative
identity, the cancellation and the entropy estimate refer to the same quantities. -/
theorem mooGaussianAεGeneratorLocalSmoothStep_of_rawDerivative_cancellation_logSobolev
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f)
    (hε : 0 < ε)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hraw : MooGaussianAεSmoothRawDerivativeStep T)
    (hcancel : MooGaussianAεSmoothGeneratorCancellationStep T)
    (hls : MooGaussianAεSmoothLogSobolevStep T) :
    ∃ A' R D,
      HasDerivAt (gaussianAε n f ε) A' t ∧
      A' =
        deriv gaussianGrossQ t *
          gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) +
        gaussianGrossQ t * R ∧
      R = -(gaussianGrossQ t - 1) * D ∧
      gaussianGrossEntropy n (gaussianUε n f ε t) (gaussianGrossQ t) ≤
        ((gaussianGrossQ t) ^ 2 / 2) * D := by
  rcases hraw f ε hsmooth hε t ht with ⟨A', hA', hAeq⟩
  refine ⟨A', gaussianGrossRawDriftEuc n (gaussianUεEuc n f ε t) (gaussianGrossQ t),
    gaussianGrossDirichletEuc n (gaussianUεEuc n f ε t) (gaussianGrossQ t),
    hA', hAeq, ?_, hls f ε hsmooth hε t ht⟩
  exact hcancel f ε hsmooth hε t ht

/-- The three smooth-input statements (raw derivative, cancellation, log-Sobolev) give
`MooGaussianAεGeneratorLocalSmoothStep`. -/
theorem mooGaussianAεGeneratorLocalSmoothStep_of_smoothSteps
    (hraw : MooGaussianAεSmoothRawDerivativeStep T)
    (hcancel : MooGaussianAεSmoothGeneratorCancellationStep T)
    (hls : MooGaussianAεSmoothLogSobolevStep T) :
    MooGaussianAεGeneratorLocalSmoothStep T := by
  intro n f ε hsmooth hε t ht
  exact
    mooGaussianAεGeneratorLocalSmoothStep_of_rawDerivative_cancellation_logSobolev
      (hsmooth := hsmooth) (hε := hε) (ht := ht) hraw hcancel hls

/-- The smooth-input generator-local step is enough for the smooth-input `A_ε` local step. -/
theorem mooGaussianAεLocalSmoothStep_of_generatorLocalSmoothStep
    (hstep : MooGaussianAεGeneratorLocalSmoothStep T) :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
      MooGaussianAεSmoothInput n f →
      0 < ε →
      ∀ t ∈ Set.Ioo (0 : ℝ) T,
        ∃ A' D,
          HasDerivAt (gaussianAε n f ε) A' t ∧
          A' =
            deriv gaussianGrossQ t *
              gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) -
            gaussianGrossQ t * (gaussianGrossQ t - 1) * D ∧
          gaussianGrossEntropy n (gaussianUε n f ε t) (gaussianGrossQ t) ≤
            ((gaussianGrossQ t) ^ 2 / 2) * D := by
  intro n f ε hsmooth hε t ht
  rcases hstep f ε hsmooth hε t ht with ⟨A', B, D, hA', hAeq, hB, hEnt⟩
  refine ⟨A', D, hA', ?_, hEnt⟩
  rw [hAeq, hB]
  ring

end

end Gaussian
