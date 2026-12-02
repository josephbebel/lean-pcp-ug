import Gaussian.Hypercontractivity.Aeps.RawSmoothStep

/-!
# The smooth `A_ε` step from three analytic inputs

The smooth-input local step of Gross's argument follows from three analytic statements:

1. a raw derivative formula for `A_ε` with an explicit Ornstein–Uhlenbeck drift integral;
2. Ornstein–Uhlenbeck generator cancellation;
3. a Gaussian log-Sobolev / entropy bound.

`MooGaussianAεSmoothGeneratorCancellationInput` lists the smoothness, polynomial-growth and
integrability conditions under which the cancellation identity applies on `0 < t < T`, and
`mooGaussianAεSmoothGeneratorCancellationStep_of_input` derives (2) from them. The last theorem
combines (1)–(3), taken as hypotheses.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

variable {T : ℝ}

/-- The hypotheses of the Ornstein–Uhlenbeck cancellation identity for the smooth regularized
orbit: for every smooth input `f`, `ε > 0` and `t ∈ (0, T)`, with `u = P_t f + ε` and
`q = q(t)`, `u` is `C²`, `u^q` and its first two derivatives grow at most polynomially, and
`q u^(q-1) L u` and `q(q-1) u^(q-2) Γ(u)` are integrable for the Gaussian measure. Proved as
`mooGaussianAεSmoothGeneratorCancellationInput_theorem`. -/
def MooGaussianAεSmoothGeneratorCancellationInput (T : ℝ) : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    MooGaussianAεSmoothInput n f →
    0 < ε →
    ∀ t ∈ Set.Ioo (0 : ℝ) T,
      let u := gaussianUεEuc n f ε t
      let q := gaussianGrossQ t
      ContDiff ℝ 2 u ∧
      (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖u x ^ q‖ ≤ C * (1 + ‖x‖ ^ m)) ∧
      (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖fderiv ℝ (fun y => u y ^ q) x‖ ≤ C * (1 + ‖x‖ ^ m)) ∧
      (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ 2 (fun y => u y ^ q) x‖ ≤ C * (1 + ‖x‖ ^ m)) ∧
      Integrable (fun x => q * u x ^ (q - 1) * Gaussian.ouGeneratorEuc u x) (Gaussian.gaussianMeasureEuc n) ∧
      Integrable (fun x => q * (q - 1) * u x ^ (q - 2) * Gaussian.carreduChampSelfEuc u x)
        (Gaussian.gaussianMeasureEuc n)

/-- The cancellation hypotheses give `∫ u^(q-1) L u dγ = -(q-1) ∫ u^(q-2) Γ(u) dγ`. -/
theorem mooGaussianAεSmoothGeneratorCancellationStep_of_input
    (hinput : MooGaussianAεSmoothGeneratorCancellationInput T) :
    MooGaussianAεSmoothGeneratorCancellationStep T := by
  intro n f ε hsmooth hε t ht
  dsimp [gaussianGrossRawDriftEuc, gaussianGrossDirichletEuc]
  set u := gaussianUεEuc n f ε t
  set q := gaussianGrossQ t
  rcases hinput f ε hsmooth hε t ht with
    ⟨hu, hpow_growth, hpow_grad_growth, hpow_hess_growth, hInt1, hInt2⟩
  have hcancel :=
    gaussianGrossGeneratorCancellationEuc
      (n := n) (u := u) (q := q)
      (gaussianGrossQ_two_le_of_mem_Ioo ht)
      hu hpow_growth hpow_grad_growth hpow_hess_growth hInt1 hInt2
  have hq_ne_zero : q ≠ 0 := by
    dsimp [q]
    exact gaussianGrossQ_ne_zero t
  have hcancel' :
      q * gaussianGrossRawDriftEuc n u q =
        q * (-(q - 1) * gaussianGrossDirichletEuc n u q) := by
    calc
      q * gaussianGrossRawDriftEuc n u q
          = ∫ x, q * (u x ^ (q - 1) * Gaussian.ouGeneratorEuc u x) ∂Gaussian.gaussianMeasureEuc n := by
              rw [gaussianGrossRawDriftEuc, MeasureTheory.integral_const_mul]
      _ = -(q * ((q - 1) * ∫ x, u x ^ (q - 2) * Gaussian.carreduChampSelfEuc u x ∂Gaussian.gaussianMeasureEuc n)) := by
            simpa [gaussianGrossDirichletEuc, mul_assoc] using hcancel
      _ = q * (-(q - 1) * gaussianGrossDirichletEuc n u q) := by
            rw [gaussianGrossDirichletEuc]
            ring
  exact mul_left_cancel₀ hq_ne_zero hcancel'

/-- The smooth-input local step follows from the raw derivative formula and the two analytic
Gaussian statements, generator cancellation and log-Sobolev: `A_ε'(t) = q' E[u^q log u] -
q(q-1) D` and `Ent(u^q) ≤ (q²/2) D` for a common `D`. -/
theorem mooGaussianAεLocalSmoothStep_of_rawDerivative_cancellation_logSobolev
    (hraw : MooGaussianAεSmoothRawDerivativeStep T)
    (hcancel : MooGaussianAεSmoothGeneratorCancellationStep T)
    (hls : MooGaussianAεSmoothLogSobolevStep T) :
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
  exact
    mooGaussianAεLocalSmoothStep_of_generatorLocalSmoothStep
      (mooGaussianAεGeneratorLocalSmoothStep_of_smoothSteps
        hraw hcancel hls)

end

end Gaussian
