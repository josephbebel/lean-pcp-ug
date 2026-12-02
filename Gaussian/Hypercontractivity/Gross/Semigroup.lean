import Gaussian.Hypercontractivity.Gross.Exponent
import Mathlib.Analysis.Calculus.Monotone

/-!
# Gross–Nelson monotonicity implies the `L² → L³` estimate

This file reduces the regularized Gaussian hypercontractive estimate
`‖U_{1/√2} f + ε‖₃ ≤ ‖f + ε‖₂` (for nonnegative `f` and `ε > 0`) to monotonicity of the
profile `Φ_ε(t) = log A_ε(t) / q(t)` from `Gaussian.Hypercontractivity.Gross.Exponent`:

* if `Φ_ε` is antitone on `[0, log √2]`, comparing its endpoints gives the estimate, since
  `q(0) = 2`, `q(log √2) = 3` and `P_{log √2} = U_{1/√2}`
  (`mooGaussianOUHypercontractiveSqrtTwoNonnegEps_of_antitone`);
* antitonicity follows from continuity on `[0, log √2]`, differentiability on the interior and
  `Φ_ε' ≤ 0` there (`mooGaussianGrossNelsonAntitone_of_deriv`).

The derivative inequality itself is a hypothesis of these reductions.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- The regularized nonnegative Gaussian hypercontractive estimate at `ρ = 1 / √2`: for every
`n`, every nonnegative `f` and every `ε > 0` with `A_ε(0) > 0` and `A_ε(log √2) > 0`,
`E[(U_ρ f + ε)³]^{1/3} ≤ E[(f + ε)²]^{1/2}`. -/
def MooGaussianOUHypercontractiveSqrtTwoNonnegEps : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    (∀ x, 0 ≤ f x) →
    0 < ε →
    0 < gaussianAε n f ε 0 →
    0 < gaussianAε n f ε (Real.log (Real.sqrt 2)) →
    (Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z + ε) ^ (3 : ℝ))) ^ (1 / 3 : ℝ) ≤
      (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℝ))) ^ (1 / 2 : ℝ)

/-- Gross–Nelson monotonicity: for every `n`, every nonnegative `f` and every `ε > 0`, the profile
`Φ_ε = gaussianΦε n f ε` is antitone on `[0, log √2]`. -/
def MooGaussianGrossNelsonAntitone : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    (∀ x, 0 ≤ f x) →
    0 < ε →
    AntitoneOn (gaussianΦε n f ε) (Set.Icc (0 : ℝ) (Real.log (Real.sqrt 2)))

/-- Gross–Nelson monotonicity implies the regularized `L² → L³` estimate at `ρ = 1 / √2`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonnegEps_of_antitone
    (hanti : MooGaussianGrossNelsonAntitone) :
    MooGaussianOUHypercontractiveSqrtTwoNonnegEps := by
  intro n f ε hf_nonneg hε hA0 hAT
  have hΦ :
      gaussianΦε n f ε (Real.log (Real.sqrt 2)) ≤ gaussianΦε n f ε 0 := by
    have hmono := hanti (n := n) f ε hf_nonneg hε
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.log (Real.sqrt 2)) := by
      constructor
      · rfl
      · exact log_sqrt_two_nonneg
    have hT : Real.log (Real.sqrt 2) ∈ Set.Icc (0 : ℝ) (Real.log (Real.sqrt 2)) := by
      constructor <;> simp [log_sqrt_two_nonneg]
    exact hmono h0 hT log_sqrt_two_nonneg
  have hA :=
    gaussianAε_rpow_le_of_gaussianΦε_le (n := n) (f := f) (ε := ε)
      hAT hA0 hΦ
  have hleft :
      (gaussianAε n f ε (Real.log (Real.sqrt 2))) ^ (1 / gaussianGrossQ (Real.log (Real.sqrt 2))) =
        (Gaussian.gaussianMean n (fun z =>
          (gaussianNoiseOp n (1 / Real.sqrt 2) f z + ε) ^ (3 : ℝ))) ^ (1 / 3 : ℝ) := by
    rw [gaussianGrossQ_log_sqrt_two]
    congr 1
    unfold gaussianAε gaussianUε ornsteinUhlenbeck'
    congr 1
    funext z
    simp [gaussianGrossQ_log_sqrt_two, exp_neg_log_sqrt_two]
  have hright :
      (gaussianAε n f ε 0) ^ (1 / gaussianGrossQ 0) =
        (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
    rw [gaussianGrossQ_zero]
    unfold gaussianAε gaussianUε ornsteinUhlenbeck'
    simp [gaussianNoiseOp, Gaussian.gaussianMean, _root_.gaussianMean, gaussianGrossQ_zero]
  rw [hleft, hright] at hA
  exact hA

/-- The derivative-sign form of Gross–Nelson monotonicity: for every `n`, nonnegative `f` and
`ε > 0` such that `Φ_ε` is continuous at every point of `[0, log √2]` and differentiable on
`(0, log √2)`,
`Φ_ε' ≤ 0` on `(0, log √2)`. -/
def MooGaussianGrossNelsonDerivNonpos : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    (∀ x, 0 ≤ f x) →
    0 < ε →
    (∀ t ∈ Set.Icc (0 : ℝ) (Real.log (Real.sqrt 2)),
      ContinuousAt (gaussianΦε n f ε) t) →
    (∀ t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)),
      DifferentiableAt ℝ (gaussianΦε n f ε) t) →
    (∀ t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)),
      deriv (gaussianΦε n f ε) t ≤ 0)

/-- The derivative-sign condition, together with continuity and differentiability of every
profile `Φ_ε`, implies Gross–Nelson monotonicity. -/
theorem mooGaussianGrossNelsonAntitone_of_deriv
    (hderiv : MooGaussianGrossNelsonDerivNonpos)
    (hcont :
      ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
        (∀ x, 0 ≤ f x) →
        0 < ε →
        ∀ t ∈ Set.Icc (0 : ℝ) (Real.log (Real.sqrt 2)),
          ContinuousAt (gaussianΦε n f ε) t)
    (hdiff :
      ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
        (∀ x, 0 ≤ f x) →
        0 < ε →
        ∀ t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)),
          DifferentiableAt ℝ (gaussianΦε n f ε) t) :
    MooGaussianGrossNelsonAntitone := by
  intro n f ε hf_nonneg hε
  have hlogpos : 0 < Real.log (Real.sqrt 2) := by
    simpa using Real.log_pos Real.one_lt_sqrt_two
  refine antitoneOn_of_deriv_nonpos (D := Set.Icc (0 : ℝ) (Real.log (Real.sqrt 2)))
    (hD := convex_Icc _ _) ?_ ?_ ?_
  · intro t ht
    exact (hcont (n := n) f ε hf_nonneg hε t ht).continuousWithinAt
  · intro t ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)) := by
      simpa [interior_Icc, hlogpos.ne'] using ht
    exact (hdiff (n := n) f ε hf_nonneg hε t ht').differentiableWithinAt
  · intro t ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)) := by
      simpa [interior_Icc, hlogpos.ne'] using ht
    exact hderiv (n := n) f ε hf_nonneg hε
      (hcont (n := n) f ε hf_nonneg hε)
      (hdiff (n := n) f ε hf_nonneg hε) t ht'

/-- The derivative-sign condition, together with continuity and differentiability of every
profile `Φ_ε`, implies the regularized `L² → L³` estimate at `ρ = 1 / √2`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonnegEps_of_deriv
    (hderiv : MooGaussianGrossNelsonDerivNonpos)
    (hcont :
      ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
        (∀ x, 0 ≤ f x) →
        0 < ε →
        ∀ t ∈ Set.Icc (0 : ℝ) (Real.log (Real.sqrt 2)),
          ContinuousAt (gaussianΦε n f ε) t)
    (hdiff :
      ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
        (∀ x, 0 ≤ f x) →
        0 < ε →
        ∀ t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)),
          DifferentiableAt ℝ (gaussianΦε n f ε) t) :
    MooGaussianOUHypercontractiveSqrtTwoNonnegEps := by
  exact
    mooGaussianOUHypercontractiveSqrtTwoNonnegEps_of_antitone
      (mooGaussianGrossNelsonAntitone_of_deriv hderiv hcont hdiff)

end

end Gaussian
