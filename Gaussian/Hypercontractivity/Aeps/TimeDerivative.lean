import Gaussian.Hypercontractivity.Aeps.GeneratorReduction
import Gaussian.OU.PolynomialGrowth.BorellJMeasurability
import Gaussian.BakryLedoux.Growth.Integrability
import Gaussian.BakryLedoux.AffineTransport
import Gaussian.BakryLedoux.OUDifferentiation
import Gaussian.BakryLedoux.Growth.OUDeriv
import Gaussian.BakryLedoux.Growth.Term
import Gaussian.OU.ContDiff
import Gaussian.OU.Range
import Gaussian.BakryLedoux.CoefficientPointwise
import Gaussian.BakryLedoux.CoefficientIntegrated
import Gaussian.BakryLedoux.CoefficientRegularity
import Gaussian.Isoperimetry.Euclidean.OU
import Gaussian.Isoperimetry.Euclidean.OUContinuity

/-!
# Polynomial growth of the time derivative of the orbit

This file proves `MooGaussianAεSmoothLocalTimeDerivativePolyBound`, the locally uniform
polynomial bound on `∂_s (P_s f + ε)(x)` for a smooth input `f`, from the derivative bound for
`ornsteinUhlenbeck'` on `Fin n → ℝ`, and deduces the generator bound
`MooGaussianAεSmoothLocalGeneratorPolyBound`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

variable {T : ℝ}

theorem mooGaussianAεSmoothLocalTimeDerivativePolyBound_theorem :
    MooGaussianAεSmoothLocalTimeDerivativePolyBound T := by
  intro n f ε hsmooth hε t ht
  rcases hsmooth.grad_growth with ⟨Cgrad, mgrad, hCgrad, hmgrad, hgrad⟩
  let γn : Measure (Fin n → ℝ) :=
    Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let Cz : ℝ := ∫ z, (1 + ‖z‖ ^ (mgrad + 1)) ∂γn
  let sigmaHalf : ℝ := Real.sqrt (1 - Real.exp (-t))
  let Cball : ℝ :=
    (8 * (n : ℝ) * Cgrad * (1 + 2 * (2 : ℝ) ^ mgrad) * (1 + 2 / sigmaHalf)) * (Cz + 1) + 1
  refine ⟨Cball, mgrad + 1, by linarith, ?_⟩
  intro x s hs
  have hs_big : s ∈ Metric.ball t (t / 2) := by
    rcases Metric.mem_ball.mp hs with hslt
    apply Metric.mem_ball.mpr
    exact lt_of_lt_of_le hslt (by
      dsimp [gaussianGrossLocalRadius]
      exact min_le_left _ _)
  obtain ⟨_, _, _, hs_pos⟩ := Gaussian.mem_ball_half_props ht.1 hs_big
  have hderiv_ou :
      |deriv (fun r => ornsteinUhlenbeck' n r f x.ofLp) s| ≤
        ((8 * (n : ℝ) * Cgrad *
            (1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * |Real.exp (-s)| ^ mgrad) *
            (|Real.exp (-s)| +
              |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))|)) * (Cz + 1) + 1) *
          (1 + ‖x.ofLp‖ ^ (mgrad + 1)) := by
    simpa [γn, Cz] using
      (Gaussian.ornsteinUhlenbeck'_deriv_bound
        (f := f) (s := s) (x := x.ofLp) (C_grad := Cgrad) (m_grad := mgrad)
        hsmooth.range hs_pos hsmooth.smooth hCgrad hmgrad hgrad)
  have hsIoo : s ∈ Set.Ioo (0 : ℝ) T :=
    mem_Ioo_of_mem_gaussianGrossLocalBall ht hs
  have hrho_le : |Real.exp (-s)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [hsIoo.1] : -s ≤ 0)
  have hkmax_le :
      |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))| ≤ 2 / sigmaHalf := by
    have htmp :
        |deriv (fun r => Real.sqrt (1 - Real.exp (-2 * r))) s| ≤
          2 / Real.sqrt (1 - Real.exp (-2 * (t / 2))) := by
      simpa using ((Gaussian.abs_deriv_sigma_le_in_ball t ht.1) s hs_big)
    calc
      |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))|
          = |deriv (fun r => Real.sqrt (1 - Real.exp (-2 * r))) s| := by
              rw [Gaussian.deriv_sqrt_one_minus_exp_neg_two s hs_pos]
      _ ≤ 2 / Real.sqrt (1 - Real.exp (-2 * (t / 2))) := htmp
      _ = 2 / sigmaHalf := by
            have ht_eq : (-2 : ℝ) * (t / 2) = -t := by ring
            simp [sigmaHalf, ht_eq]
  have hpow_le : |Real.exp (-s)| ^ mgrad ≤ 1 := by
    exact Real.rpow_le_one (abs_nonneg _) hrho_le hmgrad
  have hcoeff_le :
      (8 * (n : ℝ) * Cgrad *
          (1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * |Real.exp (-s)| ^ mgrad) *
          (|Real.exp (-s)| + |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))|)) *
        (Cz + 1) + 1 ≤ Cball := by
    have hsigma_pos : 0 < sigmaHalf := by
      have ht2 : 0 < t / 2 := by linarith [ht.1]
      have hpos : 0 < 1 - Real.exp (-t) := by
        have hpos' : 0 < 1 - Real.exp (-2 * (t / 2)) :=
          Gaussian.one_sub_exp_neg_two_t_pos (t / 2) ht2
        have ht_eq : (-2 : ℝ) * (t / 2) = -t := by ring
        simpa [ht_eq] using hpos'
      exact Real.sqrt_pos.mpr hpos
    have hCz_nonneg : 0 ≤ Cz := by
      have hnonneg : ∀ z : Fin n → ℝ, 0 ≤ (1 : ℝ) + ‖z‖ ^ (mgrad + 1) := by
        intro z
        have hz : 0 ≤ ‖z‖ ^ (mgrad + 1) := Real.rpow_nonneg (norm_nonneg z) _
        linarith
      exact MeasureTheory.integral_nonneg hnonneg
    have hleft_nonneg :
        0 ≤ 8 * (n : ℝ) * Cgrad *
          (1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * |Real.exp (-s)| ^ mgrad) := by
      positivity
    have hmid :
        1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * |Real.exp (-s)| ^ mgrad ≤
          1 + 2 * (2 : ℝ) ^ mgrad := by
      calc
        1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * |Real.exp (-s)| ^ mgrad
            ≤ 1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * 1 := by
              gcongr
        _ = 1 + 2 * (2 : ℝ) ^ mgrad := by ring
    have hright :
        |Real.exp (-s)| + |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))| ≤
          1 + 2 / sigmaHalf := by
      linarith
    calc
      (8 * (n : ℝ) * Cgrad *
          (1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * |Real.exp (-s)| ^ mgrad) *
          (|Real.exp (-s)| + |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))|)) *
        (Cz + 1) + 1
          ≤
        (8 * (n : ℝ) * Cgrad *
          (1 + 2 * (2 : ℝ) ^ mgrad) *
          (1 + 2 / sigmaHalf)) * (Cz + 1) + 1 := by
            gcongr
      _ = Cball := by
            simp [Cball]
  have hconst_eq :
      (fun r => gaussianUεEuc n f ε r x) =
        fun r => ornsteinUhlenbeck' n r f x.ofLp + ε := by
    funext r
    simp [gaussianUεEuc, gaussianUε]
  calc
    |deriv (fun r => gaussianUεEuc n f ε r x) s|
        = |deriv (fun r => ornsteinUhlenbeck' n r f x.ofLp) s| := by
            rw [hconst_eq]
            simp
    _ ≤
      ((8 * (n : ℝ) * Cgrad *
          (1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * |Real.exp (-s)| ^ mgrad) *
          (|Real.exp (-s)| + |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))|)) *
        (Cz + 1) + 1) * (1 + ‖x.ofLp‖ ^ (mgrad + 1)) := hderiv_ou
    _ ≤ Cball * (1 + ‖x.ofLp‖ ^ (mgrad + 1)) := by
          have hpoly_nonneg : 0 ≤ 1 + ‖x.ofLp‖ ^ (mgrad + 1) := by positivity
          exact mul_le_mul_of_nonneg_right hcoeff_le hpoly_nonneg

/-- The Ornstein–Uhlenbeck generator term along the regularized orbit of a smooth input grows at
most polynomially, locally uniformly in time. -/
theorem mooGaussianAεSmoothLocalGeneratorPolyBound_theorem :
    MooGaussianAεSmoothLocalGeneratorPolyBound T :=
  mooGaussianAεSmoothLocalGeneratorPolyBound_of_timeDerivative
    mooGaussianAεSmoothLocalTimeDerivativePolyBound_theorem

end

end Gaussian
