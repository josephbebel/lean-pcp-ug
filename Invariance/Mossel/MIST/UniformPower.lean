import Invariance.Mossel.MIST.Uniform
import Invariance.Mossel.SmoothedTruncation.PowerLawUniform

/-!
# Gaussian `ζ` power law with a constant independent of the base `A`

This file proves the bound on the Gaussian mean of the truncation functional `ζ = trunc` used in
the final choice of parameters in the proof of Theorem 6.3 of Mossel, "Gaussian bounds for
noise correlation of functions" (a Majority Is Stablest type bound, abbreviated MIST in module
names). Fix the degree cutoff `d = ⌊(1/6) log(1/τ) / K⌋`. If the smoothed truncation `ζ_λ` of
the degree-`≤ d` part of a vector multilinear polynomial has Gaussian mean at most
`C₀ λ² + C₁ A^d λ⁻¹ √τ + M e^(-γ d)` for every `λ > 0`, then the Gaussian mean of `ζ` itself is
at most `C τ^(γ / (6K))`. The base `A` of the low-degree factor depends on the smallest atom
probability of the underlying spaces; since `K ≥ log A + 1` gives `A^d ≤ τ^(-1/6)`, the constant
`C` does not depend on `A`, nor on the dimensions, the polynomial, `γ` or `τ`.
-/

namespace Invariance.Mossel

open MeasureTheory

open Mossel.FiniteProbabilityMass

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {k : ℕ}

/--
There is `C > 0` such that, for all dimensions, every `k`-dimensional vector multilinear
coefficient model `Q`, `0 < γ < 1` and `0 < τ < 1/2`: if with `d = ⌊(1/6) log(1/τ) / K⌋` the
smoothed `ζ_λ` mean of `Q.lowDegreePart d` is at most
`C₀ λ² + C₁ A^d λ⁻¹ √τ + M e^(-γ d)` for every `λ > 0`, then its `ζ` mean is at most
`C τ^(γ / (6K))`. The proof takes `λ = τ^(1/6)`.
-/
theorem exists_forall_dim_gaussianZetaMean_le_powerLaw_uniformConstant_of_smooth_bound_expTail_oneSix
    {A K C₀ C₁ M : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n m : ℕ} (Q : VectorMultilinearCoefficientModel n m k) (γ τ : ℝ),
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree (1 / 6) K τ
        (∀ lam : ℝ, 0 < lam →
          (Q.lowDegreePart d).gaussianSmoothZetaMean lam
            ≤ C₀ * lam ^ (2 : ℕ) +
              C₁ * A ^ d * ((1 / lam) * Real.sqrt τ) +
              M * Real.exp (-γ * d)) →
        (Q.lowDegreePart d).gaussianZetaMean ≤
          C * τ ^ ((1 / 6 : ℝ) * γ / K) := by
  let L : ℝ := 6 * (k : ℝ) + C₀ + C₁
  have hL : 0 ≤ L := by
    dsimp [L]
    positivity
  have hKpos : 0 < K := by
    have hlogA : 0 < Real.log A := Real.log_pos hA
    linarith
  rcases exp_neg_gamma_smoothedTruncationPowerDegree_le
      (K := K) (c := (1 / 6 : ℝ)) hKpos (by norm_num) with
    ⟨Ctail, hCtail, htail_power⟩
  let C : ℝ := L + M * Ctail + 1
  have hC : 0 < C := by
    have hMC : 0 ≤ M * Ctail := mul_nonneg hM hCtail.le
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro n m Q γ τ hγ0 hγ1 hτ0 hτhalf d hsmooth
  let R : VectorMultilinearCoefficientModel n m k := Q.lowDegreePart d
  let lam : ℝ := τ ^ (1 / 6 : ℝ)
  have hlam : 0 < lam := by
    dsimp [lam]
    positivity
  have hlamsq : lam ^ (2 : ℕ) = τ ^ (1 / 3 : ℝ) := by
    dsimp [lam]
    exact FiniteProbabilityMass.rpow_one_six_sq hτ0
  have hlaminv : (1 / lam) * Real.sqrt τ = τ ^ (1 / 3 : ℝ) := by
    dsimp [lam]
    exact FiniteProbabilityMass.inv_rpow_one_six_mul_sqrt hτ0
  have happrox_abs :
      |R.gaussianZetaMean - R.gaussianSmoothZetaMean lam|
        ≤ 6 * (k : ℝ) * lam ^ (2 : ℕ) :=
    R.abs_gaussianZetaMean_sub_gaussianSmoothZetaMean_le hlam
  have happrox :
      R.gaussianZetaMean
        ≤ R.gaussianSmoothZetaMean lam + 6 * (k : ℝ) * lam ^ (2 : ℕ) := by
    have hle_abs :
        R.gaussianZetaMean - R.gaussianSmoothZetaMean lam
          ≤ |R.gaussianZetaMean - R.gaussianSmoothZetaMean lam| :=
      le_abs_self _
    linarith
  have hsmooth_lam :
      R.gaussianSmoothZetaMean lam
        ≤ C₀ * τ ^ (1 / 3 : ℝ) +
          C₁ * A ^ d * τ ^ (1 / 3 : ℝ) +
          M * Real.exp (-γ * d) := by
    have h := hsmooth lam hlam
    have hlaminv' : lam⁻¹ * Real.sqrt τ = τ ^ (1 / 3 : ℝ) := by
      simpa [one_div] using hlaminv
    simpa [R, hlamsq, hlaminv'] using h
  have hApow : 1 ≤ A ^ d :=
    FiniteProbabilityMass.one_le_pow_of_one_le (le_of_lt hA) d
  have hτpow : 0 ≤ τ ^ (1 / 3 : ℝ) :=
    FiniteProbabilityMass.rpow_one_third_nonneg hτ0
  have hscale_source :
      C₀ * τ ^ (1 / 3 : ℝ)
        ≤ C₀ * (A ^ d * τ ^ (1 / 3 : ℝ)) := by
    exact mul_le_mul_of_nonneg_left (by nlinarith) hC₀
  have hscale_approx :
      6 * (k : ℝ) * τ ^ (1 / 3 : ℝ)
        ≤ 6 * (k : ℝ) * (A ^ d * τ ^ (1 / 3 : ℝ)) := by
    have hnonneg : 0 ≤ 6 * (k : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by nlinarith) hnonneg
  have hraw :
      R.gaussianZetaMean
        ≤ L * (A ^ d * τ ^ (1 / 3 : ℝ)) +
          M * Real.exp (-γ * d) := by
    calc
      R.gaussianZetaMean
          ≤ R.gaussianSmoothZetaMean lam +
              6 * (k : ℝ) * lam ^ (2 : ℕ) := happrox
      _ ≤ C₀ * τ ^ (1 / 3 : ℝ) +
            C₁ * A ^ d * τ ^ (1 / 3 : ℝ) +
            M * Real.exp (-γ * d) +
            6 * (k : ℝ) * τ ^ (1 / 3 : ℝ) := by
            nlinarith
      _ ≤ C₀ * (A ^ d * τ ^ (1 / 3 : ℝ)) +
            C₁ * A ^ d * τ ^ (1 / 3 : ℝ) +
            M * Real.exp (-γ * d) +
            6 * (k : ℝ) * (A ^ d * τ ^ (1 / 3 : ℝ)) := by
            linarith
      _ = L * (A ^ d * τ ^ (1 / 3 : ℝ)) +
            M * Real.exp (-γ * d) := by
            dsimp [L]
            ring
  have hlow :
      A ^ d * τ ^ (1 / 3 : ℝ)
        ≤ τ ^ ((1 / 6 : ℝ) * γ / K) := by
    simpa [d] using
      lowDegreeError_smoothedTruncationPowerDegree_le_no_prefactor
        (A := A) (K := K) hA hK γ τ hγ0 hγ1 hτ0 hτhalf
  have hscaled :
      L * (A ^ d * τ ^ (1 / 3 : ℝ))
        ≤ L * τ ^ ((1 / 6 : ℝ) * γ / K) :=
    mul_le_mul_of_nonneg_left hlow hL
  have htail :
      Real.exp (-γ * d) ≤
        Ctail * τ ^ ((1 / 6 : ℝ) * γ / K) := by
    simpa [d] using htail_power γ τ hγ0 hγ1 hτ0 hτhalf
  have hpow_nonneg : 0 ≤ τ ^ ((1 / 6 : ℝ) * γ / K) := by
    positivity
  calc
    R.gaussianZetaMean
        ≤ L * (A ^ d * τ ^ (1 / 3 : ℝ)) +
            M * Real.exp (-γ * d) := hraw
    _ ≤ L * τ ^ ((1 / 6 : ℝ) * γ / K) +
          M * (Ctail * τ ^ ((1 / 6 : ℝ) * γ / K)) := by
          nlinarith
    _ = (L + M * Ctail) * τ ^ ((1 / 6 : ℝ) * γ / K) := by
          ring
    _ ≤ C * τ ^ ((1 / 6 : ℝ) * γ / K) := by
          dsimp [C]
          nlinarith

/--
The bound of
`exists_forall_dim_gaussianZetaMean_le_powerLaw_uniformConstant_of_smooth_bound_expTail_oneSix`
with the explicit constant `C = 6k + C₀ + C₁ + M e + 1`.
-/
theorem forall_dim_gaussianZetaMean_le_powerLaw_uniformConstant_explicit_of_smooth_bound_expTail_oneSix
    {A K C₀ C₁ M : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M) :
      ∀ {n m : ℕ} (Q : VectorMultilinearCoefficientModel n m k) (γ τ : ℝ),
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree (1 / 6) K τ
        (∀ lam : ℝ, 0 < lam →
          (Q.lowDegreePart d).gaussianSmoothZetaMean lam
            ≤ C₀ * lam ^ (2 : ℕ) +
              C₁ * A ^ d * ((1 / lam) * Real.sqrt τ) +
              M * Real.exp (-γ * d)) →
        (Q.lowDegreePart d).gaussianZetaMean ≤
          (6 * (k : ℝ) + C₀ + C₁ + M * Real.exp 1 + 1) *
            τ ^ ((1 / 6 : ℝ) * γ / K) := by
  intro n m Q γ τ hγ0 hγ1 hτ0 hτhalf d hsmooth
  let L : ℝ := 6 * (k : ℝ) + C₀ + C₁
  have hL : 0 ≤ L := by
    dsimp [L]
    positivity
  have hKpos : 0 < K := by
    have hlogA : 0 < Real.log A := Real.log_pos hA
    linarith
  let R : VectorMultilinearCoefficientModel n m k := Q.lowDegreePart d
  let lam : ℝ := τ ^ (1 / 6 : ℝ)
  have hlam : 0 < lam := by
    dsimp [lam]
    positivity
  have hlamsq : lam ^ (2 : ℕ) = τ ^ (1 / 3 : ℝ) := by
    dsimp [lam]
    exact FiniteProbabilityMass.rpow_one_six_sq hτ0
  have hlaminv : (1 / lam) * Real.sqrt τ = τ ^ (1 / 3 : ℝ) := by
    dsimp [lam]
    exact FiniteProbabilityMass.inv_rpow_one_six_mul_sqrt hτ0
  have happrox_abs :
      |R.gaussianZetaMean - R.gaussianSmoothZetaMean lam|
        ≤ 6 * (k : ℝ) * lam ^ (2 : ℕ) :=
    R.abs_gaussianZetaMean_sub_gaussianSmoothZetaMean_le hlam
  have happrox :
      R.gaussianZetaMean
        ≤ R.gaussianSmoothZetaMean lam + 6 * (k : ℝ) * lam ^ (2 : ℕ) := by
    have hle_abs :
        R.gaussianZetaMean - R.gaussianSmoothZetaMean lam
          ≤ |R.gaussianZetaMean - R.gaussianSmoothZetaMean lam| :=
      le_abs_self _
    linarith
  have hsmooth_lam :
      R.gaussianSmoothZetaMean lam
        ≤ C₀ * τ ^ (1 / 3 : ℝ) +
          C₁ * A ^ d * τ ^ (1 / 3 : ℝ) +
          M * Real.exp (-γ * d) := by
    have h := hsmooth lam hlam
    have hlaminv' : lam⁻¹ * Real.sqrt τ = τ ^ (1 / 3 : ℝ) := by
      simpa [one_div] using hlaminv
    simpa [R, hlamsq, hlaminv'] using h
  have hApow : 1 ≤ A ^ d :=
    FiniteProbabilityMass.one_le_pow_of_one_le (le_of_lt hA) d
  have hτpow : 0 ≤ τ ^ (1 / 3 : ℝ) :=
    FiniteProbabilityMass.rpow_one_third_nonneg hτ0
  have hscale_source :
      C₀ * τ ^ (1 / 3 : ℝ)
        ≤ C₀ * (A ^ d * τ ^ (1 / 3 : ℝ)) := by
    exact mul_le_mul_of_nonneg_left (by nlinarith) hC₀
  have hscale_approx :
      6 * (k : ℝ) * τ ^ (1 / 3 : ℝ)
        ≤ 6 * (k : ℝ) * (A ^ d * τ ^ (1 / 3 : ℝ)) := by
    have hnonneg : 0 ≤ 6 * (k : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by nlinarith) hnonneg
  have hraw :
      R.gaussianZetaMean
        ≤ L * (A ^ d * τ ^ (1 / 3 : ℝ)) +
          M * Real.exp (-γ * d) := by
    calc
      R.gaussianZetaMean
          ≤ R.gaussianSmoothZetaMean lam +
              6 * (k : ℝ) * lam ^ (2 : ℕ) := happrox
      _ ≤ C₀ * τ ^ (1 / 3 : ℝ) +
            C₁ * A ^ d * τ ^ (1 / 3 : ℝ) +
            M * Real.exp (-γ * d) +
            6 * (k : ℝ) * τ ^ (1 / 3 : ℝ) := by
            nlinarith
      _ ≤ C₀ * (A ^ d * τ ^ (1 / 3 : ℝ)) +
            C₁ * A ^ d * τ ^ (1 / 3 : ℝ) +
            M * Real.exp (-γ * d) +
            6 * (k : ℝ) * (A ^ d * τ ^ (1 / 3 : ℝ)) := by
            linarith
      _ = L * (A ^ d * τ ^ (1 / 3 : ℝ)) +
            M * Real.exp (-γ * d) := by
            dsimp [L]
            ring
  have hlow :
      A ^ d * τ ^ (1 / 3 : ℝ)
        ≤ τ ^ ((1 / 6 : ℝ) * γ / K) := by
    simpa [d] using
      lowDegreeError_smoothedTruncationPowerDegree_le_no_prefactor
        (A := A) (K := K) hA hK γ τ hγ0 hγ1 hτ0 hτhalf
  have hscaled :
      L * (A ^ d * τ ^ (1 / 3 : ℝ))
        ≤ L * τ ^ ((1 / 6 : ℝ) * γ / K) :=
    mul_le_mul_of_nonneg_left hlow hL
  have htail :
      Real.exp (-γ * d) ≤
        Real.exp 1 * τ ^ ((1 / 6 : ℝ) * γ / K) := by
    simpa [d] using
      exp_neg_gamma_smoothedTruncationPowerDegree_le_exp_one
        (K := K) (c := (1 / 6 : ℝ)) hKpos (by norm_num)
        γ τ hγ0 hγ1 hτ0 hτhalf
  have hpow_nonneg : 0 ≤ τ ^ ((1 / 6 : ℝ) * γ / K) := by
    positivity
  calc
    R.gaussianZetaMean
        ≤ L * (A ^ d * τ ^ (1 / 3 : ℝ)) +
            M * Real.exp (-γ * d) := hraw
    _ ≤ L * τ ^ ((1 / 6 : ℝ) * γ / K) +
          M * (Real.exp 1 * τ ^ ((1 / 6 : ℝ) * γ / K)) := by
          nlinarith
    _ =
        (6 * (k : ℝ) + C₀ + C₁ + M * Real.exp 1) *
          τ ^ ((1 / 6 : ℝ) * γ / K) := by
          dsimp [L]
          ring
    _ ≤
        (6 * (k : ℝ) + C₀ + C₁ + M * Real.exp 1 + 1) *
          τ ^ ((1 / 6 : ℝ) * γ / K) := by
          nlinarith

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
