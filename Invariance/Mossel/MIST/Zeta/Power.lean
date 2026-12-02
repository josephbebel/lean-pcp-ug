import Invariance.Mossel.MIST.Zeta.Approximation
import Invariance.Mossel.SmoothedTruncation.PowerLaw

/-!
# Power-law bound for the Gaussian `ζ` mean from smooth `ζ_λ` bounds

This file carries out the optimization over the smoothing scale `λ` and the choice of degree
cutoff used in the proof of Theorem 6.3 of Mossel, "Gaussian bounds for noise correlation of
functions" (a Majority Is Stablest type bound, abbreviated MIST in module names). Suppose the
Gaussian mean of the smoothed truncation `ζ_λ` of the degree-`≤ d` part of a vector multilinear
polynomial is at most `C₀ λ² + C₁ A^d λ⁻¹ √τ` (plus, in the last version, `M e^(-γ d)`), as the
invariance principle (Theorem 4.1, called CJ in Lean names) provides. Comparing `ζ` with `ζ_λ`
(`abs_gaussianZetaMean_sub_gaussianSmoothZetaMean_le`), taking `λ = τ^(1/6)` and the cutoff
`d = ⌊c log(1/τ) / K⌋` with `K ≥ log A + 1` gives the power law `C τ^(cγ/K)` for the Gaussian
mean of `ζ`.

## Main results

* `lowDegree_gaussianZetaMean_le_raw_power_of_gaussianSmoothZetaMean_bound_with_lambda_sq`: the
  bound `(6k + C₀ + C₁) A^d τ^(1/3)` at a fixed degree `d`.
* `exists_gaussianZetaMean_le_powerLaw_of_gaussianSmoothZetaMean_bound_with_lambda_sq`: the power
  law for some cutoff constant `c > 0`.
* `exists_gaussianZetaMean_le_powerLaw_of_gaussianSmoothZetaMean_bound_with_lambda_sq_oneSix` and
  its `expTail` variant: the power law with the cutoff constant `c = 1/6`.
-/

namespace Invariance.Mossel

open MeasureTheory

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ}

/--
There are `c, C > 0` such that, for every `k`-dimensional vector multilinear coefficient model
`Q`, `0 < γ < 1` and `0 < τ < 1/2`: if, with `d = ⌊c log(1/τ) / K⌋`, the Gaussian `ζ_λ` mean of
`Q.lowDegreePart d` is at most `C₁ A^d λ⁻¹ √τ` for every `λ > 0`, then its Gaussian `ζ` mean is
at most `C τ^(cγ/K)`.

This is the Gaussian counterpart of the low-degree `ζ` approximation step in the proof of
Theorem 4.2; the smooth bound is the hypothesis, and the proof only optimizes over `λ` and `d`.
-/
theorem exists_gaussianZetaMean_le_powerLaw_of_gaussianSmoothZetaMean_bound
    {A K C₁ : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hC₁ : 0 ≤ C₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (Q : VectorMultilinearCoefficientModel n m k) (γ τ : ℝ),
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        (∀ lam : ℝ, 0 < lam →
          (Q.lowDegreePart d).gaussianSmoothZetaMean lam
            ≤ C₁ * A ^ d * ((1 / lam) * Real.sqrt τ)) →
        (Q.lowDegreePart d).gaussianZetaMean ≤
          C * τ ^ (c * γ / K) := by
  let L : ℝ := 6 * (k : ℝ) + C₁
  have hL : 0 ≤ L := by
    dsimp [L]
    positivity
  rcases
      smoothedTruncationRawErrorWithCoeffsExponentTailCoeff_le_powerLaw
        (A := A) (K := K) (L := L) (M := 0) (β := (1 / 3 : ℝ))
        hA hK hL (by norm_num) (by norm_num) with
    ⟨c, C, hc, hC, hpower⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro Q γ τ hγ0 hγ1 hτ0 hτhalf d hsmooth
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
        ≤ C₁ * A ^ d * τ ^ (1 / 3 : ℝ) := by
    have h := hsmooth lam hlam
    have hlaminv' : lam⁻¹ * Real.sqrt τ = τ ^ (1 / 3 : ℝ) := by
      simpa [one_div] using hlaminv
    simpa [R, hlaminv'] using h
  have hApow : 1 ≤ A ^ d :=
    FiniteProbabilityMass.one_le_pow_of_one_le (le_of_lt hA) d
  have hτpow : 0 ≤ τ ^ (1 / 3 : ℝ) :=
    FiniteProbabilityMass.rpow_one_third_nonneg hτ0
  have hscale :
      6 * (k : ℝ) * τ ^ (1 / 3 : ℝ)
        ≤ 6 * (k : ℝ) * (A ^ d * τ ^ (1 / 3 : ℝ)) := by
    have hnonneg : 0 ≤ 6 * (k : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by nlinarith) hnonneg
  have hraw :
      R.gaussianZetaMean ≤ L * (A ^ d * τ ^ (1 / 3 : ℝ)) := by
    calc
      R.gaussianZetaMean
          ≤ R.gaussianSmoothZetaMean lam +
              6 * (k : ℝ) * lam ^ (2 : ℕ) := happrox
      _ ≤ C₁ * A ^ d * τ ^ (1 / 3 : ℝ) +
            6 * (k : ℝ) * τ ^ (1 / 3 : ℝ) := by
            nlinarith
      _ ≤ C₁ * A ^ d * τ ^ (1 / 3 : ℝ) +
            6 * (k : ℝ) * (A ^ d * τ ^ (1 / 3 : ℝ)) := by
            linarith
      _ = L * (A ^ d * τ ^ (1 / 3 : ℝ)) := by
            dsimp [L]
            ring
  have hpow :
      L * (A ^ d * τ ^ (1 / 3 : ℝ)) + 0 * Real.exp (-γ * d)
        ≤ C * τ ^ (c * γ / K) := by
    simpa [d] using hpower γ τ hγ0 hγ1 hτ0 hτhalf
  exact hraw.trans (by simpa using hpow)

/--
The bound of `exists_gaussianZetaMean_le_powerLaw_of_gaussianSmoothZetaMean_bound` when the smooth
bound has the additional term `C₀ λ²`: there are `c, C > 0` such that, with
`d = ⌊c log(1/τ) / K⌋`, `E[ζ_λ] ≤ C₀ λ² + C₁ A^d λ⁻¹ √τ` for all `λ > 0` implies
`E[ζ] ≤ C τ^(cγ/K)` for the Gaussian means of `Q.lowDegreePart d`.

The term `C₀ λ²` is the smoothing error on the finite source side, and `C₁ A^d λ⁻¹ √τ` the error
of replacing the finite source by Gaussian inputs. At `λ = τ^(1/6)` both are of order
`A^d τ^(1/3)`.
-/
theorem exists_gaussianZetaMean_le_powerLaw_of_gaussianSmoothZetaMean_bound_with_lambda_sq
    {A K C₀ C₁ : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (Q : VectorMultilinearCoefficientModel n m k) (γ τ : ℝ),
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        (∀ lam : ℝ, 0 < lam →
          (Q.lowDegreePart d).gaussianSmoothZetaMean lam
            ≤ C₀ * lam ^ (2 : ℕ) +
              C₁ * A ^ d * ((1 / lam) * Real.sqrt τ)) →
        (Q.lowDegreePart d).gaussianZetaMean ≤
          C * τ ^ (c * γ / K) := by
  let L : ℝ := 6 * (k : ℝ) + C₀ + C₁
  have hL : 0 ≤ L := by
    dsimp [L]
    positivity
  rcases
      smoothedTruncationRawErrorWithCoeffsExponentTailCoeff_le_powerLaw
        (A := A) (K := K) (L := L) (M := 0) (β := (1 / 3 : ℝ))
        hA hK hL (by norm_num) (by norm_num) with
    ⟨c, C, hc, hC, hpower⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro Q γ τ hγ0 hγ1 hτ0 hτhalf d hsmooth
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
          C₁ * A ^ d * τ ^ (1 / 3 : ℝ) := by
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
      R.gaussianZetaMean ≤ L * (A ^ d * τ ^ (1 / 3 : ℝ)) := by
    calc
      R.gaussianZetaMean
          ≤ R.gaussianSmoothZetaMean lam +
              6 * (k : ℝ) * lam ^ (2 : ℕ) := happrox
      _ ≤ C₀ * τ ^ (1 / 3 : ℝ) +
            C₁ * A ^ d * τ ^ (1 / 3 : ℝ) +
            6 * (k : ℝ) * τ ^ (1 / 3 : ℝ) := by
            nlinarith
      _ ≤ C₀ * (A ^ d * τ ^ (1 / 3 : ℝ)) +
            C₁ * A ^ d * τ ^ (1 / 3 : ℝ) +
            6 * (k : ℝ) * (A ^ d * τ ^ (1 / 3 : ℝ)) := by
            linarith
      _ = L * (A ^ d * τ ^ (1 / 3 : ℝ)) := by
            dsimp [L]
            ring
  have hpow :
      L * (A ^ d * τ ^ (1 / 3 : ℝ)) + 0 * Real.exp (-γ * d)
        ≤ C * τ ^ (c * γ / K) := by
    simpa [d] using hpower γ τ hγ0 hγ1 hτ0 hτhalf
  exact hraw.trans (by simpa using hpow)

/--
If the Gaussian `ζ_λ` mean of `Q.lowDegreePart d` is at most `C₀ λ² + C₁ A^d λ⁻¹ √τ` for every
`λ > 0`, then its Gaussian `ζ` mean is at most `(6k + C₀ + C₁) A^d τ^(1/3)`. The proof takes
`λ = τ^(1/6)`. This is the bound at a fixed degree `d`, before `d` is chosen as a function of `τ`.
-/
theorem lowDegree_gaussianZetaMean_le_raw_power_of_gaussianSmoothZetaMean_bound_with_lambda_sq
    {A C₀ C₁ : ℝ} (hA : 1 < A) (hC₀ : 0 ≤ C₀)
    (Q : VectorMultilinearCoefficientModel n m k) {τ : ℝ} (hτ0 : 0 < τ)
    (d : ℕ)
    (hsmooth : ∀ lam : ℝ, 0 < lam →
      (Q.lowDegreePart d).gaussianSmoothZetaMean lam
        ≤ C₀ * lam ^ (2 : ℕ) +
          C₁ * A ^ d * ((1 / lam) * Real.sqrt τ)) :
    (Q.lowDegreePart d).gaussianZetaMean
      ≤ (6 * (k : ℝ) + C₀ + C₁) *
        (A ^ d * τ ^ (1 / 3 : ℝ)) := by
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
          C₁ * A ^ d * τ ^ (1 / 3 : ℝ) := by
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
  calc
    R.gaussianZetaMean
        ≤ R.gaussianSmoothZetaMean lam +
            6 * (k : ℝ) * lam ^ (2 : ℕ) := happrox
    _ ≤ C₀ * τ ^ (1 / 3 : ℝ) +
          C₁ * A ^ d * τ ^ (1 / 3 : ℝ) +
          6 * (k : ℝ) * τ ^ (1 / 3 : ℝ) := by
          nlinarith
    _ ≤ C₀ * (A ^ d * τ ^ (1 / 3 : ℝ)) +
          C₁ * A ^ d * τ ^ (1 / 3 : ℝ) +
          6 * (k : ℝ) * (A ^ d * τ ^ (1 / 3 : ℝ)) := by
          linarith
    _ = (6 * (k : ℝ) + C₀ + C₁) *
          (A ^ d * τ ^ (1 / 3 : ℝ)) := by
          ring

/--
The bound of
`exists_gaussianZetaMean_le_powerLaw_of_gaussianSmoothZetaMean_bound_with_lambda_sq` with the
cutoff constant fixed to `c = 1/6`: there is `C > 0` such that, with
`d = ⌊(1/6) log(1/τ) / K⌋`, `E[ζ_λ] ≤ C₀ λ² + C₁ A^d λ⁻¹ √τ` for all `λ > 0` implies
`E[ζ] ≤ C τ^(γ/(6K))`. The smooth bound is then needed only at this one cutoff.
-/
theorem exists_gaussianZetaMean_le_powerLaw_of_gaussianSmoothZetaMean_bound_with_lambda_sq_oneSix
    {A K C₀ C₁ : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Q : VectorMultilinearCoefficientModel n m k) (γ τ : ℝ),
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree (1 / 6) K τ
        (∀ lam : ℝ, 0 < lam →
          (Q.lowDegreePart d).gaussianSmoothZetaMean lam
            ≤ C₀ * lam ^ (2 : ℕ) +
              C₁ * A ^ d * ((1 / lam) * Real.sqrt τ)) →
        (Q.lowDegreePart d).gaussianZetaMean ≤
          C * τ ^ ((1 / 6 : ℝ) * γ / K) := by
  let L : ℝ := 6 * (k : ℝ) + C₀ + C₁
  let C : ℝ := L * A + 1
  have hL : 0 ≤ L := by
    dsimp [L]
    positivity
  have hC : 0 < C := by
    have hApos : 0 < A := lt_trans zero_lt_one hA
    have hLA : 0 ≤ L * A := mul_nonneg hL hApos.le
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro Q γ τ hγ0 hγ1 hτ0 hτhalf d hsmooth
  have hraw :
      (Q.lowDegreePart d).gaussianZetaMean
        ≤ L * (A ^ d * τ ^ (1 / 3 : ℝ)) := by
    simpa [L] using
      lowDegree_gaussianZetaMean_le_raw_power_of_gaussianSmoothZetaMean_bound_with_lambda_sq
        (A := A) (C₀ := C₀) (C₁ := C₁) hA hC₀ Q hτ0 d hsmooth
  have hlow :
      A ^ d * τ ^ (1 / 3 : ℝ)
        ≤ A * τ ^ ((1 / 6 : ℝ) * γ / K) := by
    simpa [d] using
      lowDegreeError_smoothedTruncationPowerDegree_le
        (A := A) (K := K) hA hK γ τ hγ0 hγ1 hτ0 hτhalf
  have hscaled :
      L * (A ^ d * τ ^ (1 / 3 : ℝ))
        ≤ L * (A * τ ^ ((1 / 6 : ℝ) * γ / K)) :=
    mul_le_mul_of_nonneg_left hlow hL
  have hpow_nonneg : 0 ≤ τ ^ ((1 / 6 : ℝ) * γ / K) := by
    positivity
  calc
    (Q.lowDegreePart d).gaussianZetaMean
        ≤ L * (A ^ d * τ ^ (1 / 3 : ℝ)) := hraw
    _ ≤ L * (A * τ ^ ((1 / 6 : ℝ) * γ / K)) := hscaled
    _ = (L * A) * τ ^ ((1 / 6 : ℝ) * γ / K) := by
          ring
    _ ≤ C * τ ^ ((1 / 6 : ℝ) * γ / K) := by
          dsimp [C]
          nlinarith

/--
The bound of
`exists_gaussianZetaMean_le_powerLaw_of_gaussianSmoothZetaMean_bound_with_lambda_sq_oneSix` when
the smooth bound also has an exponential high-degree tail term: there is `C > 0` such that, with
`d = ⌊(1/6) log(1/τ) / K⌋`, `E[ζ_λ] ≤ C₀ λ² + C₁ A^d λ⁻¹ √τ + M e^(-γ d)` for all `λ > 0` implies
`E[ζ] ≤ C τ^(γ/(6K))`.

The tail term arises when the high-degree part of the finite source is bounded by the Bonami
tail estimate before the replacement errors are summed.
-/
theorem exists_gaussianZetaMean_le_powerLaw_of_gaussianSmoothZetaMean_bound_with_lambda_sq_expTail_oneSix
    {A K C₀ C₁ M : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Q : VectorMultilinearCoefficientModel n m k) (γ τ : ℝ),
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
  let C : ℝ := L * A + M * Ctail + 1
  have hC : 0 < C := by
    have hApos : 0 < A := lt_trans zero_lt_one hA
    have hLA : 0 ≤ L * A := mul_nonneg hL hApos.le
    have hMC : 0 ≤ M * Ctail := mul_nonneg hM hCtail.le
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro Q γ τ hγ0 hγ1 hτ0 hτhalf d hsmooth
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
        ≤ A * τ ^ ((1 / 6 : ℝ) * γ / K) := by
    simpa [d] using
      lowDegreeError_smoothedTruncationPowerDegree_le
        (A := A) (K := K) hA hK γ τ hγ0 hγ1 hτ0 hτhalf
  have hlowL :
      L * (A ^ d * τ ^ (1 / 3 : ℝ))
        ≤ L * (A * τ ^ ((1 / 6 : ℝ) * γ / K)) :=
    mul_le_mul_of_nonneg_left hlow hL
  have htail :
      Real.exp (-γ * d)
        ≤ Ctail * τ ^ ((1 / 6 : ℝ) * γ / K) := by
    simpa [d] using htail_power γ τ hγ0 hγ1 hτ0 hτhalf
  have htailM :
      M * Real.exp (-γ * d)
        ≤ M * (Ctail * τ ^ ((1 / 6 : ℝ) * γ / K)) :=
    mul_le_mul_of_nonneg_left htail hM
  have hpow_nonneg : 0 ≤ τ ^ ((1 / 6 : ℝ) * γ / K) := by
    positivity
  calc
    R.gaussianZetaMean
        ≤ L * (A ^ d * τ ^ (1 / 3 : ℝ)) +
          M * Real.exp (-γ * d) := hraw
    _ ≤ L * (A * τ ^ ((1 / 6 : ℝ) * γ / K)) +
          M * (Ctail * τ ^ ((1 / 6 : ℝ) * γ / K)) := by
          linarith
    _ = (L * A + M * Ctail) *
          τ ^ ((1 / 6 : ℝ) * γ / K) := by
          ring
    _ ≤ C * τ ^ ((1 / 6 : ℝ) * γ / K) := by
          dsimp [C]
          nlinarith

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
