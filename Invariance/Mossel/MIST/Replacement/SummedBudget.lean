import Invariance.Mossel.CJ.AlphaFactorAbsorption
import Invariance.Mossel.MIST.Replacement.HeadEndpoint

/-!
# Summed zeta budgets for the Gaussian MIST replacement

The one-coordinate finite-to-Gaussian `ζ` estimates produce a cubic influence
budget at the replaced coordinate. In the proof of Theorem 6.3 (Majority is Stablest, MIST) of
Mossel, *Gaussian bounds for noise correlation of functions*, these one-coordinate budgets are
summed over the ordered hybrid chain. The dimension-free estimate is

`sum_i Inf_i^{≤d}(Q) sqrt(Inf_i^{≤d}(Q)) ≤ d sqrt(τ)`

under low influence and unit low-degree variance.  This file records that
estimate and the corresponding exponential absorption for the smooth `ζ`
replacement budget.
-/

namespace Invariance.Mossel

open scoped BigOperators


noncomputable section

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ}

/--
Low-degree-variance form of the standard summed influence estimate.

This is the dimension-free summation line needed after one-coordinate
finite-to-Gaussian `ζ` replacement: the sum over coordinates costs `d`, not
the number of coordinates.
-/
theorem sum_lowDegreeInfluence_mul_sqrt_le_degree_mul_sqrt_tau_of_lowDegreeVariance_le_one
    (Q : VectorMultilinearCoefficientModel n m k)
    {τ : ℝ} (d : ℕ)
    (hsmall : ∀ i : Fin n, Q.lowDegreeInfluence d i ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1) :
    (∑ i : Fin n,
        Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i))
      ≤ (d : ℝ) * Real.sqrt τ := by
  let R := Q.lowDegreePart d
  have hsmallR : ∀ i : Fin n, R.lowDegreeInfluence d i ≤ τ := by
    intro i
    rw [show R.lowDegreeInfluence d i = Q.lowDegreeInfluence d i by
      exact Q.lowDegreeInfluence_lowDegreePart_eq d i]
    exact hsmall i
  have hvarR : R.variance ≤ 1 := by
    rw [show R.variance = Q.lowDegreeVariance d by
      exact Q.variance_lowDegreePart_eq d]
    exact hvar
  have hbase :=
    R.sum_lowDegreeInfluence_mul_sqrt_le_degree_mul_sqrt_tau_of_variance_le_one
      d hsmallR hvarR
  simpa [R, Q.lowDegreeInfluence_lowDegreePart_eq d] using hbase

end VectorMultilinearCoefficientModel

/-- Scalar prefactor in the summed Gaussian-block `ζ` replacement budget. -/
def gaussianBlockZetaCjPrefactor (k : ℕ) : ℝ :=
  3 * (40 / 6) * (k : ℝ)

/-- Absorbed exponential base for the summed Gaussian-block `ζ` budget. -/
def gaussianBlockZetaCjAbsorbBase (α : ℝ) (k : ℕ) : ℝ :=
  2 * max (gaussianBlockZetaCjPrefactor k) 1 *
    max (propBddCjAlphaBase α) 1

theorem one_lt_gaussianBlockZetaCjAbsorbBase (α : ℝ) (k : ℕ) :
    1 < gaussianBlockZetaCjAbsorbBase α k := by
  exact one_lt_cjAbsorbBase α (gaussianBlockZetaCjPrefactor k)

/--
Absorb the summed Gaussian-block `ζ` prefactor
`3 * (40/6) * k * d * propBddCjAlphaFactor α d` into one exponential base.
-/
theorem gaussianBlockZetaCjPrefactor_propBdd_le_absorbBase_pow
    (α : ℝ) (k d : ℕ) :
    gaussianBlockZetaCjPrefactor k * (d : ℝ) *
        propBddCjAlphaFactor α d
      ≤ gaussianBlockZetaCjAbsorbBase α k ^ d := by
  have h :=
    cjLinearPrefactor_propBdd_le_absorbBase_pow
      (α := α) (C := gaussianBlockZetaCjPrefactor k) d
  simpa [gaussianBlockZetaCjAbsorbBase] using h

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ}

/--
The summed smooth-`ζ` influence budget of the block replacement Taylor estimates:
`(40 / λ) / 6 · 3 k · propBddCjAlphaFactor α d · ∑_i Inf_i^{≤d}(Q) sqrt(Inf_i^{≤d}(Q))`.
-/
def summedGaussianBlockZetaInfluenceBudget
    (Q : VectorMultilinearCoefficientModel n m k)
    (α lam : ℝ) (d : ℕ) : ℝ :=
  (40 / lam) / 6 *
    (3 * ((k : ℝ) * propBddCjAlphaFactor α d *
      (∑ i : Fin n,
        Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i))))

/--
Summed block budget at the paper's scale.  Low influence and unit low-degree variance
turn the full ordered-hybrid cubic budget into `A^d λ^{-1} sqrt τ`, with no
dimension dependence.
-/
theorem summedGaussianBlockZetaInfluenceBudget_le_absorbBase_pow
    (Q : VectorMultilinearCoefficientModel n m k)
    {α τ lam : ℝ} (hlam : 0 < lam) (d : ℕ)
    (hsmall : ∀ i : Fin n, Q.lowDegreeInfluence d i ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1) :
    Q.summedGaussianBlockZetaInfluenceBudget α lam d
      ≤ gaussianBlockZetaCjAbsorbBase α k ^ d *
          ((1 / lam) * Real.sqrt τ) := by
  let S : ℝ :=
    ∑ i : Fin n,
      Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)
  have hS : S ≤ (d : ℝ) * Real.sqrt τ := by
    simpa [S] using
      Q.sum_lowDegreeInfluence_mul_sqrt_le_degree_mul_sqrt_tau_of_lowDegreeVariance_le_one
        d hsmall hvar
  have hprop : 0 ≤ propBddCjAlphaFactor α d := by
    rw [propBddCjAlphaFactor_eq_base_pow]
    exact pow_nonneg propBddCjAlphaBase_nonneg d
  have hpref : 0 ≤ (40 / lam) / 6 * (3 * ((k : ℝ) * propBddCjAlphaFactor α d)) := by
    positivity
  have hbudget_to_linear :
      Q.summedGaussianBlockZetaInfluenceBudget α lam d
        ≤
      (40 / lam) / 6 *
        (3 * ((k : ℝ) * propBddCjAlphaFactor α d *
          ((d : ℝ) * Real.sqrt τ))) := by
    have hinner :
        (k : ℝ) * propBddCjAlphaFactor α d * S
          ≤
        (k : ℝ) * propBddCjAlphaFactor α d *
          ((d : ℝ) * Real.sqrt τ) := by
      exact mul_le_mul_of_nonneg_left hS
        (mul_nonneg (Nat.cast_nonneg k) hprop)
    have hthree :
        3 * ((k : ℝ) * propBddCjAlphaFactor α d * S)
          ≤
        3 * ((k : ℝ) * propBddCjAlphaFactor α d *
          ((d : ℝ) * Real.sqrt τ)) := by
      exact mul_le_mul_of_nonneg_left hinner (by norm_num)
    dsimp [summedGaussianBlockZetaInfluenceBudget, S]
    exact mul_le_mul_of_nonneg_left hthree (by positivity)
  have habsorb :=
    gaussianBlockZetaCjPrefactor_propBdd_le_absorbBase_pow α k d
  have hscale : 0 ≤ (1 / lam) * Real.sqrt τ := by
    positivity
  calc
    Q.summedGaussianBlockZetaInfluenceBudget α lam d
        ≤
      (40 / lam) / 6 *
        (3 * ((k : ℝ) * propBddCjAlphaFactor α d *
          ((d : ℝ) * Real.sqrt τ))) := hbudget_to_linear
    _ =
      (gaussianBlockZetaCjPrefactor k * (d : ℝ) *
          propBddCjAlphaFactor α d) *
        ((1 / lam) * Real.sqrt τ) := by
        unfold gaussianBlockZetaCjPrefactor
        ring
    _ ≤
      gaussianBlockZetaCjAbsorbBase α k ^ d *
        ((1 / lam) * Real.sqrt τ) := by
        exact mul_le_mul_of_nonneg_right habsorb hscale

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
