import Invariance.Mossel.CJ.ScalarTaylor

/-!
# Gaussian scalar Taylor remainders for MIST

`Invariance.Mossel.CJ.ScalarTaylor` proves the scalar Taylor remainder estimates of the
finite-source invariance principle for finite probability masses. The Gaussian coefficient target in the proof of Theorem 6.3 (Majority is
Stablest, MIST) of Mossel, *Gaussian bounds for noise correlation of functions*, needs the same
estimate under the standard Gaussian product measure. This file proves that Gaussian version with
explicit integrability hypotheses, which the coefficient-polynomial instantiations discharge
directly.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory


noncomputable section

/--
Gaussian expectation version of the coordinatewise scalar Taylor remainder,
with a diagonal cubic moment budget.

The explicit integrability hypotheses are part of the statement: the MIST
target instantiations use this only for finite Gaussian coefficient
polynomials composed with the smooth zeta patch, where these facts are
concrete polynomial-growth conditions.
-/
theorem abs_gaussianMean_smoothSum_add_sub_gaussianMean_scalarTaylor_le_diagonal
    {N k : ℕ} {ψ : ℝ → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ 3 ψ)
    (hM : ∀ x : ℝ, |iteratedDeriv 3 ψ x| ≤ M)
    (base inc : (Fin N → ℝ) → Fin k → ℝ)
    (hsmooth_int :
      Integrable
        (fun z : Fin N → ℝ => ∑ j : Fin k, ψ (base z j + inc z j))
        (gaussianPi N))
    (hlow_int :
      Integrable
        (fun z : Fin N → ℝ => scalarTaylor2Sum ψ (base z) (inc z))
        (gaussianPi N))
    (hcube_int : ∀ j : Fin k,
      Integrable (fun z : Fin N → ℝ => |inc z j| ^ (3 : ℕ)) (gaussianPi N)) :
    |gaussianMean N
        (fun z : Fin N → ℝ => ∑ j : Fin k, ψ (base z j + inc z j)) -
      gaussianMean N
        (fun z : Fin N → ℝ => scalarTaylor2Sum ψ (base z) (inc z))|
      ≤
    M / 6 * ∑ j : Fin k,
      gaussianMean N (fun z : Fin N → ℝ => |inc z j| ^ (3 : ℕ)) := by
  let μ := gaussianPi N
  let smooth : (Fin N → ℝ) → ℝ :=
    fun z => ∑ j : Fin k, ψ (base z j + inc z j)
  let low : (Fin N → ℝ) → ℝ :=
    fun z => scalarTaylor2Sum ψ (base z) (inc z)
  let cube : (Fin N → ℝ) → ℝ :=
    fun z => ∑ j : Fin k, |inc z j| ^ (3 : ℕ)
  have hdiff_int : Integrable (fun z : Fin N → ℝ => smooth z - low z) μ :=
    hsmooth_int.sub hlow_int
  have hcube_sum_int : Integrable cube μ := by
    exact integrable_finsetSum
      (s := (Finset.univ : Finset (Fin k)))
      (f := fun j z => |inc z j| ^ (3 : ℕ))
      (by
        intro j _hj
        exact hcube_int j)
  have hbound_int : Integrable (fun z : Fin N → ℝ => M / 6 * cube z) μ :=
    hcube_sum_int.const_mul (M / 6)
  have hpoint :
      ∀ z : Fin N → ℝ, |smooth z - low z| ≤ M / 6 * cube z := by
    intro z
    exact abs_sum_smooth_add_sub_scalarTaylor2Sum_le_diagonal
      hψ hM (base z) (inc z)
  have hmean_eq :
      gaussianMean N smooth - gaussianMean N low =
        ∫ z : Fin N → ℝ, smooth z - low z ∂μ := by
    unfold gaussianMean
    change (∫ z : Fin N → ℝ, smooth z ∂μ) - (∫ z : Fin N → ℝ, low z ∂μ)
      = ∫ z : Fin N → ℝ, smooth z - low z ∂μ
    rw [integral_sub hsmooth_int hlow_int]
  have habs :
      |∫ z : Fin N → ℝ, smooth z - low z ∂μ|
        ≤ ∫ z : Fin N → ℝ, |smooth z - low z| ∂μ := by
    exact MeasureTheory.abs_integral_le_integral_abs
  have hmono :
      (∫ z : Fin N → ℝ, |smooth z - low z| ∂μ)
        ≤ ∫ z : Fin N → ℝ, M / 6 * cube z ∂μ := by
    exact integral_mono hdiff_int.abs hbound_int hpoint
  calc
    |gaussianMean N smooth - gaussianMean N low|
        = |∫ z : Fin N → ℝ, smooth z - low z ∂μ| := by
          rw [hmean_eq]
    _ ≤ ∫ z : Fin N → ℝ, |smooth z - low z| ∂μ := habs
    _ ≤ ∫ z : Fin N → ℝ, M / 6 * cube z ∂μ := hmono
    _ = M / 6 * ∫ z : Fin N → ℝ, cube z ∂μ := by
          rw [integral_const_mul]
    _ = M / 6 *
        ∑ j : Fin k,
          gaussianMean N (fun z : Fin N → ℝ => |inc z j| ^ (3 : ℕ)) := by
          congr 1
          unfold cube gaussianMean
          rw [integral_finsetSum]
          · intro j _hj
            exact hcube_int j

/--
Gaussian expectation scalar Taylor remainder for the explicit zeta smoothing
patch used to approximate `trunc` in Theorem 4.2 of Mossel's paper.
-/
theorem abs_gaussianMean_truncSmoothApprox_add_sub_gaussianMean_scalarTaylor_le_diagonal
    {N k : ℕ} {lam : ℝ}
    (hlam : 0 < lam)
    (base inc : (Fin N → ℝ) → Fin k → ℝ)
    (hsmooth_int :
      Integrable
        (fun z : Fin N → ℝ =>
          truncSmoothApprox lam (fun j : Fin k => base z j + inc z j))
        (gaussianPi N))
    (hlow_int :
      Integrable
        (fun z : Fin N → ℝ =>
          scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) (base z) (inc z))
        (gaussianPi N))
    (hcube_int : ∀ j : Fin k,
      Integrable (fun z : Fin N → ℝ => |inc z j| ^ (3 : ℕ)) (gaussianPi N)) :
    |gaussianMean N
        (fun z : Fin N → ℝ =>
          truncSmoothApprox lam (fun j : Fin k => base z j + inc z j)) -
      gaussianMean N
        (fun z : Fin N → ℝ =>
          scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) (base z) (inc z))|
      ≤
    (40 / lam) / 6 * ∑ j : Fin k,
      gaussianMean N (fun z : Fin N → ℝ => |inc z j| ^ (3 : ℕ)) := by
  rcases UniqueGames.mooExplicitZetaC3Bound lam hlam with ⟨hψ, hM⟩
  simpa [truncSmoothApprox] using
    abs_gaussianMean_smoothSum_add_sub_gaussianMean_scalarTaylor_le_diagonal
      hψ hM base inc hsmooth_int hlow_int hcube_int

end

end Invariance.Mossel
