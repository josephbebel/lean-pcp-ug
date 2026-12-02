import Gaussian.Hypercontractivity.Gross.Generator
import Gaussian.BakryLedoux.DifferentialIneq

/-!
# Dirichlet term and generator cancellation

On Euclidean Gaussian space, the Dirichlet term `∫ u^(q-2) |∇u|² dγ` and the drift
`∫ u^(q-1) Lu dγ` of the Gross–Nelson argument, where `L` is the Ornstein–Uhlenbeck generator.
For `q ≥ 2` and `u` of class `C²` with polynomially bounded `u^q` and derivatives,
`∫ L(u^q) dγ = 0`, and the chain rule `L(u^q) = q u^(q-1) Lu + q(q-1) u^(q-2) |∇u|²` turns this
into `∫ q u^(q-1) Lu dγ = -q(q-1) ∫ u^(q-2) |∇u|² dγ` (`gaussianGrossGeneratorCancellationEuc`).
-/

namespace Gaussian

open _root_.MeasureTheory Gaussian

noncomputable section

/-- The Dirichlet term `∫ u^(q-2) Γ(u) dγ` of the Gross–Nelson argument on Euclidean Gaussian
space, where `Γ(u) = |∇u|²` is the carré du champ. -/
def gaussianGrossDirichletEuc
    (n : ℕ) (u : Gaussian.GaussianSpaceEuc n → ℝ) (q : ℝ) : ℝ :=
  ∫ x, u x ^ (q - 2) * Gaussian.carreduChampSelfEuc u x ∂Gaussian.gaussianMeasureEuc n

/-- The drift term `∫ u^(q-1) Lu dγ` of the Gross–Nelson argument, where `L` is the
Ornstein–Uhlenbeck generator on Euclidean Gaussian space. -/
def gaussianGrossRawDriftEuc
    (n : ℕ) (u : Gaussian.GaussianSpaceEuc n → ℝ) (q : ℝ) : ℝ :=
  ∫ x, u x ^ (q - 1) * Gaussian.ouGeneratorEuc u x ∂Gaussian.gaussianMeasureEuc n

/-- For `q ≥ 2` and `u` of class `C²` such that `u^q` and its first two derivatives grow at most
polynomially, `∫ L(u^q) dγ = 0`. -/
lemma integral_ouGeneratorEuc_rpow_eq_zero_of_two_le
    {n : ℕ} {u : Gaussian.GaussianSpaceEuc n → ℝ} {q : ℝ}
    (hq : 2 ≤ q)
    (hu : ContDiff ℝ 2 u)
    (hpow_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖u x ^ q‖ ≤ C * (1 + ‖x‖^m))
    (hpow_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ (fun y => u y ^ q) x‖ ≤ C * (1 + ‖x‖^m))
    (hpow_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 (fun y => u y ^ q) x‖ ≤ C * (1 + ‖x‖^m)) :
    ∫ x, Gaussian.ouGeneratorEuc (fun y => u y ^ q) x ∂Gaussian.gaussianMeasureEuc n = 0 := by
  have hpow : ContDiff ℝ 2 (fun y : Gaussian.GaussianSpaceEuc n => u y ^ q) := by
    have hpow₁ : ContDiff ℝ 2 (fun y : ℝ => y ^ q) := by
      simpa using Real.contDiff_rpow_const_of_le hq
    exact hpow₁.comp hu
  exact Gaussian.integral_ouGeneratorEuc_eq_zero (g := fun y => u y ^ q)
    hpow hpow_growth hpow_grad_growth hpow_hess_growth

/-- Integration by parts for the Gross–Nelson drift: under the hypotheses of
`integral_ouGeneratorEuc_rpow_eq_zero_of_two_le` and integrability of both chain-rule terms,
`∫ q u^(q-1) Lu dγ = -q(q-1) ∫ u^(q-2) |∇u|² dγ`. -/
lemma gaussianGrossGeneratorCancellationEuc
    {n : ℕ} {u : Gaussian.GaussianSpaceEuc n → ℝ} {q : ℝ}
    (hq : 2 ≤ q)
    (hu : ContDiff ℝ 2 u)
    (hpow_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖u x ^ q‖ ≤ C * (1 + ‖x‖^m))
    (hpow_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ (fun y => u y ^ q) x‖ ≤ C * (1 + ‖x‖^m))
    (hpow_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 (fun y => u y ^ q) x‖ ≤ C * (1 + ‖x‖^m)) :
    Integrable (fun x => q * u x ^ (q - 1) * Gaussian.ouGeneratorEuc u x) (Gaussian.gaussianMeasureEuc n) →
    Integrable (fun x => q * (q - 1) * u x ^ (q - 2) * Gaussian.carreduChampSelfEuc u x)
      (Gaussian.gaussianMeasureEuc n) →
    ∫ x, q * u x ^ (q - 1) * Gaussian.ouGeneratorEuc u x ∂Gaussian.gaussianMeasureEuc n =
      -q * (q - 1) * gaussianGrossDirichletEuc n u q := by
  intro hInt1 hInt2
  have hzero :=
    integral_ouGeneratorEuc_rpow_eq_zero_of_two_le
      (n := n) (u := u) (q := q) hq hu hpow_growth hpow_grad_growth hpow_hess_growth
  rw [gaussianGrossDirichletEuc]
  have hpoint :
      (fun x => Gaussian.ouGeneratorEuc (fun y => u y ^ q) x) =
        fun x => q * u x ^ (q - 1) * Gaussian.ouGeneratorEuc u x +
          q * (q - 1) * u x ^ (q - 2) * Gaussian.carreduChampSelfEuc u x := by
    funext x
    exact ouGeneratorEuc_rpow_const_of_two_le (n := n) (q := q) hq u hu x
  rw [show (∫ x, Gaussian.ouGeneratorEuc (fun y => u y ^ q) x ∂Gaussian.gaussianMeasureEuc n) =
      ∫ x, (q * u x ^ (q - 1) * Gaussian.ouGeneratorEuc u x +
        q * (q - 1) * u x ^ (q - 2) * Gaussian.carreduChampSelfEuc u x) ∂Gaussian.gaussianMeasureEuc n by
      simp [hpoint]]
    at hzero
  rw [MeasureTheory.integral_add] at hzero
  · have hsmul :
        ∫ x, q * (q - 1) * u x ^ (q - 2) * Gaussian.carreduChampSelfEuc u x ∂Gaussian.gaussianMeasureEuc n =
          q * (q - 1) * gaussianGrossDirichletEuc n u q := by
      rw [gaussianGrossDirichletEuc]
      simp_rw [mul_assoc]
      rw [MeasureTheory.integral_const_mul]
      rw [MeasureTheory.integral_const_mul]
    rw [hsmul] at hzero
    have hneg :
        ∫ x, q * u x ^ (q - 1) * Gaussian.ouGeneratorEuc u x ∂Gaussian.gaussianMeasureEuc n =
          -(q * (q - 1) * gaussianGrossDirichletEuc n u q) := by
      exact eq_neg_of_add_eq_zero_left hzero
    simpa [gaussianGrossDirichletEuc, mul_assoc, mul_left_comm, mul_comm] using hneg
  · exact hInt1
  · exact hInt2

end

end Gaussian
