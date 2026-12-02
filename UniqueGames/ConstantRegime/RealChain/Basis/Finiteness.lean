import UniqueGames.ConstantRegime.RealChain.Basis.Tensorized
import UniqueGames.LongCodeMOO.RealChain.Endpoint.Measurable
import UniqueGames.ConstantRegime.RealChain.Endpoint.Domination

/-!
# UniqueGames.ConstantRegime.RealChain.Basis.Finiteness

Elementary Gaussian measurability and cubic integrability for finite real-chain basis sums.

This file provides the concrete finiteness input needed when instantiating the outer Gaussian
mixed-norm swap in the noisy join proof.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

lemma measurable_longCodePaperRealChainBasisC
    {q R : ℕ} [NeZero q]
    (k : ℕ)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R) :
    Measurable (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
      longCodePaperRealChainBasisC (q := q) (R := R) k β x y) := by
  simpa using
    measurable_longCodePaperRealChainBasisC_mixed (q := q) (R := R) k β x

lemma norm_longCodePaperRealChainBasisC_le_two_mul_dom_pow
    {q R : ℕ} [NeZero q]
    (k : ℕ)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    ‖longCodePaperRealChainBasisC (q := q) (R := R) k β x y‖
      ≤
    (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R := by
  simpa [longCodePaperRealChainEndpointMaxDom, longCodePaperRealChainOuterMaxDom] using
    norm_longCodePaperRealChainBasisC_le_two_mul_outerMaxDom_pow
      (q := q) (R := R) k β x y

lemma abs_longCodePaperRealChainBasisSumC_le
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : ℕ)
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Complex.abs (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y)
      ≤
    (Finset.sum s fun β => ‖c β‖) *
      (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R := by
  unfold longCodePaperRealChainBasisSumC
  calc
    Complex.abs
        (Finset.sum s (fun β =>
          c β * longCodePaperRealChainBasisC (q := q) (R := R) k β x y))
      = ‖Finset.sum s (fun β =>
          c β * longCodePaperRealChainBasisC (q := q) (R := R) k β x y)‖ := by
          simp
    _ ≤ Finset.sum s (fun β =>
          ‖c β * longCodePaperRealChainBasisC (q := q) (R := R) k β x y‖) := by
          exact norm_sum_le _ _
    _ ≤ Finset.sum s (fun β =>
          ‖c β‖ * (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R) := by
          refine Finset.sum_le_sum ?_
          intro β hβ
          rw [norm_mul]
          gcongr
          exact norm_longCodePaperRealChainBasisC_le_two_mul_dom_pow
            (q := q) (R := R) k β x y
    _ = (Finset.sum s fun β => ‖c β‖) *
          (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R := by
          rw [← Finset.sum_mul]

theorem integrable_abs_cube_longCodePaperRealChainBasisSumC
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : ℕ)
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q R) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        Complex.abs (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y) ^ (3 : ℕ))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  let C : ℝ := (Finset.sum s fun β => ‖c β‖) ^ (3 : ℕ) * (2 : ℝ) ^ (3 * R)
  have hmeas_basis :
      Measurable (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y) := by
    unfold longCodePaperRealChainBasisSumC
    exact Finset.measurable_sum _ fun β _ =>
      measurable_const.mul (measurable_longCodePaperRealChainBasisC (q := q) (R := R) k β x)
  have hmeas :
      Measurable (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        Complex.abs (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y) ^ (3 : ℕ)) := by
    simpa using hmeas_basis.norm.pow_const 3
  have hdom :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          C * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y ^ (3 * R))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    exact
      (integrable_longCodePaperRealChainEndpointMaxDom_pow (q := q) (R := R) (3 * R)).const_mul C
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  refine ae_of_all _ ?_
  intro y
  have hmain := abs_longCodePaperRealChainBasisSumC_le (q := q) (R := R) s k c x y
  have hcube :
      Complex.abs (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y) ^ (3 : ℕ)
        ≤
      ((Finset.sum s fun β => ‖c β‖) *
        (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R) ^ (3 : ℕ) := by
    gcongr
  have hsplit :
      ((Finset.sum s fun β => ‖c β‖) *
        (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R) ^ (3 : ℕ)
        =
      C * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y ^ (3 * R) := by
    unfold C
    rw [mul_pow, mul_pow, mul_assoc]
    congr 1
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Complex.abs.nonneg _) _)]
  exact (hcube.trans_eq hsplit)

theorem integrable_abs_cube_longCodePaperRealChainNoisyBasisSumC
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (s : Finset (LongCodePoint q R))
    (k : ℕ)
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q R) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R) s k
            (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y) ^ (3 : ℕ))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  exact integrable_abs_cube_longCodePaperRealChainBasisSumC
    (q := q) (R := R) s k
    (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x

end

end UniqueGames.ConstantRegime
