import Invariance.Mossel.MIST.Zeta.Tail
import Invariance.Mossel.MIST.Zeta.Variance

/-!
# Low-degree and high-degree parts of Gaussian coefficient targets

Coefficient facts used to control the Gaussian `ζ` (squared distance to `[0, 1]`) tail in the
proof of Theorem 6.3 of Mossel, "Gaussian bounds for noise correlation of functions":

* the Gaussian evaluation of a coefficient model is the sum of its degree-`≤ d` and degree-`> d`
  parts;
* the Gaussian second moment of the high-degree part equals the high-degree coefficient variance;
* the Cauchy–Schwarz tail term `gaussianTruncSecondMomentTailBudget` of this split is at most
  `k (√V + V)`, where `V` is the vector high-degree variance;
* `E ζ(Q(G)) ≤ 2 E ζ(Q^{≤d}(G)) + 2 Var(Q^{>d})`, with no boundedness assumption on `Q(G)`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

noncomputable section

/--
Quadratic perturbation bound for the scalar truncation functional, valid without assuming that
`a + b` lies in `[0, 1]`: `truncScalar (a + b) ≤ 2 truncScalar a + 2 b²`.
-/
theorem truncScalar_add_le_two_truncScalar_add_two_sq (a b : ℝ) :
    truncScalar (a + b) ≤ 2 * truncScalar a + 2 * b ^ (2 : ℕ) := by
  let u : ℝ := a - clamp01 a
  have hbase :=
    truncScalar_add_le_sq_of_base_mem_Icc
      (a := clamp01 a) (b := u + b)
      (clamp01_nonneg a) (clamp01_le_one a)
  have hrewrite :
      truncScalar (a + b) = truncScalar (clamp01 a + (u + b)) := by
    congr 1
    dsimp [u]
    ring
  have hquad : (u + b) ^ (2 : ℕ) ≤ 2 * u ^ (2 : ℕ) + 2 * b ^ (2 : ℕ) := by
    nlinarith [sq_nonneg (u - b)]
  calc
    truncScalar (a + b)
        = truncScalar (clamp01 a + (u + b)) := hrewrite
    _ ≤ (u + b) ^ (2 : ℕ) := hbase
    _ ≤ 2 * u ^ (2 : ℕ) + 2 * b ^ (2 : ℕ) := hquad
    _ = 2 * truncScalar a + 2 * b ^ (2 : ℕ) := by
        dsimp [u]
        unfold truncScalar
        ring

/--
Vector form of the unbounded quadratic perturbation bound:
`ζ(a+b) ≤ 2 ζ(a) + 2 ∑ᵢ bᵢ²`.
-/
theorem trunc_add_le_two_trunc_add_two_sum_sq
    {k : ℕ} (a b : Fin k → ℝ) :
    trunc (fun i : Fin k => a i + b i)
      ≤ 2 * trunc a + 2 * ∑ i : Fin k, b i ^ (2 : ℕ) := by
  unfold trunc
  calc
    (∑ i : Fin k, truncScalar (a i + b i))
        ≤ ∑ i : Fin k, (2 * truncScalar (a i) + 2 * b i ^ (2 : ℕ)) := by
        exact Finset.sum_le_sum fun i _hi =>
          truncScalar_add_le_two_truncScalar_add_two_sq (a i) (b i)
    _ = 2 * (∑ i : Fin k, truncScalar (a i)) +
        2 * ∑ i : Fin k, b i ^ (2 : ℕ) := by
        rw [Finset.sum_add_distrib]
        rw [← Finset.mul_sum, ← Finset.mul_sum]

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

/-- Gaussian evaluation splits exactly into low-degree and high-degree parts. -/
theorem gaussianTargetEval_eq_lowDegreePart_add_highDegreePart
    (d : ℕ) (x : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    Q.gaussianTargetEval x =
      (Q.lowDegreePart d).gaussianTargetEval x +
        (Q.highDegreePart d).gaussianTargetEval x := by
  unfold gaussianTargetEval
  calc
    (∑ σ : MultiIndex n m, Q.coeff σ * gaussianMonomialEval σ x)
        =
      ∑ σ : MultiIndex n m,
        ((Q.lowDegreePart d).coeff σ + (Q.highDegreePart d).coeff σ) *
          gaussianMonomialEval σ x := by
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        rw [← Q.coeff_eq_lowDegreePart_add_highDegreePart d σ]
    _ =
      ∑ σ : MultiIndex n m,
        ((Q.lowDegreePart d).coeff σ * gaussianMonomialEval σ x +
          (Q.highDegreePart d).coeff σ * gaussianMonomialEval σ x) := by
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        ring
    _ =
      (∑ σ : MultiIndex n m,
          (Q.lowDegreePart d).coeff σ * gaussianMonomialEval σ x) +
        ∑ σ : MultiIndex n m,
          (Q.highDegreePart d).coeff σ * gaussianMonomialEval σ x := by
        rw [Finset.sum_add_distrib]

/-- The high-degree part has zero constant coefficient. -/
@[simp] theorem highDegreePart_meanCoeff (d : ℕ) :
    (Q.highDegreePart d).meanCoeff = 0 := by
  have hnot : ¬ d < Q.degree (zeroMultiIndex n m) := by
    rw [Q.degree_zeroMultiIndex]
    exact Nat.not_lt_zero d
  simp [meanCoeff, highDegreePart, hnot]

/--
Gaussian Parseval for the high-degree part: its second moment is exactly the
high-degree coefficient variance.
-/
theorem gaussianMean_gaussianTargetEval_highDegreePart_sq_eq_highDegreeVariance
    (d : ℕ) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          ((Q.highDegreePart d).gaussianTargetEval x) ^ (2 : ℕ))
      =
    Q.highDegreeVariance d := by
  rw [(Q.highDegreePart d).gaussianMean_gaussianTargetEval_sq_eq_secondMomentCoeff]
  rw [(Q.highDegreePart d).secondMomentCoeff_eq_meanCoeff_sq_add_variance]
  simp [Q.variance_highDegreePart_eq d]

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/-- The Gaussian evaluation of the degree-`≤ d` part of the vector coefficient model `Q`. -/
def gaussianLowDegreeEval (d : ℕ) :
    (Fin (gaussianCoeffTargetDim n m) → ℝ) → Fin k → ℝ :=
  fun x => (Q.lowDegreePart d).gaussianTargetEval x

/-- The Gaussian evaluation of the degree-`> d` part of the vector coefficient model `Q`. -/
def gaussianHighDegreeEval (d : ℕ) :
    (Fin (gaussianCoeffTargetDim n m) → ℝ) → Fin k → ℝ :=
  fun x => (Q.highDegreePart d).gaussianTargetEval x

/-- Vector Gaussian evaluation splits exactly into low-degree and high-degree parts. -/
theorem gaussianTargetEval_eq_gaussianLowDegreeEval_add_gaussianHighDegreeEval
    (d : ℕ) (x : Fin (gaussianCoeffTargetDim n m) → ℝ) (j : Fin k) :
    Q.gaussianTargetEval x j =
      Q.gaussianLowDegreeEval d x j + Q.gaussianHighDegreeEval d x j := by
  simpa [gaussianLowDegreeEval, gaussianHighDegreeEval,
    VectorMultilinearCoefficientModel.gaussianTargetEval] using
    (Q.coord j).gaussianTargetEval_eq_lowDegreePart_add_highDegreePart d x

/-- Coordinate high-degree variance is bounded by the vector high-degree variance. -/
theorem coord_highDegreeVariance_le_highDegreeVariance_general
    (d : ℕ) (j : Fin k) :
    (Q.coord j).highDegreeVariance d ≤ Q.highDegreeVariance d := by
  unfold highDegreeVariance
  exact Finset.single_le_sum
    (fun j' _hj' => (Q.coord j').highDegreeVariance_nonneg d)
    (Finset.mem_univ j)

/--
For one output coordinate, the Gaussian second moment of the high-degree
Gaussian target is the coordinate high-degree coefficient variance.
-/
theorem gaussianMean_gaussianHighDegreeEval_coord_sq_eq_highDegreeVariance
    (d : ℕ) (j : Fin k) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (Q.gaussianHighDegreeEval d x j) ^ (2 : ℕ))
      =
    (Q.coord j).highDegreeVariance d := by
  simpa [gaussianHighDegreeEval,
    VectorMultilinearCoefficientModel.gaussianTargetEval] using
    (Q.coord j).gaussianMean_gaussianTargetEval_highDegreePart_sq_eq_highDegreeVariance d

/--
If each coordinate of the low-degree Gaussian evaluation has Gaussian second moment at most `1`,
the Cauchy–Schwarz tail term `gaussianTruncSecondMomentTailBudget` of the low/high split is at
most `k (√V + V)`, where `V = Q.highDegreeVariance d`.
-/
theorem gaussianTruncSecondMomentTailBudget_lowHighDegreeEval_le
    (d : ℕ)
    (hlow :
      ∀ j : Fin k,
        gaussianMean (gaussianCoeffTargetDim n m)
            (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              (Q.gaussianLowDegreeEval d x j) ^ (2 : ℕ))
          ≤ 1) :
    gaussianTruncSecondMomentTailBudget
        (Q.gaussianLowDegreeEval d) (Q.gaussianHighDegreeEval d)
      ≤
    (k : ℝ) *
      (Real.sqrt (Q.highDegreeVariance d) + Q.highDegreeVariance d) := by
  unfold gaussianTruncSecondMomentTailBudget
  calc
    (∑ j : Fin k,
      (Real.sqrt
            (gaussianMean (gaussianCoeffTargetDim n m)
              fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                (Q.gaussianLowDegreeEval d z j) ^ (2 : ℕ)) *
          Real.sqrt
            (gaussianMean (gaussianCoeffTargetDim n m)
              fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                (Q.gaussianHighDegreeEval d z j) ^ (2 : ℕ)) +
        gaussianMean (gaussianCoeffTargetDim n m)
          fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            (Q.gaussianHighDegreeEval d z j) ^ (2 : ℕ)))
        ≤
      ∑ _j : Fin k,
        (Real.sqrt (Q.highDegreeVariance d) + Q.highDegreeVariance d) := by
        refine Finset.sum_le_sum ?_
        intro j _hj
        have hlow_sqrt :
            Real.sqrt
                (gaussianMean (gaussianCoeffTargetDim n m)
                  fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                    (Q.gaussianLowDegreeEval d z j) ^ (2 : ℕ))
              ≤ 1 := by
          simpa using Real.sqrt_le_sqrt (hlow j)
        have hhigh_eq :
            gaussianMean (gaussianCoeffTargetDim n m)
                (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                  (Q.gaussianHighDegreeEval d z j) ^ (2 : ℕ))
              =
            (Q.coord j).highDegreeVariance d :=
          Q.gaussianMean_gaussianHighDegreeEval_coord_sq_eq_highDegreeVariance d j
        have hhigh_le :
            (Q.coord j).highDegreeVariance d ≤ Q.highDegreeVariance d :=
          Q.coord_highDegreeVariance_le_highDegreeVariance_general d j
        have hsqrt_high_le :
            Real.sqrt ((Q.coord j).highDegreeVariance d)
              ≤ Real.sqrt (Q.highDegreeVariance d) :=
          Real.sqrt_le_sqrt hhigh_le
        rw [hhigh_eq]
        calc
          Real.sqrt
                (gaussianMean (gaussianCoeffTargetDim n m)
                  fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                    (Q.gaussianLowDegreeEval d z j) ^ (2 : ℕ)) *
              Real.sqrt ((Q.coord j).highDegreeVariance d) +
            (Q.coord j).highDegreeVariance d
              ≤
            1 * Real.sqrt ((Q.coord j).highDegreeVariance d) +
              (Q.coord j).highDegreeVariance d := by
              exact add_le_add
                (mul_le_mul_of_nonneg_right hlow_sqrt
                  (Real.sqrt_nonneg ((Q.coord j).highDegreeVariance d)))
                (le_refl _)
          _ =
            Real.sqrt ((Q.coord j).highDegreeVariance d) +
              (Q.coord j).highDegreeVariance d := by
              ring
          _ ≤
            Real.sqrt (Q.highDegreeVariance d) + Q.highDegreeVariance d :=
              add_le_add hsqrt_high_le hhigh_le
    _ = (k : ℝ) *
        (Real.sqrt (Q.highDegreeVariance d) + Q.highDegreeVariance d) := by
        simp
        ring

/--
Tail bound for the Gaussian `ζ` mean of a coefficient model, with no boundedness assumption on the
Gaussian value: `E ζ(Q(G)) ≤ 2 E ζ(Q^{≤d}(G)) + 2 Var(Q^{>d})`.
-/
theorem gaussianZetaMean_le_two_lowDegree_gaussianZetaMean_add_two_highDegreeVariance
    (d : ℕ) :
    Q.gaussianZetaMean
      ≤
    2 * (Q.lowDegreePart d).gaussianZetaMean + 2 * Q.highDegreeVariance d := by
  let D := gaussianCoeffTargetDim n m
  let μ := gaussianPi D
  let low : (Fin D → ℝ) → Fin k → ℝ :=
    fun x => Q.gaussianLowDegreeEval d x
  let high : (Fin D → ℝ) → Fin k → ℝ :=
    fun x => Q.gaussianHighDegreeEval d x
  let fullTrunc : (Fin D → ℝ) → ℝ :=
    fun x => trunc (Q.gaussianTargetEval x)
  let bound : (Fin D → ℝ) → ℝ :=
    fun x => 2 * trunc (low x) + 2 * ∑ j : Fin k, high x j ^ (2 : ℕ)
  have hfull_int : Integrable fullTrunc μ := by
    simpa [fullTrunc, μ, D] using Q.integrable_trunc_gaussianTargetEval
  have hlow_int :
      Integrable (fun x : Fin D → ℝ => trunc (low x)) μ := by
    simpa [low, VectorMultilinearCoefficientModel.gaussianLowDegreeEval, μ, D] using
      (Q.lowDegreePart d).integrable_trunc_gaussianTargetEval
  have hhigh_sq_int :
      ∀ j : Fin k,
        Integrable (fun x : Fin D → ℝ => high x j ^ (2 : ℕ)) μ := by
    intro j
    simpa [high, gaussianHighDegreeEval, μ, D,
      VectorMultilinearCoefficientModel.gaussianTargetEval] using
      ((Q.highDegreePart d).coord j).integrable_gaussianTargetEval_sq
  have hbound_int : Integrable bound μ := by
    unfold bound
    exact
      (hlow_int.const_mul 2).add
        ((integrable_finsetSum
          (s := (Finset.univ : Finset (Fin k)))
          (fun j _hj => hhigh_sq_int j)).const_mul 2)
  have hpoint : ∀ x : Fin D → ℝ, fullTrunc x ≤ bound x := by
    intro x
    have hrewrite :
        Q.gaussianTargetEval x =
          fun j : Fin k => low x j + high x j := by
      funext j
      simpa [low, high, D] using
        Q.gaussianTargetEval_eq_gaussianLowDegreeEval_add_gaussianHighDegreeEval d x j
    calc
      fullTrunc x
          = trunc (fun j : Fin k => low x j + high x j) := by
          simp [fullTrunc, hrewrite]
      _ ≤ 2 * trunc (low x) + 2 * ∑ j : Fin k, high x j ^ (2 : ℕ) :=
          trunc_add_le_two_trunc_add_two_sum_sq (low x) (high x)
      _ = bound x := by
          rfl
  have hmono :
      (∫ x : Fin D → ℝ, fullTrunc x ∂μ) ≤
        ∫ x : Fin D → ℝ, bound x ∂μ :=
    integral_mono hfull_int hbound_int hpoint
  have hbound_eval :
      (∫ x : Fin D → ℝ, bound x ∂μ)
        =
      2 * (Q.lowDegreePart d).gaussianZetaMean +
        2 * Q.highDegreeVariance d := by
    unfold bound VectorMultilinearCoefficientModel.gaussianZetaMean gaussianMean
    rw [integral_add]
    · rw [integral_const_mul]
      rw [integral_const_mul]
      congr 1
      rw [integral_finsetSum]
      · congr 1
        change
          (∑ j : Fin k,
            ∫ x : Fin D → ℝ, high x j ^ (2 : ℕ) ∂μ)
            =
          ∑ j : Fin k, (Q.coord j).highDegreeVariance d
        refine Finset.sum_congr rfl ?_
        intro j _hj
        simpa [high, gaussianHighDegreeEval, μ, D,
          VectorMultilinearCoefficientModel.gaussianTargetEval] using
          (Q.coord j).gaussianMean_gaussianTargetEval_highDegreePart_sq_eq_highDegreeVariance d
      · intro j _hj
        exact hhigh_sq_int j
    · exact hlow_int.const_mul 2
    · exact
        (integrable_finsetSum
          (s := (Finset.univ : Finset (Fin k)))
          (fun j _hj => hhigh_sq_int j)).const_mul 2
  calc
    Q.gaussianZetaMean
        = ∫ x : Fin D → ℝ, fullTrunc x ∂μ := by
        rfl
    _ ≤ ∫ x : Fin D → ℝ, bound x ∂μ := hmono
    _ = 2 * (Q.lowDegreePart d).gaussianZetaMean +
        2 * Q.highDegreeVariance d := hbound_eval

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
