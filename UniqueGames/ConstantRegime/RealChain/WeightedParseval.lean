import UniqueGames.ConstantRegime.RealChain.Basis.Parseval
import UniqueGames.ConstantRegime.RealChain.DiscreteReality
import UniqueGames.ConstantRegime.RealChain.CoeffSqMass
import UniqueGames.LongCodeMOO.RealChain.Gaussian.CubicIntegrable
import UniqueGames.LongCodeMOO.Coordinates.Join23
import UniqueGames.ConstantRegime.Coordinates.Block.Reality
import Gaussian.Measure.MeanComplex

/-!
# UniqueGames.ConstantRegime.RealChain.WeightedParseval

Mixed Parseval identity for the corrected real-basis replacement chain.

For a fixed active coordinate `i`, the corrected real-chain discrete block is a mixed
sequence-of-ensembles polynomial: Gaussian in the already-replaced coordinates and discrete in
the active/future coordinates. The basis is orthonormal, so its exact `L²` mass is the
weighted low-degree influence.
-/

namespace UniqueGames.ConstantRegime

open Gaussian
open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate

noncomputable section

theorem longCodePaperRealChainDiscreteBlockC_eq_sum_basis
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainDiscreteBlockC (q := q) (R := R) γ d i h x y
      =
    Finset.sum
      (Finset.univ.filter
        (fun β : LongCodePoint q R => β i ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
      (fun β =>
        (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
            longCodeFourierCoeffReal (q := q) (R := R) h β) *
          longCodePaperRealChainBasisC (q := q) (R := R) i.1 β x y) := by
  unfold longCodePaperRealChainDiscreteBlockC
  refine Finset.sum_congr rfl ?_
  intro β hβ
  rw [longCodePaperRealChainBasisC_eq_rest_mul_discrete (q := q) (R := R) i β x y]
  unfold longCodePaperRealChainRestCoeffC longCodePaperRealChainRestBasisC
  ring

theorem avg_gaussianMean_normSq_longCodePaperRealChainDiscreteBlockC_eq_weightedInfluence
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Complex.normSq
            (longCodePaperRealChainDiscreteBlockC (q := q) (R := R) γ d i h x y)))
      =
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter
      (fun β : LongCodePoint q R => β i ≠ 0 ∧ longCodeDegree (q := q) β ≤ d)
  let c : LongCodePoint q R → ℂ := fun β =>
    ((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
      longCodeFourierCoeffReal (q := q) (R := R) h β
  have hblock (x : LongCodePoint q R) (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
      longCodePaperRealChainDiscreteBlockC (q := q) (R := R) γ d i h x y =
        longCodePaperRealChainBasisSumC s i.1 c x y :=
    longCodePaperRealChainDiscreteBlockC_eq_sum_basis γ d i h x y
  simp_rw [hblock]
  rw [avg_gaussianMean_normSq_longCodePaperRealChainBasisSumC_eq_sum_normSq s i.1 i.2.le c]
  unfold longCodeLowDegreeWeightedInfluence
  refine Finset.sum_congr rfl fun β _ => ?_
  dsimp only [c]
  rw [Complex.normSq_mul, map_pow]
  have hbase : Complex.normSq (1 - γ : ℂ) = (1 - γ) ^ 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.normSq_ofReal, pow_two]
  rw [hbase]

theorem avg_gaussianMean_longCodePaperRealChainCoeffSqMass_eq_weightedInfluence
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          longCodePaperRealChainCoeffSqMass (q := q) (R := R) γ d i h x y))
      =
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
  have hsq_int :
      ∀ x : LongCodePoint q R, ∀ a : LongCodeValue q,
        Integrable
          (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
            (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
              (Function.update x i a) y) ^ (2 : ℕ))
          (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    intro x a
    let C : ℝ :=
      (longCodePaperRealChainStepCoeffBound (q := q) (R := R) γ d i h) ^ 2 *
        (2 : ℝ) ^ (2 * R)
    have hdom :
        Integrable
          (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
            C * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y ^ (2 * R))
          (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
      exact
        (integrable_longCodePaperRealChainOuterMaxDom_pow
          (q := q) (R := R) (2 * R)).const_mul C
    refine hdom.mono' ?_ ?_
    · exact
        ((measurable_longCodePaperRealChainDiscreteBlock
          (q := q) (R := R) γ d i h (Function.update x i a)).pow_const 2).aestronglyMeasurable
    · refine ae_of_all _ ?_
      intro y
      rw [Real.norm_eq_abs]
      have hle :
          |longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
              (Function.update x i a) y|
            ≤
          longCodePaperRealChainStepCoeffBound (q := q) (R := R) γ d i h *
            (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R := by
        exact
          abs_longCodePaperRealChainDiscreteBlock_le
            (q := q) (R := R) γ d i h (Function.update x i a) y
      have hsq_le :
          |longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
              (Function.update x i a) y| ^ 2
            ≤
          (longCodePaperRealChainStepCoeffBound (q := q) (R := R) γ d i h *
            (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R) ^ 2 := by
        gcongr
      have hnorm_sq :
          |(longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
              (Function.update x i a) y) ^ (2 : ℕ)|
            =
          |longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
              (Function.update x i a) y| ^ 2 := by
        simp [pow_two]
      have hsplit :
          (longCodePaperRealChainStepCoeffBound (q := q) (R := R) γ d i h *
            (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R) ^ 2
            =
          C * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y ^ (2 * R) := by
        unfold C
        rw [mul_pow, pow_mul]
        simp_rw [mul_pow]
        have htwo : ((2 : ℝ) ^ R) ^ 2 = ((2 : ℝ) ^ 2) ^ R := by
          calc
            ((2 : ℝ) ^ R) ^ 2 = (2 : ℝ) ^ (R * 2) := by rw [pow_mul]
            _ = (2 : ℝ) ^ (2 * R) := by simp [Nat.mul_comm]
            _ = ((2 : ℝ) ^ 2) ^ R := by rw [pow_mul]
        have houter :
            (longCodePaperRealChainOuterMaxDom (q := q) (R := R) y ^ R) ^ 2
              =
            longCodePaperRealChainOuterMaxDom (q := q) (R := R) y ^ (2 * R) := by
          calc
            (longCodePaperRealChainOuterMaxDom (q := q) (R := R) y ^ R) ^ 2
                =
              longCodePaperRealChainOuterMaxDom (q := q) (R := R) y ^ (R * 2) := by
                  rw [pow_mul]
            _ =
              longCodePaperRealChainOuterMaxDom (q := q) (R := R) y ^ (2 * R) := by
                  simp [Nat.mul_comm]
        rw [htwo, houter]
        ring
      rw [hnorm_sq]
      exact hsq_le.trans_eq hsplit
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          longCodePaperRealChainCoeffSqMass (q := q) (R := R) γ d i h x y))
      =
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Probability.avg (fun a : LongCodeValue q =>
            (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
              (Function.update x i a) y) ^ (2 : ℕ)))) := by
        refine Probability.avg_eq_of_const ?_
        intro x
        refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
        funext y
        symm
        simpa [longCodePaperRealChainCoeffSqMass] using
          avg_sq_longCodePaperRealChainDiscreteBlock_update_eq_sum_sq_realCoeff
            (q := q) (R := R) γ d i h x y
    _ =
    Probability.avg (fun x : LongCodePoint q R =>
      Probability.avg (fun a : LongCodeValue q =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
              (Function.update x i a) y) ^ (2 : ℕ)))) := by
        refine Probability.avg_eq_of_const ?_
        intro x
        symm
        exact avg_gaussianMean_comm
          (n := longCodePaperRealGaussianDim q R)
          (g := fun a : LongCodeValue q =>
            fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
              (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
                (Function.update x i a) y) ^ (2 : ℕ))
          (hg_int := fun a => hsq_int x a)
    _ =
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h x y) ^ (2 : ℕ))) := by
        rw [← avg_avg_update_eq_avg (q := q) (R := R) i
          (f := fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y =>
                (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h x y) ^ (2 : ℕ)))]
    _ =
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
      calc
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h x y) ^ (2 : ℕ)))
          =
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              Complex.normSq
                (longCodePaperRealChainDiscreteBlockC (q := q) (R := R) γ d i h x y))) := by
                refine Probability.avg_eq_of_const ?_
                intro x
                refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
                funext y
                exact longCodePaperRealChainDiscreteBlock_sq_eq_normSq
                  (q := q) (R := R) γ d i h x y
        _ = longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
          exact avg_gaussianMean_normSq_longCodePaperRealChainDiscreteBlockC_eq_weightedInfluence
            (q := q) (R := R) γ d i h

end

end UniqueGames.ConstantRegime
