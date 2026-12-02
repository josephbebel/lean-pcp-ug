import UniqueGames.ConstantRegime.RealChain.Endgame.HypercontractiveReduction
import UniqueGames.LongCodeMOO.RealChain.Increment
import UniqueGames.ConstantRegime.RealChain.Gaussian.Resampling
import UniqueGames.ConstantRegime.RealChain.Square
import UniqueGames.ConstantRegime.Coordinates.Block.Reality

/-!
# UniqueGames.ConstantRegime.RealChain.Basis.StageReduction

Reduction of the corrected real-basis chain cubic bounds to a single stage-wise
hypercontractive theorem for `longCodePaperRealChainPoly`.

The key point is that the active coordinate block is itself the stage-`i` chain polynomial of the
input obtained by retaining only Fourier coefficients with `β i ≠ 0` and degree at most `d`.
The discrete and Gaussian
cubic bounds therefore follow from the stage-`i` and stage-`i+1` `L³/L²` inequalities
for the corrected replacement chain applied to that filtered input.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Real-valued low-degree input with Fourier support exactly on modes using coordinate `i`. -/
def longCodePaperRealChainActiveInput
    {q R : ℕ} [NeZero q]
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) : LongCodeRealFunc q R :=
  fun x =>
    Complex.re
      (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h) x)

theorem longCodeComplexify_longCodePaperRealChainActiveInput
    {q R : ℕ} [NeZero q]
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    longCodeComplexify (longCodePaperRealChainActiveInput (q := q) (R := R) d i h)
      =
    longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h) := by
  funext x
  apply Complex.ext
  · simp [longCodeComplexify, longCodePaperRealChainActiveInput]
  · simpa [longCodeComplexify, longCodePaperRealChainActiveInput] using
      (longCodeLowDegreeCoordBlockC_im_eq_zero (q := q) (R := R) d i h x).symm

theorem longCodeFourierCoeffReal_longCodePaperRealChainActiveInput
    {q R : ℕ} [NeZero q]
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) (β : LongCodePoint q R) :
    longCodeFourierCoeffReal (q := q) (R := R)
      (longCodePaperRealChainActiveInput (q := q) (R := R) d i h) β
      =
    if β i ≠ 0 ∧ longCodeDegree (q := q) β ≤ d then
      longCodeFourierCoeffReal (q := q) (R := R) h β
    else 0 := by
  unfold longCodeFourierCoeffReal
  rw [longCodeComplexify_longCodePaperRealChainActiveInput (q := q) (R := R) d i h]
  simpa using
    longCodeFourierCoeff_lowDegreeCoordBlockC
      (q := q) (R := R) d i (longCodeComplexify h) β

theorem longCodePaperRealChainCoordCoeff_activeInput_eq
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ)
    (u : LongCodePaperRealCoord q) :
    longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d i
      (longCodePaperRealChainActiveInput (q := q) (R := R) d i h) x y u
      =
    longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d i h x y u := by
  unfold longCodePaperRealChainCoordCoeff
  refine Finset.sum_congr rfl ?_
  intro β hβ
  have hβpred : β i ≠ 0 ∧ longCodeDegree (q := q) β ≤ d := (Finset.mem_filter.mp hβ).2
  simp [longCodePaperRealChainRestCoeffC,
    longCodeFourierCoeffReal_longCodePaperRealChainActiveInput, hβpred]

theorem longCodePaperRealChainDiscreteBlock_activeInput_eq
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i
      (longCodePaperRealChainActiveInput (q := q) (R := R) d i h) x y
      =
    longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h x y := by
  unfold longCodePaperRealChainDiscreteBlock longCodePaperRealChainRestCoeffC
  refine congrArg Complex.re ?_
  refine Finset.sum_congr rfl ?_
  intro β hβ
  have hβpred : β i ≠ 0 ∧ longCodeDegree (q := q) β ≤ d := (Finset.mem_filter.mp hβ).2
  rw [longCodeFourierCoeffReal_longCodePaperRealChainActiveInput
    (q := q) (R := R) d i h β]
  simp [hβpred, mul_left_comm, mul_comm]

theorem longCodePaperRealChainGaussianBlock_activeInput_eq
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d i
      (longCodePaperRealChainActiveInput (q := q) (R := R) d i h) x y
      =
    longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d i h x y := by
  unfold longCodePaperRealChainGaussianBlock longCodePaperRealChainRestCoeffC
  refine congrArg Complex.re ?_
  refine Finset.sum_congr rfl ?_
  intro β hβ
  have hβpred : β i ≠ 0 ∧ longCodeDegree (q := q) β ≤ d := (Finset.mem_filter.mp hβ).2
  rw [longCodeFourierCoeffReal_longCodePaperRealChainActiveInput
    (q := q) (R := R) d i h β]
  simp [hβpred, mul_left_comm, mul_comm]

theorem longCodePaperRealChainBase_activeInput_eq_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainBase (q := q) (R := R) γ d i
      (longCodePaperRealChainActiveInput (q := q) (R := R) d i h) x y
      =
    0 := by
  unfold longCodePaperRealChainBase longCodePaperRealChainBaseC
  simp [longCodeFourierCoeffReal_longCodePaperRealChainActiveInput]
  refine Finset.sum_eq_zero ?_
  intro β hβ
  have hβzero : β i = 0 := (Finset.mem_filter.mp hβ).2.1
  simp [hβzero]

theorem longCodePaperRealChainPoly_activeInput_eq_discreteBlock
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainPoly (q := q) (R := R) γ d
      (longCodePaperRealChainActiveInput (q := q) (R := R) d i h) i.1 x y
      =
    longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h x y := by
  rw [longCodePaperRealChainPoly_eq_base_add_discreteBlock
    (q := q) (R := R) γ d
    (longCodePaperRealChainActiveInput (q := q) (R := R) d i h) i x y]
  rw [longCodePaperRealChainBase_activeInput_eq_zero
    (q := q) (R := R) γ d i h x y]
  rw [zero_add]
  rw [longCodePaperRealChainDiscreteBlock_activeInput_eq
    (q := q) (R := R) γ d i h x y]

theorem longCodePaperRealChainPoly_activeInput_succ_eq_gaussianBlock
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainPoly (q := q) (R := R) γ d
      (longCodePaperRealChainActiveInput (q := q) (R := R) d i h) (i.1 + 1) x y
      =
    longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d i h x y := by
  rw [longCodePaperRealChainPoly_succ_eq_base_add_gaussianBlock
    (q := q) (R := R) γ d
    (longCodePaperRealChainActiveInput (q := q) (R := R) d i h) i x y]
  rw [longCodePaperRealChainBase_activeInput_eq_zero
    (q := q) (R := R) γ d i h x y]
  rw [zero_add]
  rw [longCodePaperRealChainGaussianBlock_activeInput_eq
    (q := q) (R := R) γ d i h x y]

/-- Stage-wise `L³/L²` hypercontractivity for the corrected real-basis chain polynomial. -/
def MooUniformQaryPaperRealChainStageHypercontractive
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ,
    ∀ {R : ℕ} [NeZero R] (g : LongCodeRealFunc q R),
      ∀ k : ℕ, k ≤ R →
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              |longCodePaperRealChainPoly (q := q) (R := R) γ d g k x y| ^ (3 : ℕ)))
          ≤
        (8 * Real.sqrt q) ^ d *
          (Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y =>
                (longCodePaperRealChainPoly (q := q) (R := R) γ d g k x y) ^ (2 : ℕ))))
            ^ (3 / 2 : ℝ)

theorem mooUniformQaryPaperRealChainDiscreteHypercontractive_of_stage
    {q : ℕ} [NeZero q]
    (hstage : MooUniformQaryPaperRealChainStageHypercontractive q) :
    MooUniformQaryPaperRealChainDiscreteHypercontractive q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  let g : LongCodeRealFunc q R :=
    longCodePaperRealChainActiveInput (q := q) (R := R) d i h
  have hstage_i := hstage γ d g i.1 (Nat.le_of_lt i.2)
  have hcube :
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            longCodePaperRealChainDiscreteCubicMajorant
              (q := q) (R := R) γ d i h x y))
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            |longCodePaperRealChainPoly (q := q) (R := R) γ d g i.1 x y| ^ (3 : ℕ))) := by
    calc
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            longCodePaperRealChainDiscreteCubicMajorant
              (q := q) (R := R) γ d i h x y))
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            longCodePaperRealChainDiscreteEval
              (q := q) (R := R) γ d i g (fun t : ℝ => |t| ^ (3 : ℕ)) x y)) := by
          refine avg_congr ?_
          intro x
          refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
          funext y
          unfold longCodePaperRealChainDiscreteCubicMajorant
            longCodePaperRealChainDiscreteEval
          rw [longCodePaperRealChainBase_activeInput_eq_zero
            (q := q) (R := R) γ d i h x y]
          simp [g,
            longCodePaperRealChainDiscreteBlock_activeInput_eq
              (q := q) (R := R) γ d i h]
      _ =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            |longCodePaperRealChainPoly (q := q) (R := R) γ d g i.1 x y| ^ (3 : ℕ))) := by
          rw [avg_gaussianMean_longCodePaperRealChainDiscreteEval_eq_pointwise_of_integrable
            (q := q) (R := R) γ d i g (fun t : ℝ => |t| ^ (3 : ℕ))
            (hΨ_int := fun x a =>
              integrable_longCodePaperRealChainDiscreteUpdate_abs_cube
                (q := q) (R := R) γ d i g x a)]
          refine avg_congr ?_
          intro x
          refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
          funext y
          rw [longCodePaperRealChainBase_activeInput_eq_zero
            (q := q) (R := R) γ d i h x y]
          rw [longCodePaperRealChainPoly_activeInput_eq_discreteBlock
            (q := q) (R := R) γ d i h x y]
          rw [longCodePaperRealChainDiscreteBlock_activeInput_eq
            (q := q) (R := R) γ d i h x y]
          simp
  have hsq :
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            Probability.avg (fun a : LongCodeValue q =>
              (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
                (Function.update x i a) y) ^ (2 : ℕ))))
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            (longCodePaperRealChainPoly (q := q) (R := R) γ d g i.1 x y) ^ (2 : ℕ))) := by
    calc
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            Probability.avg (fun a : LongCodeValue q =>
              (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
                (Function.update x i a) y) ^ (2 : ℕ))))
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            longCodePaperRealChainDiscreteEval
              (q := q) (R := R) γ d i g (fun t : ℝ => t ^ (2 : ℕ)) x y)) := by
          refine avg_congr ?_
          intro x
          refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
          funext y
          unfold longCodePaperRealChainDiscreteEval
          rw [longCodePaperRealChainBase_activeInput_eq_zero
            (q := q) (R := R) γ d i h x y]
          simp [g,
            longCodePaperRealChainDiscreteBlock_activeInput_eq
              (q := q) (R := R) γ d i h]
      _ =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            (longCodePaperRealChainPoly (q := q) (R := R) γ d g i.1 x y) ^ (2 : ℕ))) := by
          rw [avg_gaussianMean_longCodePaperRealChainDiscreteEval_eq_pointwise_of_thirdDerivBound
            (q := q) (R := R) γ d i g (fun t : ℝ => t ^ (2 : ℕ)) 0
            mooUniformThirdDerivBound_sq_zero]
          refine avg_congr ?_
          intro x
          refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
          funext y
          rw [longCodePaperRealChainBase_activeInput_eq_zero
            (q := q) (R := R) γ d i h x y]
          rw [longCodePaperRealChainPoly_activeInput_eq_discreteBlock
            (q := q) (R := R) γ d i h x y]
          rw [longCodePaperRealChainDiscreteBlock_activeInput_eq
            (q := q) (R := R) γ d i h x y]
          simp
  rw [hcube, hsq]
  exact hstage_i

theorem mooUniformQaryPaperRealChainGaussianHypercontractive_of_stage
    {q : ℕ} [NeZero q]
    (hstage : MooUniformQaryPaperRealChainStageHypercontractive q) :
    MooUniformQaryPaperRealChainGaussianHypercontractive q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  let g : LongCodeRealFunc q R :=
    longCodePaperRealChainActiveInput (q := q) (R := R) d i h
  have hstage_succ := hstage γ d g (i.1 + 1) (Nat.succ_le_of_lt i.2)
  have hcube :
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            longCodePaperRealChainGaussianCubicMajorant
              (q := q) (R := R) γ d i h x y))
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            |longCodePaperRealChainPoly (q := q) (R := R) γ d g (i.1 + 1) x y| ^ (3 : ℕ))) := by
    refine avg_congr ?_
    intro x
    calc
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          longCodePaperRealChainGaussianCubicMajorant
            (q := q) (R := R) γ d i h x y)
        =
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          longCodePaperRealChainGaussianEval
            (q := q) (R := R) γ d i g (fun t : ℝ => |t| ^ (3 : ℕ)) x y) := by
          unfold longCodePaperRealChainGaussianCubicMajorant
            longCodePaperRealChainGaussianEval
          refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
          funext y
          rw [longCodePaperRealChainBase_activeInput_eq_zero
            (q := q) (R := R) γ d i h x y]
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro yk
          unfold longCodePaperRealGaussianBlock
          simp [g,
            longCodePaperRealChainCoordCoeff_activeInput_eq
              (q := q) (R := R) γ d i h x y]
      _ =
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          |longCodePaperRealChainPoly (q := q) (R := R) γ d g (i.1 + 1) x y| ^ (3 : ℕ)) := by
          rw [gaussianMean_longCodePaperRealChainGaussianEval_eq_pointwise_of_integrable
            (q := q) (R := R) γ d i g (fun t : ℝ => |t| ^ (3 : ℕ)) x
            (by
              simpa [longCodePaperRealChainPoly_succ_eq_base_add_gaussianBlock] using
                integrable_abs_cube_longCodePaperRealChainPoly
                  (q := q) (R := R) γ d g (i.1 + 1) x)]
          refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
          funext y
          rw [longCodePaperRealChainBase_activeInput_eq_zero
            (q := q) (R := R) γ d i h x y]
          rw [longCodePaperRealChainPoly_activeInput_succ_eq_gaussianBlock
            (q := q) (R := R) γ d i h x y]
          rw [longCodePaperRealChainGaussianBlock_activeInput_eq
            (q := q) (R := R) γ d i h x y]
          simp
  have hsq_succ :
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            (longCodePaperRealChainPoly (q := q) (R := R) γ d g (i.1 + 1) x y) ^ (2 : ℕ)))
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            (longCodePaperRealChainPoly (q := q) (R := R) γ d g i.1 x y) ^ (2 : ℕ))) := by
    simpa [longCodePaperRealChainTestAverage] using
      longCodePaperRealChainTestAverage_sq_succ_eq
        (q := q) (R := R) γ d g i.1 i.2
  have hsq :
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            Probability.avg (fun a : LongCodeValue q =>
              (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
                (Function.update x i a) y) ^ (2 : ℕ))))
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            (longCodePaperRealChainPoly (q := q) (R := R) γ d g i.1 x y) ^ (2 : ℕ))) := by
    calc
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            Probability.avg (fun a : LongCodeValue q =>
              (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
                (Function.update x i a) y) ^ (2 : ℕ))))
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            longCodePaperRealChainDiscreteEval
              (q := q) (R := R) γ d i g (fun t : ℝ => t ^ (2 : ℕ)) x y)) := by
          refine avg_congr ?_
          intro x
          refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
          funext y
          unfold longCodePaperRealChainDiscreteEval
          rw [longCodePaperRealChainBase_activeInput_eq_zero
            (q := q) (R := R) γ d i h x y]
          simp [g,
            longCodePaperRealChainDiscreteBlock_activeInput_eq
              (q := q) (R := R) γ d i h]
      _ =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            (longCodePaperRealChainPoly (q := q) (R := R) γ d g i.1 x y) ^ (2 : ℕ))) := by
          rw [avg_gaussianMean_longCodePaperRealChainDiscreteEval_eq_pointwise_of_thirdDerivBound
            (q := q) (R := R) γ d i g (fun t : ℝ => t ^ (2 : ℕ)) 0
            mooUniformThirdDerivBound_sq_zero]
          refine avg_congr ?_
          intro x
          refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
          funext y
          rw [longCodePaperRealChainBase_activeInput_eq_zero
            (q := q) (R := R) γ d i h x y]
          rw [longCodePaperRealChainPoly_activeInput_eq_discreteBlock
            (q := q) (R := R) γ d i h x y]
          rw [longCodePaperRealChainDiscreteBlock_activeInput_eq
            (q := q) (R := R) γ d i h x y]
          simp
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          longCodePaperRealChainGaussianCubicMajorant
            (q := q) (R := R) γ d i h x y))
      =
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          |longCodePaperRealChainPoly (q := q) (R := R) γ d g (i.1 + 1) x y| ^ (3 : ℕ))) := hcube
    _ ≤
    (8 * Real.sqrt q) ^ d *
      (Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            (longCodePaperRealChainPoly (q := q) (R := R) γ d g (i.1 + 1) x y) ^ (2 : ℕ))))
        ^ (3 / 2 : ℝ) := hstage_succ
    _ =
    (8 * Real.sqrt q) ^ d *
      (Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            Probability.avg (fun a : LongCodeValue q =>
              (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
                (Function.update x i a) y) ^ (2 : ℕ))))) ^ (3 / 2 : ℝ) := by
          rw [hsq_succ, hsq]

end

end UniqueGames.ConstantRegime
