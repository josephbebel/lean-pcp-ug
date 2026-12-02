import UniqueGames.ConstantRegime.RealChain.Endpoint.Domination
import UniqueGames.ConstantRegime.RealChain.Gaussian.Resampling
import UniqueGames.LongCodeMOO.RealChain.AveragedBasic
import UniqueGames.LongCodeMOO.Coordinates.FinalSingleSwapTarget

/-!
# UniqueGames.ConstantRegime.RealChain.Endgame.Witness

Primitive Gaussian witness packaging for the corrected real-basis replacement chain.

This file packages the corrected endpoint itself as a `MooGaussianWitness` and derives the
primitive single-swap block bound directly from:

* the concrete increment realization theorem for the real-basis chain;
* the concrete endpoint identity at time `R`;
* the discrete and Gaussian cubic bounds on the real-basis chain.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

lemma gaussianMean_neg
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    Gaussian.gaussianMean n (fun x => -f x) = -Gaussian.gaussianMean n f := by
  unfold Gaussian.gaussianMean _root_.gaussianMean
  simpa using MeasureTheory.integral_neg (f := f)

def longCodePaperRealChainEndpointWitness
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    MooGaussianWitness where
  n := longCodePaperRealGaussianDim q R
  s := longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h
  measurable := measurable_longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h
  integrableClampDiff :=
    integrable_sub_clamp_longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h
  integrableClampDiffSq :=
    integrable_sq_sub_clamp_longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h

theorem mooUniformQarySingleSwapBlockBound_of_realChainCubicData
    {q : ℕ} [NeZero q]
    (hdisc3 : MooUniformQaryPaperRealChainDiscreteCubicBound q)
    (hgauss3 : MooUniformQaryPaperRealChainGaussianCubicBound q) :
    MooUniformQarySingleSwapBlockBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  refine ⟨longCodePaperRealChainEndpointWitness (q := q) (R := R) γ d h, ?_⟩
  intro Ψ M hC3
  let G : ℕ → ℝ := longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ
  let B : ℕ → ℝ := fun k =>
    if hk : k < R then
      (8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ))
    else 0
  refine ⟨G, B, ?_, ?_, ?_, ?_⟩
  · simp [G]
  · simp [G, longCodePaperRealChainEndpointWitness]
  · intro k hk
    have hMnonneg : 0 ≤ M * ((1 : ℝ) / 6) := by
      have hM0 : 0 ≤ M := mooUniformThirdDerivBound_nonneg hC3
      positivity
    rw [show G (k + 1) - G k =
        longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ (k + 1) -
          longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ k by rfl]
    rw [mooUniformQaryPaperRealChainIncrementRealization_theorem
      (q := q) γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 ⟨k, hk⟩]
    calc
      |Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainGaussianEval
                (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y -
              longCodePaperRealChainDiscreteEval
                (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y))|
        =
      |Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainDiscreteEval
                (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y -
              longCodePaperRealChainGaussianEval
                (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y))| := by
            have havgneg :
                Probability.avg (fun x : LongCodePoint q R =>
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun y =>
                      longCodePaperRealChainGaussianEval
                        (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y -
                      longCodePaperRealChainDiscreteEval
                        (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y)) =
                Probability.avg (fun x : LongCodePoint q R =>
                  -Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun y =>
                      longCodePaperRealChainDiscreteEval
                        (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y -
                      longCodePaperRealChainGaussianEval
                        (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y)) := by
              refine avg_congr ?_
              intro x
              have hneg :
                  (fun y =>
                    longCodePaperRealChainGaussianEval
                      (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y -
                    longCodePaperRealChainDiscreteEval
                      (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y)
                    =
                  (fun y =>
                    -(longCodePaperRealChainDiscreteEval
                      (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y -
                      longCodePaperRealChainGaussianEval
                        (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y)) := by
                    funext y
                    ring
              rw [hneg, gaussianMean_neg]
            rw [havgneg]
            unfold Probability.avg
            simp only [Finset.sum_neg_distrib]
            let S : ℝ :=
              ∑ x : LongCodePoint q R,
                Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                  (fun y =>
                    longCodePaperRealChainDiscreteEval
                      (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y -
                    longCodePaperRealChainGaussianEval
                      (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y)
            change |(-S) / ↑(Fintype.card (LongCodePoint q R))| =
                |S / ↑(Fintype.card (LongCodePoint q R))|
            have hdiv :
                (-S) / ↑(Fintype.card (LongCodePoint q R)) =
                  -(S / ↑(Fintype.card (LongCodePoint q R))) := by
              ring
            rw [hdiv, abs_neg]
      _ ≤
        M * ((1 : ℝ) / 6) * (
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y => longCodePaperRealChainDiscreteCubicMajorant
                (q := q) (R := R) γ d ⟨k, hk⟩ h x y)) +
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y => longCodePaperRealChainGaussianCubicMajorant
                (q := q) (R := R) γ d ⟨k, hk⟩ h x y))) := by
            exact abs_avg_longCodePaperRealChainCommonApprox_le
              (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ M hC3
      _ ≤
        M * ((1 : ℝ) / 6) *
          ((8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ)) +
           (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ))) := by
            have hdisc :
                Probability.avg (fun x : LongCodePoint q R =>
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun y => longCodePaperRealChainDiscreteCubicMajorant
                      (q := q) (R := R) γ d ⟨k, hk⟩ h x y))
                  ≤
                (8 * Real.sqrt q) ^ d *
                  (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ)) :=
              hdisc3 γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf ⟨k, hk⟩
            have hgauss :
                Probability.avg (fun x : LongCodePoint q R =>
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun y => longCodePaperRealChainGaussianCubicMajorant
                      (q := q) (R := R) γ d ⟨k, hk⟩ h x y))
                  ≤
                (8 * Real.sqrt q) ^ d *
                  (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ)) :=
              hgauss3 γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf ⟨k, hk⟩
            have hsum :
                Probability.avg (fun x : LongCodePoint q R =>
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun y => longCodePaperRealChainDiscreteCubicMajorant
                      (q := q) (R := R) γ d ⟨k, hk⟩ h x y)) +
                Probability.avg (fun x : LongCodePoint q R =>
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun y => longCodePaperRealChainGaussianCubicMajorant
                      (q := q) (R := R) γ d ⟨k, hk⟩ h x y))
                  ≤
                (8 * Real.sqrt q) ^ d *
                    (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ)) +
                  (8 * Real.sqrt q) ^ d *
                    (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ)) := by
              linarith
            exact mul_le_mul_of_nonneg_left hsum hMnonneg
      _ = M * ((1 : ℝ) / 3) * B k := by
          simp [B, hk]
          ring
  · intro k hk
    simp [B, hk]

end

end UniqueGames.ConstantRegime
