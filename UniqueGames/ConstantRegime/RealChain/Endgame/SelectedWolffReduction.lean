import UniqueGames.ConstantRegime.RealChain.Endgame.Witness
import UniqueGames.ConstantRegime.RealChain.Endgame.WeightedWolff
import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.Reduction
import UniqueGames.ConstantRegime.LongCodeMOO.Soundness.HonestZeta
import UniqueGames.LongCodeMOO.Zeta.Gluing

/-!
# UniqueGames.ConstantRegime.RealChain.Endgame.SelectedWolffReduction

Selected-`lam`, fixed-`γ = mooPaperWolffGamma q` signed real-chain comparison.

The weighted corrected-mass scalar-gap route does not supply a valid pointwise comparison from
`|ζ''(B)| * V` to a nonnegative scalar profile difference. The correct local object is the signed
real-chain common-approximation term, where the first two moments cancel and the comparison is
driven by the cubic Taylor remainder.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Concrete third-derivative bound for the rescaled explicit witness family. -/
lemma mooExplicitZetaWitness_thirdDerivBound_of_pos
    {lam : ℝ} (hlam : 0 < lam) :
    MooUniformThirdDerivBound (mooExplicitZetaWitness lam)
      (mooExplicitZetaWitnessThirdDerivConst / lam) := by
  have hsqrt3 : 0 < Real.sqrt 3 := by
    positivity
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := hsqrt3.ne'
  have hc3 :=
    mooExplicitZetaC3Bound (lam / Real.sqrt 3) (div_pos hlam hsqrt3)
  have hscale :
      40 / (lam / Real.sqrt 3) =
        mooExplicitZetaWitnessThirdDerivConst / lam := by
    field_simp [hsqrt3_ne, hlam.ne']
    simp [mooExplicitZetaWitnessThirdDerivConst]
  simpa [mooExplicitZetaWitness, hscale] using hc3

/-- Selected-`lam`, fixed-`γ` signed single-swap bound for the explicit witness family. -/
def MooUniformQaryPaperRealChainSelectedLamWolffGammaSingleSwapBound
    (q : ℕ) [NeZero q] : Prop :=
  ∀ η : ℝ, 0 < η →
    ∀ d : ℕ, ∀ τ : ℝ,
      0 < τ →
      τ < 1 / 2 →
      ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
        (∀ x, 0 ≤ h x) →
        (∀ x, h x ≤ 1) →
        longCodeMean h = 1 / q →
        (∀ i : Fin R,
          longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
        ∀ i : Fin R,
          let lam : ℝ := mooExplicitZetaConcreteQLinkedLamSelected q η
          |Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                (fun y =>
                  longCodePaperRealChainDiscreteEval
                    (q := q) (R := R) (mooPaperWolffGamma q) d i h
                    (mooExplicitZetaWitness lam) x y -
                  longCodePaperRealChainGaussianEval
                    (q := q) (R := R) (mooPaperWolffGamma q) d i h
                    (mooExplicitZetaWitness lam) x y))|
            ≤
          (mooExplicitZetaWitnessThirdDerivConst / lam) *
            ((1 : ℝ) / 3) *
              (8 * Real.sqrt q) ^ d *
                (longCodeLowDegreeInfluence
                  (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

theorem mooUniformQaryPaperRealChainSelectedLamWolffGammaSingleSwapBound_wolff
    {q : ℕ} [NeZero q] :
    MooUniformQaryPaperRealChainSelectedLamWolffGammaSingleSwapBound q := by
  intro η hη d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  let γ : ℝ := mooPaperWolffGamma q
  let lam : ℝ := mooExplicitZetaConcreteQLinkedLamSelected q η
  let M : ℝ := mooExplicitZetaWitnessThirdDerivConst / lam
  have hγ0 : 0 < γ := mooPaperWolffGamma_pos q
  have hγ1 : γ < 1 := mooPaperWolffGamma_lt_one q
  have hlam : 0 < lam := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_pos (q := q) hη
  have hC3 : MooUniformThirdDerivBound (mooExplicitZetaWitness lam) M := by
    simpa [M] using mooExplicitZetaWitness_thirdDerivBound_of_pos (lam := lam) hlam
  have hfactor_nonneg : 0 ≤ M * ((1 : ℝ) / 6) := by
    have hM_nonneg : 0 ≤ M := mooUniformThirdDerivBound_nonneg hC3
    positivity
  have hdisc :
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y => longCodePaperRealChainDiscreteCubicMajorant
            (q := q) (R := R) γ d i h x y))
        ≤
      (8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) :=
    (mooUniformQaryPaperRealChainDiscreteCubicBound_wolff (q := q))
      γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
  have hgauss :
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y => longCodePaperRealChainGaussianCubicMajorant
            (q := q) (R := R) γ d i h x y))
        ≤
      (8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) :=
    (mooUniformQaryPaperRealChainGaussianCubicBound_wolff (q := q))
      γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
  calc
    |Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            longCodePaperRealChainDiscreteEval
              (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x y -
            longCodePaperRealChainGaussianEval
              (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x y))|
      ≤
    M * ((1 : ℝ) / 6) * (
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y => longCodePaperRealChainDiscreteCubicMajorant
            (q := q) (R := R) γ d i h x y)) +
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y => longCodePaperRealChainGaussianCubicMajorant
            (q := q) (R := R) γ d i h x y))) := by
        exact
          abs_avg_longCodePaperRealChainCommonApprox_le
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) M hC3
    _ ≤
      M * ((1 : ℝ) / 6) * (
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) +
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := by
            exact mul_le_mul_of_nonneg_left (add_le_add hdisc hgauss) hfactor_nonneg
    _ =
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        ((1 : ℝ) / 3) *
          (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence
              (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
                dsimp [M]
                ring

/-- Single-swap block bound from the real-chain Wolff cubic estimates. -/
theorem mooUniformQarySingleSwapBlockBound_of_realChainWeightedHypercontractive_wolff
    {q : ℕ} [NeZero q] :
    MooUniformQarySingleSwapBlockBound q := by
  exact
    mooUniformQarySingleSwapBlockBound_of_realChainCubicData
      (q := q)
      (mooUniformQaryPaperRealChainDiscreteCubicBound_wolff (q := q))
      (mooUniformQaryPaperRealChainGaussianCubicBound_wolff (q := q))

end

end UniqueGames.ConstantRegime
