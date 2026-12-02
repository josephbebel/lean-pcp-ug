import UniqueGames.ConstantRegime.RealChain.Endgame.HypercontractiveReduction

/-!
# UniqueGames.ConstantRegime.RealChain.SecondMomentReduction

Exact reduction of the real-chain second-moment law to an averaged coefficient square-mass law.

Pointwise in the outer variables `(x,y)`, the active discrete block has square expectation equal
to the real-coordinate coefficient square-mass. Therefore the only remaining content in the
paper-style identity `E[R_t^2] = Inf_i(Q)` is to prove the averaged coefficient mass formula.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Exact averaged coefficient-mass law for the corrected real-basis chain. -/
def MooUniformQaryPaperRealChainCoeffSqMassLaw
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ i : Fin R,
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainCoeffSqMass (q := q) (R := R) γ d i h x y))
          =
        longCodeLowDegreeInfluence (q := q) (R := R) d h i

theorem mooUniformQaryPaperRealChainSecondMomentLaw_of_coeffSqMassLaw
    {q : ℕ} [NeZero q]
    (hmass : MooUniformQaryPaperRealChainCoeffSqMassLaw q) :
    MooUniformQaryPaperRealChainSecondMomentLaw q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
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
          longCodePaperRealChainCoeffSqMass (q := q) (R := R) γ d i h x y)) := by
        refine Probability.avg_eq_of_const ?_
        intro x
        refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
        funext y
        simpa [longCodePaperRealChainCoeffSqMass] using
          avg_sq_longCodePaperRealChainDiscreteBlock_update_eq_sum_sq_realCoeff
            (q := q) (R := R) γ d i h x y
    _ =
    longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
      exact hmass γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i

end

end UniqueGames.ConstantRegime
