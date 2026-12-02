import UniqueGames.ConstantRegime.RealChain.WeightedParseval

/-!
# UniqueGames.ConstantRegime.RealChain.WeightedSecondMoment

Exact weighted `L²` identities for the real-basis paper chain.

The real-basis chain is built from the smoothed low-degree polynomial `(T_{1-γ} Q)^{≤ d}`.
Accordingly, its exact second moment is the weighted low-degree influence
`Inf_i^{≤ d}(T_{1-γ} Q)`, i.e. `longCodeLowDegreeWeightedInfluence ((1 - γ)^2)`.

This file records the corrected statement and the immediate reduction from the coefficient
square-mass law.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Correct exact second-moment law for the corrected real-basis chain. -/
def MooUniformQaryPaperRealChainWeightedSecondMomentLaw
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
              Probability.avg (fun a : LongCodeValue q =>
                (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
                  (Function.update x i a) y) ^ (2 : ℕ))))
          =
        longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i

/-- Correct exact coefficient-square-mass law for the real-basis chain. -/
def MooUniformQaryPaperRealChainWeightedCoeffSqMassLaw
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
        longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i

theorem mooUniformQaryPaperRealChainWeightedSecondMomentLaw_of_coeffSqMassLaw
    {q : ℕ} [NeZero q]
    (hmass : MooUniformQaryPaperRealChainWeightedCoeffSqMassLaw q) :
    MooUniformQaryPaperRealChainWeightedSecondMomentLaw q := by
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
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
      exact hmass γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i

theorem mooUniformQaryPaperRealChainWeightedSecondMomentLaw_le_influence
    {q R : ℕ} [NeZero q] {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (d : ℕ) (h : LongCodeRealFunc q R) (i : Fin R) :
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i
      ≤
    longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  apply longCodeLowDegreeWeightedInfluence_le_lowDegreeInfluence (q := q) (R := R)
  · positivity
  · have hsub : 0 ≤ 1 - γ := by
      linarith
    nlinarith

theorem mooUniformQaryPaperRealChainWeightedCoeffSqMassLaw_theorem
    {q : ℕ} [NeZero q] :
    MooUniformQaryPaperRealChainWeightedCoeffSqMassLaw q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  exact avg_gaussianMean_longCodePaperRealChainCoeffSqMass_eq_weightedInfluence
    (q := q) (R := R) γ d i h

theorem mooUniformQaryPaperRealChainWeightedSecondMomentLaw_theorem
    {q : ℕ} [NeZero q] :
    MooUniformQaryPaperRealChainWeightedSecondMomentLaw q := by
  exact mooUniformQaryPaperRealChainWeightedSecondMomentLaw_of_coeffSqMassLaw
    (q := q)
    mooUniformQaryPaperRealChainWeightedCoeffSqMassLaw_theorem

end

end UniqueGames.ConstantRegime
