import UniqueGames.LongCodeMOO.MixedPrefix.FutureSupportReduction

/-!
# UniqueGames.ConstantRegime.MixedPrefix.FutureUnsmoothedReduction

Reduction of the future-support target to an unsmoothed low-degree Fourier statement.

The smoothing operator does not create new Fourier support. Therefore the remaining generic
future-block support condition can be checked directly on the unsmoothed low-degree Fourier
coefficients.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Sharpened future-support target stated before smoothing. -/
def MooUniformQaryFutureLowDegreeNoBackSupport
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
      ∀ k : ℕ, ∀ hk : k < R,
        ∀ i : Fin R,
          k < i.1 →
          ∀ β : LongCodePoint q R,
            longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
            β i ≠ 0 →
            longCodeDegree (q := q) β ≤ d →
            β ⟨k, hk⟩ = 0

theorem mooUniformQaryFutureBlockNoBackSupport_of_lowDegreeNoBackSupport
    {q : ℕ} [NeZero q]
    (hsupport : MooUniformQaryFutureLowDegreeNoBackSupport q) :
    MooUniformQaryFutureBlockNoBackSupport q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf k hk i hki β hcoeff
  have hcoeff_formula :=
    longCodeFourierCoeff_smoothedLowDegreeLastCoordBlockC
      (q := q) (R := R) γ d i h β
  by_cases hpred : longCodeLastCoordBlockPred (q := q) d i β
  · rw [hcoeff_formula, ite_eq_left hpred] at hcoeff
    have hraw_ne : longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 := by
      intro hraw0
      exact hcoeff (by simp [hraw0])
    exact hsupport γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf k hk i hki β
      hraw_ne hpred.1 hpred.2.1
  · rw [hcoeff_formula, ite_eq_right hpred] at hcoeff
    simp at hcoeff

end

end UniqueGames.ConstantRegime
