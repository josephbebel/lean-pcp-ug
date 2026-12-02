import UniqueGames.ConstantRegime.MixedPrefix.GenericObstruction

/-!
# UniqueGames.ConstantRegime.Coordinates.NonGaussianBoundary

Degeneracy forced by the non-Gaussian sharp hypotheses.

Combining future-coordinate no-back-support with the active fiber-second-moment law forces all
low-degree influences to vanish under the stated boundedness, mean, and parameter hypotheses.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem mooUniformQaryAllLowDegreeInfluences_eq_zero_of_nonGaussianSharpTargets
    {q : ℕ} [NeZero q] {γ : ℝ}
    (hfuture : MooUniformQaryFutureLowDegreeNoBackSupport q)
    (hlaw : MooUniformQaryActiveFiberSecondMomentLaw q)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {R : ℕ} [NeZero R] (d : ℕ) (τ : ℝ) (h : LongCodeRealFunc q R)
    (hh0 : ∀ x, 0 ≤ h x)
    (hh1 : ∀ x, h x ≤ 1)
    (hmean : longCodeMean h = 1 / q)
    (hinf : ∀ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) :
    ∀ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) d h i = 0 := by
  exact
    longCodeLowDegreeInfluence_eq_zero_of_futureLowDegreeNoBackSupport_and_activeFiberSecondMomentLaw
      (q := q) hfuture hlaw hγ0 hγ1 d τ h hh0 hh1 hmean hinf hτ0 hτ1

theorem mooUniformQaryNoPositiveLowDegreeInfluence_of_nonGaussianSharpTargets
    {q : ℕ} [NeZero q] {γ : ℝ}
    (hfuture : MooUniformQaryFutureLowDegreeNoBackSupport q)
    (hlaw : MooUniformQaryActiveFiberSecondMomentLaw q)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {R : ℕ} [NeZero R] (d : ℕ) (τ : ℝ) (h : LongCodeRealFunc q R)
    (hh0 : ∀ x, 0 ≤ h x)
    (hh1 : ∀ x, h x ≤ 1)
    (hmean : longCodeMean h = 1 / q)
    (hinf : ∀ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) :
    ¬ ∃ i : Fin R, 0 < longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  intro hpos
  rcases hpos with ⟨i, hi⟩
  have hzero :=
    mooUniformQaryAllLowDegreeInfluences_eq_zero_of_nonGaussianSharpTargets
      (q := q) hfuture hlaw hγ0 hγ1 d τ h hh0 hh1 hmean hinf hτ0 hτ1 i
  linarith

end

end UniqueGames.ConstantRegime
