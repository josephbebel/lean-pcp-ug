import UniqueGames.LongCodeMOO.Invariance.Mean

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.Invariance.CanonicalWitness

Conditional paper-strength invariance from canonical Gaussian witness realization.

The primitive theorem asks for a Gaussian witness with a test-function comparison bound.
The stronger condition here also requires exact mean realization and, for every `ρ`,
Gaussian stability equal to the same low-degree Fourier mass at weight `1 - γ`.

This all-`ρ` realization condition, together with the primitive comparison for that witness,
implies the paper-strength invariance statement.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Exact mean realization and Gaussian stability at every `ρ` equal to the same
low-degree Fourier mass with weight `1 - γ`. -/
def IsMooUniformQaryCanonicalWitness
    (q : ℕ) [NeZero q]
    {R : ℕ} [NeZero R]
    (γ : ℝ) (d : ℕ)
    (h : LongCodeRealFunc q R)
    (W : MooGaussianWitness) : Prop :=
  gaussianMean W.n W.s =
    longCodeMean (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h) ∧
  ∀ ρ : ℝ,
    Gaussian.gaussianNoiseStability W.n ρ W.s =
      longCodeLowDegreeWeightedFourierMass (q := q) (R := R) (1 - γ) d h

/-- Existence of a primitive Gaussian witness satisfying the exact mean and all-correlation
stability conditions of `IsMooUniformQaryCanonicalWitness`. -/
def MooUniformQaryThirdDerivInvariancePrimitiveCanonical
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
      ∃ W : MooGaussianWitness,
        IsMooUniformQaryPrimitiveWitness q γ d τ h W ∧
        IsMooUniformQaryCanonicalWitness q γ d h W

theorem mooUniformQaryThirdDerivInvariancePaperBound_of_canonical
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hcanon : MooUniformQaryThirdDerivInvariancePrimitiveCanonical q) :
    MooUniformQaryThirdDerivInvariancePaperBound q ρ := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  rcases hcanon γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf with ⟨W, hW, hcan⟩
  refine ⟨W.n, W.s, W.measurable, W.integrableClampDiff, W.integrableClampDiffSq, ?_, ?_, ?_⟩
  · rcases hcan with ⟨hmeanReal, hstabReal⟩
    rw [hmeanReal, longCodeMean_smoothedLowDegreePart_eq_mean (q := q) (R := R) γ d h, hmean]
    have hnonneg :
        0 ≤ ((1 : ℝ) / 3) * d * (8 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ) := by
      positivity
    simpa using hnonneg
  · rcases hcan with ⟨hmeanReal, hstabReal⟩
    rw [hstabReal ρ]
    have hnonneg :
        0 ≤ ((1 : ℝ) / 3) * d * (8 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ) := by
      positivity
    simpa using hnonneg
  · intro Ψ M hC3
    have hbound := hW Ψ M hC3
    convert hbound using 1
    unfold mooUniformQaryPaperTestError mooUniformQaryPaperScalarError
    ring_nf

end

end UniqueGames.ConstantRegime
