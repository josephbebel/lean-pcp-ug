import UniqueGames.LongCodeMOO.Analytic.NoteTargets

/-!
# The uniform `q`-ary invariance bound

This file states the uniform `q`-ary form of the bounded-degree `C^3` invariance principle of
Mossel, O'Donnell and Oleszkiewicz (MOO), "Noise stability of functions with low influences:
invariance and optimality", with the explicit loss `(M / 3) d (8 √q)^d τ^{1/2}`, as the
proposition `MooUniformQaryThirdDerivInvariancePaperBound`.

This bound does not imply `MooUniformQaryC3InvarianceTarget` directly. That target asks for a
full noise-stability comparison against `longCodeInner h (longCodeNoise ρ h)`, while the bound
here only controls the low-degree weighted Fourier mass; the high-degree tail has to be handled
separately. `UniqueGames.LongCodeMOO.Soundness.Honest` proves
`smoothedInvarianceClipWitnessQary_of_paperBound_of_explicitZeta` by choosing `γ = 1 - ρ`, so
that the low-degree weight matches the verifier noise `ρ`, and bounding the high-degree Fourier
tail separately. This is the form used in the local-soundness argument.
-/

namespace UniqueGames
section

noncomputable section

/-- The uniform-`q` bounded-degree `C^3` invariance bound at Gaussian noise rate `ρ`.

For every `γ ∈ (0, 1)`, `τ ∈ (0, 1/2)` and every `[0, 1]`-valued long-code function `h` with mean
`1 / q` and degree-`d` influences at most `τ`, there is a measurable Gaussian function `s` (with
`s - clamp s` integrable and square-integrable) whose Gaussian mean is within
`(1/3) d (8 √q)^d τ^{1/2}` of `1 / q`, whose Gaussian noise stability at `ρ` is within the same
error of the low-degree weighted Fourier mass of `h` at `1 - γ`, and which matches the smoothed
low-degree part of `h` against every `C^3` test function `Ψ` with `|Ψ'''| ≤ M` up to
`(M/3) d (8 √q)^d τ^{1/2}`. -/
def MooUniformQaryThirdDerivInvariancePaperBound
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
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
      ∃ n : ℕ, ∃ s : (Fin n → ℝ) → ℝ,
        Measurable s ∧
        MeasureTheory.Integrable
          (fun x => s x - Gaussian.clampFunction s x)
          (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ∧
        MeasureTheory.Integrable
          (fun x => (s x - Gaussian.clampFunction s x) ^ 2)
          (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ∧
        |gaussianMean n s - 1 / q|
          ≤ ((1 : ℝ) / 3) * d * (8 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ) ∧
        |longCodeLowDegreeWeightedFourierMass (q := q) (R := R) (1 - γ) d h -
            Gaussian.gaussianNoiseStability n ρ s|
          ≤ ((1 : ℝ) / 3) * d * (8 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ) ∧
        ∀ Ψ : ℝ → ℝ, ∀ M : ℝ,
          MooUniformThirdDerivBound Ψ M →
          |Probability.avg (fun x : LongCodePoint q R =>
              Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
              gaussianMean n (fun z => Ψ (s z))|
            ≤ ((M : ℝ) / 3) * d * (8 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ)

/-- The invariance bound implies itself; a named restatement of the hypothesis. -/
theorem mooUniformQaryThirdDerivInvariancePaperBound_id
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hpaper : MooUniformQaryThirdDerivInvariancePaperBound q ρ) :
    MooUniformQaryThirdDerivInvariancePaperBound q ρ := by
  exact hpaper

/-!
The invariance bound alone does not control the full noise-stability quantity required by
`MooUniformQaryC3InvarianceTarget`, so neither that target nor `MooAnalyticPackageQary` is
derived from it here. The local-soundness consequence goes instead through
`smoothedInvarianceClipWitnessQary_of_paperBound_of_explicitZeta`.
-/

end

end
end UniqueGames
