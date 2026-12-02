import UniqueGames.LongCodeMOO.Analytic.ThirdDerivBound
import UniqueGames.LongCodeMOO.Zeta.TruncationDeterministic
import Gaussian.NoiseStability.Clamp

/-!
# The primitive invariance statement

Basic definitions for the uniform-`q` Mossel–O'Donnell–Oleszkiewicz (MOO) invariance theorem:
the explicit error terms, Gaussian witnesses (`MooGaussianWitness`), and the primitive
invariance statement `MooUniformQaryThirdDerivInvariancePrimitive`, which compares the smoothed
low-degree part of a long-code function with a Gaussian witness against every `C^3` test
function whose third derivative is bounded (`MooUniformThirdDerivBound`).

The primitive test-function comparison does not by itself give the mean and noise-stability
comparisons in `MooUniformQaryThirdDerivInvariancePaperBound`; those need separate arguments.
-/

namespace UniqueGames
section

noncomputable section

/-- The scalar error `(1/3) d (8 √q)^d τ^{1/2}` of the uniform-`q`, `r = 3` MOO invariance
theorem. -/
def mooUniformQaryPaperScalarError
    (q : ℕ) [NeZero q] (d : ℕ) (τ : ℝ) : ℝ :=
  ((1 : ℝ) / 3) * d * (8 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ)

/-- The test-function error `M · mooUniformQaryPaperScalarError q d τ` for a test function whose
third derivative is bounded by `M`. -/
def mooUniformQaryPaperTestError
    (q : ℕ) [NeZero q] (d : ℕ) (τ M : ℝ) : ℝ :=
  M * mooUniformQaryPaperScalarError q d τ

/-- A Gaussian witness: a measurable function `s` of `n` standard Gaussian coordinates such that
`s - clamp s` (the excess of `s` outside `[0, 1]`) is integrable and square-integrable. -/
structure MooGaussianWitness where
  n : ℕ
  s : (Fin n → ℝ) → ℝ
  measurable : Measurable s
  integrableClampDiff :
    MeasureTheory.Integrable
      (fun x => s x - Gaussian.clampFunction s x)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
  integrableClampDiffSq :
    MeasureTheory.Integrable
      (fun x => (s x - Gaussian.clampFunction s x) ^ 2)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

/-- `W` is a primitive witness for `h`: for every test function `Ψ` with
`MooUniformThirdDerivBound Ψ M`, the expectation of `Ψ` applied to the smoothed low-degree part
`longCodeSmoothedLowDegreePart γ d h` differs from the Gaussian expectation of `Ψ ∘ W.s` by at
most `mooUniformQaryPaperTestError q d τ M`. -/
def IsMooUniformQaryPrimitiveWitness
    (q : ℕ) [NeZero q]
    {R : ℕ} [NeZero R]
    (γ : ℝ) (d : ℕ) (τ : ℝ)
    (h : LongCodeRealFunc q R)
    (W : MooGaussianWitness) : Prop :=
  ∀ Ψ : ℝ → ℝ, ∀ M : ℝ,
    MooUniformThirdDerivBound Ψ M →
    |Probability.avg (fun x : LongCodePoint q R =>
        Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
        gaussianMean W.n (fun z => Ψ (W.s z))|
      ≤ mooUniformQaryPaperTestError q d τ M

/-- The primitive uniform-`q` invariance theorem, as a proposition: for every `γ ∈ (0, 1)`,
`τ ∈ (0, 1/2)` and every `[0, 1]`-valued `h` with mean `1 / q` and all degree-`d` influences at
most `τ`, a primitive witness exists. -/
def MooUniformQaryThirdDerivInvariancePrimitive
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
        IsMooUniformQaryPrimitiveWitness q γ d τ h W

end

end
end UniqueGames
