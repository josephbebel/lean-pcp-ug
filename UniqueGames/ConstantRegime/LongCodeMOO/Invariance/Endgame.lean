import UniqueGames.LongCodeMOO.Coordinates.FinalSingleSwapTarget
import UniqueGames.LongCodeMOO.Invariance.Mean
import UniqueGames.ConstantRegime.LongCodeMOO.Invariance.Simplified

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.Invariance.Endgame

Conditional assembly of the uniform-`q` MOO invariance theorem.

This file records an abstract implication from two inputs:

* the one-coordinate single-swap theorem
  `MooUniformQarySingleSwapBlockBound q`;
* the Gaussian stability realization law
  `MooUniformQaryPrimitiveStabilityLaw q ρ`.

The second input is universal over primitive witnesses, unlike realization for a chosen
fixed-`ρ` canonical witness. The paper-bound-to-clip comparison in `Soundness.HonestSoundness`
chooses `γ = 1 - ρ` and pays the high-degree tail separately. The assembly here is conditional
on the universal stability law being supplied explicitly.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem mooUniformQaryThirdDerivInvariancePaperBound_of_singleSwapBlock_and_stability
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hswap : MooUniformQarySingleSwapBlockBound q)
    (hstab : MooUniformQaryPrimitiveStabilityLaw q ρ) :
    MooUniformQaryThirdDerivInvariancePaperBound q ρ := by
  refine mooUniformQaryThirdDerivInvariancePaperBound_of_primitive
    (q := q) ρ
    (mooUniformQaryThirdDerivInvariancePrimitive_of_singleSwapBlockBound
      (q := q) hswap)
    (mooUniformQaryPrimitiveMeanLaw_of_primitive (q := q))
    hstab

/-!
Unsupported stronger implication:
the proposed theorem

* `mooUniformQaryC3InvarianceTarget_of_singleSwapBlock_and_stability`

is intentionally not provided here.  Primitive theorem + primitive stability only recover the
paper-strength low-degree weighted-mass statement.  They do not by themselves control the
full `longCodeInner h (longCodeNoise ρ h)` term required by
`MooUniformQaryC3InvarianceTarget`.
-/

theorem mooUniformQaryThirdDerivInvariancePaperBound_simplified_of_singleSwapBlock_and_stability
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hswap : MooUniformQarySingleSwapBlockBound q)
    (hstab : MooUniformQaryPrimitiveStabilityLaw q ρ) :
    ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
      0 < γ →
      γ < 1 →
      1 ≤ d →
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
            ≤ (10 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ) ∧
          |longCodeLowDegreeWeightedFourierMass (q := q) (R := R) (1 - γ) d h -
              Gaussian.gaussianNoiseStability n ρ s|
            ≤ (10 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ) ∧
          ∀ Ψ : ℝ → ℝ, ∀ M : ℝ,
            MooUniformThirdDerivBound Ψ M →
            0 ≤ M →
            |Probability.avg (fun x : LongCodePoint q R =>
                Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
                gaussianMean n (fun z => Ψ (s z))|
              ≤ M * (10 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ) := by
  exact mooUniformQaryThirdDerivInvariancePaperBound_simplified (q := q) ρ
    (mooUniformQaryThirdDerivInvariancePaperBound_of_singleSwapBlock_and_stability
      (q := q) ρ hswap hstab)

end

end UniqueGames.ConstantRegime
