import UniqueGames.LongCodeMOO.Analytic.C3Consequences
import UniqueGames.LongCodeMOO.Analytic.ThirdDerivBound
import Gaussian.Borell.J.BaselineBound
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# `C^3` consequences for uniformly bounded third derivatives

This file instantiates the results of `UniqueGames.LongCodeMOO.Analytic.C3Reduction` and
`UniqueGames.LongCodeMOO.Analytic.C3Consequences`, which take the test-function class as a
parameter `C3Bound`, at the concrete class `MooUniformThirdDerivBound`: `C^3` functions with
uniformly bounded third derivative.

The hypothesis `MooBoundedDegreeC3InvarianceQary MooUniformThirdDerivBound q ρ` asks for more
than the invariance statement for primitive witnesses, `MooUniformQaryA1PrimitiveTheorem`: the
same witness must also match the noise stability and the mean.
-/

namespace UniqueGames
section
open Gaussian

noncomputable section

/-- `ζ`-invariance from `C^3` invariance for uniformly bounded third derivatives. -/

theorem mooBoundedDegreeZetaInvarianceQary_of_uniformThirdDeriv
    {q : ℕ} [NeZero q] (ρ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ)
    (hζ : MooZetaSmoothApproximationC3Family MooUniformThirdDerivBound zetaSmooth)
    (hc3 : MooBoundedDegreeC3InvarianceQary MooUniformThirdDerivBound q ρ) :
    MooBoundedDegreeZetaInvarianceQary q ρ zetaSmooth := by
  exact mooBoundedDegreeZetaInvarianceQary_of_c3Invariance
    MooUniformThirdDerivBound (q := q) ρ zetaSmooth hζ hc3

/-- The fixed-degree hypothesis with truncation tail from `C^3` invariance for uniformly bounded
third derivatives. -/
theorem mooRawLowDegreeClippedApproxQary_of_uniformThirdDeriv
    {q : ℕ} [NeZero q] (ρ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ)
    (hζ : MooZetaSmoothApproximationC3Family MooUniformThirdDerivBound zetaSmooth)
    (hc3 : MooBoundedDegreeC3InvarianceQary MooUniformThirdDerivBound q ρ) :
    MooRawLowDegreeClippedApproxQary q ρ := by
  exact mooRawLowDegreeClippedApproxQary_of_c3Invariance
    MooUniformThirdDerivBound (q := q) ρ zetaSmooth hζ hc3

/-- The power-law invariance statement from `C^3` invariance for uniformly bounded third
derivatives (`q ≥ 2`). -/
theorem smoothedInvarianceClipPowerLawQary_of_uniformThirdDeriv_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ)
    (hq : 2 ≤ q)
    (hζ : MooZetaSmoothApproximationC3Family MooUniformThirdDerivBound zetaSmooth)
    (hc3 : MooBoundedDegreeC3InvarianceQary MooUniformThirdDerivBound q ρ) :
    SmoothedInvarianceClipPowerLawQary q ρ := by
  exact smoothedInvarianceClipPowerLawQary_of_c3Invariance_of_two_le
    MooUniformThirdDerivBound (q := q) ρ zetaSmooth hq hζ hc3

/-- Single-function local soundness from `C^3` invariance for uniformly bounded third
derivatives. -/
theorem singleFunctionLocalSoundness_qary_of_uniformThirdDeriv_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hζ : MooZetaSmoothApproximationC3Family MooUniformThirdDerivBound zetaSmooth)
    (hc3 : MooBoundedDegreeC3InvarianceQary MooUniformThirdDerivBound q ρ) :
    SingleFunctionLocalSoundnessQary q ρ := by
  exact singleFunctionLocalSoundness_qary_of_c3Invariance_of_two_le
    MooUniformThirdDerivBound (q := q) ρ zetaSmooth hq hρ hζ hc3

/-- Folded partition-family local soundness from `C^3` invariance for uniformly bounded third
derivatives. -/
theorem foldedLongCodeLocalSoundness_of_uniformThirdDeriv_of_two_le
    {q R : ℕ} [NeZero q] [NeZero R] (ρ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hζ : MooZetaSmoothApproximationC3Family MooUniformThirdDerivBound zetaSmooth)
    (hc3 : MooBoundedDegreeC3InvarianceQary MooUniformThirdDerivBound q ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      LongCodeFoldedLocalSoundness (q := q) (R := R) (ρ := ρ)
        ((q : ℝ) * borelGamma ρ (1 / q)) δ L τ := by
  exact foldedLongCodeLocalSoundness_of_c3Invariance_of_two_le
    MooUniformThirdDerivBound (q := q) (R := R) ρ zetaSmooth hq hρ hζ hc3 δ hδ

/-- Decoding from `C^3` invariance for uniformly bounded third derivatives: high verifier
acceptance yields an outer labeling of value at least
`(δ / (1 - q Γ_ρ(1/q))) (τ / 2) / M`. The hypothesis `q Γ_ρ(1/q) < 1` is discharged by
`Gaussian.q_mul_borelGamma_one_div_q_lt_one`. -/
theorem exists_longCodeOuterLabeling_of_acceptance_gt_of_uniformThirdDeriv_of_two_le
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ δ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ) (F : LongCodeProofFamily (q := q) G)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hζ : MooZetaSmoothApproximationC3Family MooUniformThirdDerivBound zetaSmooth)
    (hc3 : MooBoundedDegreeC3InvarianceQary MooUniformThirdDerivBound q ρ)
    (hF : ∀ v, LongCodeFolded (F v))
    (hδ : 0 < δ) :
    ∃ τ : ℝ, ∃ Ldeg : ℕ,
      0 < τ ∧
      ∀ {M : ℕ}, 0 < M →
        ((2 : ℝ) * Ldeg * (1 - 1 / q)) / τ ≤ (M : ℝ) →
        ((q : ℝ) * borelGamma ρ (1 / q)) + 2 * δ <
          longCodeVerifierAcceptance (q := q) G ρ F →
        ∃ lambdaU : G.U → Fin R, ∃ lambdaV : G.V → Fin R,
          (δ / (1 - (q : ℝ) * borelGamma ρ (1 / q))) * (τ / 2) / (M : ℝ)
            ≤ longCodeOuterValue G lambdaU lambdaV := by
  exact exists_longCodeOuterLabeling_of_acceptance_gt_of_c3Invariance_of_two_le
    MooUniformThirdDerivBound (q := q) (R := R) (D := D) G ρ δ zetaSmooth F hq hρ hζ hc3 hF
    (Gaussian.q_mul_borelGamma_one_div_q_lt_one q hq hρ) hδ

end

end
end UniqueGames
