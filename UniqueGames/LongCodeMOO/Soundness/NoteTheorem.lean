import UniqueGames.LongCodeMOO.Analytic.Package
import Gaussian.Borell.J.Basic

/-!
# Main theorems of the MOO long-code argument, conditional on the analytic package

The smoothed invariance-with-clipping theorem for the `q`-ary long-code test analysed with the
Mossel–O'Donnell–Oleszkiewicz (MOO) invariance principle, and its corollaries (single-function
local soundness, folded local soundness, and the outer labeling bound), each assuming the analytic
hypotheses bundled in `MooAnalyticPackageQary q ρ`.
-/

namespace UniqueGames
section
open Gaussian

noncomputable section

/-- Smoothed invariance with clipping: for `q ≥ 2`, the analytic package
`MooAnalyticPackageQary q ρ` implies the power-law estimate
`SmoothedInvarianceClipPowerLawQary q ρ`. -/
theorem mooSmoothedInvarianceWithClippingQary_of_analyticPackage_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hpkg : MooAnalyticPackageQary q ρ) :
    SmoothedInvarianceClipPowerLawQary q ρ := by
  exact smoothedInvarianceClipPowerLawQary_of_analyticPackage_of_two_le
    (q := q) ρ hq hpkg

/-- For `q ≥ 2` and `0 < ρ < 1`, the analytic package implies single-function local soundness
`SingleFunctionLocalSoundnessQary q ρ`. -/
theorem mooLocalSoundnessCorollary_of_analyticPackage_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpkg : MooAnalyticPackageQary q ρ) :
    SingleFunctionLocalSoundnessQary q ρ := by
  exact singleFunctionLocalSoundness_qary_of_analyticPackage_of_two_le
    (q := q) ρ hq hρ hpkg

/-- For `q ≥ 2`, `0 < ρ < 1` and `δ > 0`, the analytic package gives `τ > 0` and a degree `L`
for which folded local soundness holds with baseline `q · Γ_ρ(1/q)` and error `δ`. -/
theorem mooFoldedLocalSoundnessCorollary_of_analyticPackage_of_two_le
    {q R : ℕ} [NeZero q] [NeZero R] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpkg : MooAnalyticPackageQary q ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      LongCodeFoldedLocalSoundness (q := q) (R := R) (ρ := ρ)
        ((q : ℝ) * borelGamma ρ (1 / q)) δ L τ := by
  exact foldedLongCodeLocalSoundness_of_analyticPackage_of_two_le
    (q := q) (R := R) ρ hq hρ hpkg δ hδ

/-- Soundness of the long-code test from the analytic package: there are `τ > 0` and `Ldeg` such
that for every `M ≥ 2 Ldeg (1 - 1/q) / τ`, if a folded proof family is accepted with probability
above `q · Γ_ρ(1/q) + 2δ`, the outer game has a labeling of value at least
`(δ / (1 - q · Γ_ρ(1/q))) · (τ / 2) / M`. -/
theorem mooOuterLabelingCorollary_of_analyticPackage_of_two_le
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ δ : ℝ) (F : LongCodeProofFamily (q := q) G)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpkg : MooAnalyticPackageQary q ρ)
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
  exact exists_longCodeOuterLabeling_of_acceptance_gt_of_analyticPackage_of_two_le
    (q := q) (R := R) (D := D) G ρ δ F hq hρ hpkg hF hδ

end

end
end UniqueGames
