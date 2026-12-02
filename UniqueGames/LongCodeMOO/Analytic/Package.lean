import UniqueGames.LongCodeMOO.Analytic.C3Concrete

/-!
# The analytic package for the long-code test

The structure `MooAnalyticPackageQary` bundles the two analytic inputs of the soundness
analysis of the `q`-ary long-code test via the Mossel–O'Donnell–Oleszkiewicz invariance
principle:

* a smooth family `ζ_λ` approximating `dist(·, [0, 1])²`, with third derivative `O(1/λ)`;
* the bounded-degree `C^3` invariance principle `MooBoundedDegreeC3InvarianceQary` for test
  functions with bounded third derivative.

The theorems below derive the power-law invariance statement, local soundness and the decoding
of outer labelings from the package.

The package is stronger than the invariance statement for primitive witnesses,
`MooUniformQaryA1PrimitiveTheorem`, because its field `hc3` also asks that the Gaussian witness
match the noise stability and the mean.
-/

namespace UniqueGames
section
open Gaussian

noncomputable section

/-- The analytic inputs of the long-code soundness analysis at noise rate `ρ`, for test
functions with uniformly bounded third derivative: a smooth family `zetaSmooth λ = ζ_λ` with
`hzeta`: `ζ_λ` approximates `dist(·, [0, 1])²` within `2 λ²` and `|ζ_λ'''| ≤ B / λ`; and `hc3`,
the bounded-degree `C^3` invariance principle. -/
structure MooAnalyticPackageQary (q : ℕ) [NeZero q] (ρ : ℝ) where
  zetaSmooth : ℝ → ℝ → ℝ
  hzeta : MooZetaSmoothApproximationC3Family MooUniformThirdDerivBound zetaSmooth
  hc3 : MooBoundedDegreeC3InvarianceQary MooUniformThirdDerivBound q ρ

/-- For `q ≥ 2`, the analytic package implies the power-law invariance statement. -/
theorem smoothedInvarianceClipPowerLawQary_of_analyticPackage_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hpkg : MooAnalyticPackageQary q ρ) :
    SmoothedInvarianceClipPowerLawQary q ρ := by
  exact smoothedInvarianceClipPowerLawQary_of_uniformThirdDeriv_of_two_le
    (q := q) ρ hpkg.zetaSmooth hq hpkg.hzeta hpkg.hc3

/-- Single-function local soundness from the analytic package. -/
theorem singleFunctionLocalSoundness_qary_of_analyticPackage_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpkg : MooAnalyticPackageQary q ρ) :
    SingleFunctionLocalSoundnessQary q ρ := by
  exact singleFunctionLocalSoundness_qary_of_uniformThirdDeriv_of_two_le
    (q := q) ρ hpkg.zetaSmooth hq hρ hpkg.hzeta hpkg.hc3

/-- Folded partition-family local soundness, with bound `q Γ_ρ(1/q)`, from the analytic package. -/
theorem foldedLongCodeLocalSoundness_of_analyticPackage_of_two_le
    {q R : ℕ} [NeZero q] [NeZero R] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpkg : MooAnalyticPackageQary q ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      LongCodeFoldedLocalSoundness (q := q) (R := R) (ρ := ρ)
        ((q : ℝ) * borelGamma ρ (1 / q)) δ L τ := by
  exact foldedLongCodeLocalSoundness_of_uniformThirdDeriv_of_two_le
    (q := q) (R := R) ρ hpkg.zetaSmooth hq hρ hpkg.hzeta hpkg.hc3 δ hδ

/-- Decoding from the analytic package: high verifier acceptance yields an outer labeling of
value at least `(δ / (1 - q Γ_ρ(1/q))) (τ / 2) / M`. -/
theorem exists_longCodeOuterLabeling_of_acceptance_gt_of_analyticPackage_of_two_le
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U] [DecidableEq G.U]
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
  exact exists_longCodeOuterLabeling_of_acceptance_gt_of_uniformThirdDeriv_of_two_le
    (q := q) (R := R) (D := D) G ρ δ hpkg.zetaSmooth F hq hρ hpkg.hzeta hpkg.hc3 hF hδ

end

end
end UniqueGames
