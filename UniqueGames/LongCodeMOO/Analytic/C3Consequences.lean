import UniqueGames.LongCodeMOO.Analytic.C3Reduction
import UniqueGames.LongCodeMOO.Soundness.Consequences

/-!
# Soundness consequences of `C^3` invariance

This file derives the soundness statements for the long-code test from two hypotheses: the
bounded-degree `C^3` invariance principle `MooBoundedDegreeC3InvarianceQary` and a compatible
smooth `ζ` family `MooZetaSmoothApproximationC3Family`. The consequences are the power-law
invariance statement, a nonempty candidate set at an outer vertex with high acceptance, and the
decoding statement: high acceptance of the verifier yields outer labelings of value bounded
below.
-/

namespace UniqueGames
section
open Gaussian

noncomputable section

/-- For `q ≥ 2`, `C^3` invariance and a compatible smooth `ζ` family imply the power-law
invariance statement `SmoothedInvarianceClipPowerLawQary`. -/
theorem smoothedInvarianceClipPowerLawQary_of_c3Invariance_of_two_le
    (C3Bound : (ℝ → ℝ) → ℝ → Prop)
    {q : ℕ} [NeZero q] (ρ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ)
    (hq : 2 ≤ q)
    (hζ : MooZetaSmoothApproximationC3Family C3Bound zetaSmooth)
    (hc3 : MooBoundedDegreeC3InvarianceQary C3Bound q ρ) :
    SmoothedInvarianceClipPowerLawQary q ρ := by
  exact smoothedInvarianceClipPowerLawQary_of_rawLowDegreeApprox_of_two_le
    (q := q) ρ hq
    (mooRawLowDegreeClippedApproxQary_of_c3Invariance C3Bound (q := q) ρ zetaSmooth hζ hc3)

/-- Acceptance above `q Γ_ρ(1/q) + δ` at an outer vertex yields a nonempty candidate set of
high-influence coordinates, assuming `C^3` invariance and a compatible smooth `ζ` family. -/
theorem longCodeCloudCandidate_nonempty_of_acceptance_gt_of_c3Invariance_of_two_le
    (C3Bound : (ℝ → ℝ) → ℝ → Prop)
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    (ρ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hζ : MooZetaSmoothApproximationC3Family C3Bound zetaSmooth)
    (hc3 : MooBoundedDegreeC3InvarianceQary C3Bound q ρ)
    (δ : ℝ) (hδ : 0 < δ)
    (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    {u : G.U}
    (hacc :
      ((q : ℝ) * borelGamma ρ (1 / q)) + δ <
        longCodeCloudAcceptance (q := q) G ρ F u) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      (longCodeCandidateSet
        (fun i a =>
          longCodeLowDegreeInfluence (q := q) (R := R) L
            (longCodeCloudFiber (q := q) G F u a) i) τ).Nonempty := by
  exact longCodeCloudCandidate_nonempty_of_acceptance_gt_of_rawLowDegreeApprox_of_two_le
    (q := q) (R := R) G ρ hq hρ
    (mooRawLowDegreeClippedApproxQary_of_c3Invariance C3Bound (q := q) ρ zetaSmooth hζ hc3)
    δ hδ F hF hacc

/-- Decoding from `C^3` invariance: there are `τ > 0` and a degree `Ldeg` such that, for every
`M ≥ 2 Ldeg (1 - 1/q) / τ`, if the verifier accepts with probability more than
`q Γ_ρ(1/q) + 2δ`, then some labeling of the outer game has value at least
`(δ / (1 - q Γ_ρ(1/q))) (τ / 2) / M`. -/
theorem exists_longCodeOuterLabeling_of_acceptance_gt_of_c3Invariance_of_two_le
    (C3Bound : (ℝ → ℝ) → ℝ → Prop)
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ δ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ) (F : LongCodeProofFamily (q := q) G)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hζ : MooZetaSmoothApproximationC3Family C3Bound zetaSmooth)
    (hc3 : MooBoundedDegreeC3InvarianceQary C3Bound q ρ)
    (hF : ∀ v, LongCodeFolded (F v))
    (hB : (q : ℝ) * borelGamma ρ (1 / q) < 1)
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
  exact exists_longCodeOuterLabeling_of_acceptance_gt_of_rawLowDegreeApprox_of_two_le
    (q := q) (R := R) (D := D) G ρ δ F hq hρ
    (mooRawLowDegreeClippedApproxQary_of_c3Invariance C3Bound (q := q) ρ zetaSmooth hζ hc3)
    hF hB hδ

/-- Contrapositive of `exists_longCodeOuterLabeling_of_acceptance_gt_of_c3Invariance_of_two_le`:
if every outer labeling has value below `(δ / (1 - q Γ_ρ(1/q))) (τ / 2) / M`, the verifier
accepts with probability at most `q Γ_ρ(1/q) + 2δ`. -/
theorem longCodeVerifierAcceptance_le_of_c3Invariance_outerValue_lt
    (C3Bound : (ℝ → ℝ) → ℝ → Prop)
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ δ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ) (F : LongCodeProofFamily (q := q) G)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hζ : MooZetaSmoothApproximationC3Family C3Bound zetaSmooth)
    (hc3 : MooBoundedDegreeC3InvarianceQary C3Bound q ρ)
    (hF : ∀ v, LongCodeFolded (F v))
    (hB : (q : ℝ) * borelGamma ρ (1 / q) < 1)
    (hδ : 0 < δ) :
    ∃ τ : ℝ, ∃ Ldeg : ℕ,
      0 < τ ∧
      ∀ {M : ℕ}, 0 < M →
        ((2 : ℝ) * Ldeg * (1 - 1 / q)) / τ ≤ (M : ℝ) →
        (∀ lambdaU : G.U → Fin R, ∀ lambdaV : G.V → Fin R,
          longCodeOuterValue G lambdaU lambdaV <
            (δ / (1 - (q : ℝ) * borelGamma ρ (1 / q))) * (τ / 2) / (M : ℝ)) →
        longCodeVerifierAcceptance (q := q) G ρ F
          ≤ ((q : ℝ) * borelGamma ρ (1 / q)) + 2 * δ := by
  exact longCodeVerifierAcceptance_le_of_rawLowDegreeApprox_outerValue_lt
    (q := q) (R := R) (D := D) G ρ δ F hq hρ
    (mooRawLowDegreeClippedApproxQary_of_c3Invariance C3Bound (q := q) ρ zetaSmooth hζ hc3)
    hF hB hδ

end

end
end UniqueGames
