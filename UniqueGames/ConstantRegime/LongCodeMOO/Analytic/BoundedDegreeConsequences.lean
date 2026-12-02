import UniqueGames.LongCodeMOO.Analytic.BoundedDegreeReduction
import UniqueGames.LongCodeMOO.Soundness.Consequences

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.Analytic.BoundedDegreeConsequences

Final soundness consequences of the bounded-degree MOO witness interface from
the MOO long-code route.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

noncomputable section

theorem smoothedInvarianceClipPowerLawQary_of_boundedDegreeWitness_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hw : MooBoundedDegreeWitnessQary q ρ) :
    SmoothedInvarianceClipPowerLawQary q ρ := by
  exact smoothedInvarianceClipPowerLawQary_of_rawLowDegreeApprox_of_two_le
    (q := q) ρ hq
    (mooRawLowDegreeClippedApproxQary_of_boundedDegreeWitness (q := q) ρ hw)

theorem exists_longCodeOuterLabeling_of_acceptance_gt_of_boundedDegreeWitness_of_two_le
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U] [DecidableEq G.U]
    (ρ δ : ℝ) (F : LongCodeProofFamily (q := q) G)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hw : MooBoundedDegreeWitnessQary q ρ)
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
    (mooRawLowDegreeClippedApproxQary_of_boundedDegreeWitness (q := q) ρ hw)
    hF hB hδ

theorem longCodeVerifierAcceptance_le_of_boundedDegreeWitness_outerValue_lt
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U] [DecidableEq G.U]
    (ρ δ : ℝ) (F : LongCodeProofFamily (q := q) G)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hw : MooBoundedDegreeWitnessQary q ρ)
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
    (mooRawLowDegreeClippedApproxQary_of_boundedDegreeWitness (q := q) ρ hw)
    hF hB hδ

end

end UniqueGames.ConstantRegime
