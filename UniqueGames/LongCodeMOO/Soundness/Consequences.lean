import UniqueGames.LongCodeMOO.Boundary
import UniqueGames.LongCodeMOO.Analytic.Targets
import UniqueGames.LongCode.Soundness.Concrete

/-!
# Soundness of the MOO long-code test from a power-law invariance estimate

Consequences of the power-law invariance / clipping estimate `SmoothedInvarianceClipPowerLawQary`
for the `q`-ary long-code test analysed with the Mossel–O'Donnell–Oleszkiewicz (MOO) invariance
principle. The file combines the reduction of `UniqueGames.LongCodeMOO.Boundary` with the
long-code composition theorem:

* the power-law estimate implies folded local soundness;
* folded local soundness yields an outer labeling of value bounded below whenever the verifier's
  acceptance exceeds the Gaussian baseline `q · Γ_ρ(1/q)` by `2δ`, and, contrapositively, bounds
  the acceptance when every outer labeling has small value.

The same conclusions are derived from the fixed-degree estimates `MooLowDegreeClippedApproxQary`
and `MooRawLowDegreeClippedApproxQary`.
-/

namespace UniqueGames
section
open Gaussian

noncomputable section

/-- The power-law estimate `SmoothedInvarianceClipPowerLawQary q ρ` gives, for every `δ > 0`, a
degree `Ldeg` and threshold `τ > 0` for which folded local soundness holds with baseline
`q · Γ_ρ(1/q)` and error `δ`. (Despite the name, the conclusion is local soundness, not an outer
labeling.) -/
theorem exists_longCodeOuterLabeling_of_powerLaw
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ δ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpow : SmoothedInvarianceClipPowerLawQary q ρ)
    (hδ : 0 < δ) :
    ∃ τ : ℝ, ∃ Ldeg : ℕ,
      0 < τ ∧
      LongCodeFoldedLocalSoundness (q := q) (R := R) ρ
        ((q : ℝ) * borelGamma ρ (1 / q)) δ Ldeg τ := by
  exact foldedLongCodeLocalSoundness_of_powerLaw
    (q := q) (R := R) ρ hq hρ hpow δ hδ

/-- Soundness of the long-code test from the power-law estimate: there are `τ > 0` and `Ldeg`
such that for every `M ≥ 2 Ldeg (1 - 1/q) / τ`, if a folded proof family is accepted with
probability above `q · Γ_ρ(1/q) + 2δ`, then the outer game has a labeling of value at least
`(δ / (1 - q · Γ_ρ(1/q))) · (τ / 2) / M`. -/
theorem exists_longCodeOuterLabeling_of_acceptance_gt_of_powerLaw
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ δ : ℝ) (F : LongCodeProofFamily (q := q) G)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpow : SmoothedInvarianceClipPowerLawQary q ρ)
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
  rcases exists_longCodeOuterLabeling_of_powerLaw
      (q := q) (R := R) (D := D) G ρ δ hq hρ hpow hδ with
    ⟨τ, Ldeg, hτ, hlocal⟩
  refine ⟨τ, Ldeg, hτ, ?_⟩
  intro M hM hMbound hacc
  exact exists_longCodeOuterLabeling_of_foldedLocalSoundness
    (q := q) (R := R) (D := D) (M := M) G ρ
    ((q : ℝ) * borelGamma ρ (1 / q)) δ τ Ldeg F hF
    hlocal ⟨le_of_lt hρ.1, le_of_lt hρ.2⟩ hB (le_of_lt hδ) hτ hM hMbound hacc

/-- Contrapositive form of `exists_longCodeOuterLabeling_of_acceptance_gt_of_powerLaw`: if every
outer labeling has value below `(δ / (1 - q · Γ_ρ(1/q))) · (τ / 2) / M`, every folded proof family
is accepted with probability at most `q · Γ_ρ(1/q) + 2δ`. -/
theorem longCodeVerifierAcceptance_le_of_powerLaw_outerValue_lt
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ δ : ℝ) (F : LongCodeProofFamily (q := q) G)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpow : SmoothedInvarianceClipPowerLawQary q ρ)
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
  rcases exists_longCodeOuterLabeling_of_powerLaw
      (q := q) (R := R) (D := D) G ρ δ hq hρ hpow hδ with
    ⟨τ, Ldeg, hτ, hlocal⟩
  refine ⟨τ, Ldeg, hτ, ?_⟩
  intro M hM hMbound hval
  exact longCodeVerifierAcceptance_le_of_foldedLocalSoundness_outerValue_lt
    (q := q) (R := R) (D := D) (M := M) G ρ
    ((q : ℝ) * borelGamma ρ (1 / q)) δ τ Ldeg F hF
    hlocal ⟨le_of_lt hρ.1, le_of_lt hρ.2⟩ hB (le_of_lt hδ) hτ hM hMbound hval

/-- `exists_longCodeOuterLabeling_of_acceptance_gt_of_powerLaw` with the power-law estimate
derived from the fixed-degree estimate `MooLowDegreeClippedApproxQary`. -/
theorem exists_longCodeOuterLabeling_of_acceptance_gt_of_lowDegreeApprox_of_two_le
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ δ : ℝ) (F : LongCodeProofFamily (q := q) G)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (happrox : MooLowDegreeClippedApproxQary q ρ)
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
  exact exists_longCodeOuterLabeling_of_acceptance_gt_of_powerLaw
    (q := q) (R := R) (D := D) G ρ δ F hq hρ
    (smoothedInvarianceClipPowerLawQary_of_lowDegreeApprox_of_two_le
      (q := q) ρ hq happrox)
    hF hB hδ

/-- `exists_longCodeOuterLabeling_of_acceptance_gt_of_powerLaw` with the power-law estimate
derived from the degree-dependent estimate `MooRawLowDegreeClippedApproxQary`. -/
theorem exists_longCodeOuterLabeling_of_acceptance_gt_of_rawLowDegreeApprox_of_two_le
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ δ : ℝ) (F : LongCodeProofFamily (q := q) G)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hraw : MooRawLowDegreeClippedApproxQary q ρ)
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
  exact exists_longCodeOuterLabeling_of_acceptance_gt_of_powerLaw
    (q := q) (R := R) (D := D) G ρ δ F hq hρ
    (smoothedInvarianceClipPowerLawQary_of_rawLowDegreeApprox_of_two_le
      (q := q) ρ hq hraw)
    hF hB hδ

/-- `longCodeVerifierAcceptance_le_of_powerLaw_outerValue_lt` with the power-law estimate derived
from the degree-dependent estimate `MooRawLowDegreeClippedApproxQary`. -/
theorem longCodeVerifierAcceptance_le_of_rawLowDegreeApprox_outerValue_lt
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ δ : ℝ) (F : LongCodeProofFamily (q := q) G)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hraw : MooRawLowDegreeClippedApproxQary q ρ)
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
  exact longCodeVerifierAcceptance_le_of_powerLaw_outerValue_lt
    (q := q) (R := R) (D := D) G ρ δ F hq hρ
    (smoothedInvarianceClipPowerLawQary_of_rawLowDegreeApprox_of_two_le
      (q := q) ρ hq hraw)
    hF hB hδ

end

end
end UniqueGames
