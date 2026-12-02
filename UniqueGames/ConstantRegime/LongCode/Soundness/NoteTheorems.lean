import UniqueGames.LongCodeMOO.Soundness.Consequences
import UniqueGames.ConstantRegime.LongCodeMOO.Soundness.UnconditionalVerifier
import UniqueGames.ConstantRegime.ShortCodeUG.Value

/-!
# UniqueGames.ConstantRegime.LongCode.Soundness.NoteTheorems

Packaged note-level theorem statements for the long-code route.

This file collects local candidate-set bounds, many-good-clouds conclusions, and inner-gadget
soundness under their stated local-soundness hypotheses. It also provides bounded-degree
`C^3` primitive invariance from the real-chain Wolff theorem without an additional analytic
hypothesis.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

noncomputable section

theorem longCodeCloudCandidate_nonempty_and_card_le_of_acceptance_gt
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    (ρ B δ : ℝ) (L : ℕ) (τ : ℝ)
    (hlocal : LongCodeLocalSoundness (q := q) (R := R) ρ B δ L τ)
    (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    {u : G.U}
    (hacc : B + δ < longCodeCloudAcceptance (q := q) G ρ F u)
    (hτ : 0 < τ) :
    (longCodeCandidateSet
      (q := q) (R := R)
      (fun i a =>
        longCodeLowDegreeInfluence (q := q) (R := R) L
          (longCodeCloudFiber (q := q) G F u a) i) τ).Nonempty
      ∧
    (((longCodeCandidateSet
      (q := q) (R := R)
      (fun i a =>
        longCodeLowDegreeInfluence (q := q) (R := R) L
          (longCodeCloudFiber (q := q) G F u a) i) τ).card : ℝ)
      ≤ ((L : ℝ) * (1 - 1 / q)) / τ) := by
  constructor
  · exact longCodeCloudCandidate_nonempty_of_acceptance_gt
      (q := q) (R := R) (D := D) (G := G)
      (ρ := ρ) (B := B) (δ := δ) (L := L) (τ := τ)
      hlocal F hF hacc
  · exact longCodeCloudCandidate_card_le
      (q := q) (R := R) (D := D) G F hF u L τ hτ

theorem longCodeRightCandidateSet_card_le_explicit
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    (v : G.V) (L : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    ((longCodeRightCandidateSet (q := q) G F v L (τ / 2)).card : ℝ)
      ≤ ((2 : ℝ) * L * (1 - 1 / q)) / τ := by
  exact longCodeRightCandidateSet_card_le
    (q := q) (R := R) (D := D) G F hF v L τ hτ

theorem longCodeCloudCandidate_propagates_to_rightCandidateSet_explicit
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (u : G.U) (L : ℕ) (τ : ℝ)
    {ell : Fin R}
    (hell :
      ell ∈ longCodeCandidateSet
        (q := q) (R := R)
        (fun i a =>
          longCodeLowDegreeInfluence (q := q) (R := R) L
            (longCodeCloudFiber (q := q) G F u a) i) τ) :
    τ / 2 ≤
      Probability.avg (fun k : Fin D =>
        if G.edgePerm u k ell ∈ longCodeRightCandidateSet (q := q) G F (G.edgeVertex u k) L (τ / 2)
        then (1 : ℝ) else 0) := by
  exact longCodeCloudCandidate_propagates_to_rightLists
    (q := q) (R := R) (D := D) G F u L τ ell hell

theorem longCodeManyGoodClouds_of_acceptance_gap
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ B δ : ℝ) (F : LongCodeProofFamily (q := q) G)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (hB : B < 1) (hδ : 0 ≤ δ)
    (hacc : B + 2 * δ < longCodeVerifierAcceptance (q := q) G ρ F) :
    δ / (1 - B)
      ≤
    Probability.avg (fun u : G.U =>
      if B + δ < longCodeCloudAcceptance (q := q) G ρ F u then (1 : ℝ) else 0) := by
  simpa [longCodeGoodCloudSet] using
    longCodeGoodCloudMeasure_ge_of_acceptance_gt
      (q := q) (R := R) (D := D) G ρ B δ F hρ hB hδ hacc

theorem longCodeConditionalSoundness
    {q R D M : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ B δ τ : ℝ) (Ldeg : ℕ) (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    (hlocal : LongCodeLocalSoundness (q := q) (R := R) ρ B δ Ldeg τ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hB : B < 1) (hδ : 0 ≤ δ) (hτ : 0 < τ) (hM : 0 < M)
    (hMbound : ((2 : ℝ) * Ldeg * (1 - 1 / q)) / τ ≤ M)
    (hacc : B + 2 * δ < longCodeVerifierAcceptance (q := q) G ρ F) :
    ∃ lambdaU : G.U → Fin R, ∃ lambdaV : G.V → Fin R,
      (δ / (1 - B)) * (τ / 2) / M ≤ longCodeOuterValue G lambdaU lambdaV := by
  exact exists_longCodeOuterLabeling_of_localSoundness
    (q := q) (R := R) (D := D) (M := M) G ρ B δ τ Ldeg F
    hF hlocal hρ hB hδ hτ hM hMbound hacc

theorem longCodeConditionalSoundness_explicit
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ B δ τ : ℝ) (Ldeg : ℕ) (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    (hlocal : LongCodeLocalSoundness (q := q) (R := R) ρ B δ Ldeg τ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hB : B < 1) (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hacc : B + 2 * δ < longCodeVerifierAcceptance (q := q) G ρ F) :
    ∃ lambdaU : G.U → Fin R, ∃ lambdaV : G.V → Fin R,
      (δ / (1 - B)) * (τ / 2) /
          ((((Nat.ceil (((2 : ℝ) * Ldeg * (1 - 1 / q)) / τ)) + 1 : ℕ) : ℝ))
        ≤ longCodeOuterValue G lambdaU lambdaV := by
  let M0 : ℕ := Nat.ceil (((2 : ℝ) * Ldeg * (1 - 1 / q)) / τ) + 1
  have hM0 : 0 < M0 := by
    dsimp [M0]
    positivity
  have hMbound : ((2 : ℝ) * Ldeg * (1 - 1 / q)) / τ ≤ (M0 : ℝ) := by
    dsimp [M0]
    let x : ℝ := ((2 : ℝ) * Ldeg * (1 - 1 / q)) / τ
    have hceil : x ≤ (Nat.ceil x : ℝ) := by
      exact Nat.le_ceil x
    have hsucc : (Nat.ceil x : ℝ) < (((Nat.ceil x) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (Nat.ceil x)
    nlinarith [hceil, hsucc]
  rcases exists_longCodeOuterLabeling_of_localSoundness
      (q := q) (R := R) (D := D)
      (M := M0)
      (G := G) (ρ := ρ) (B := B) (δ := δ) (τ := τ) (Ldeg := Ldeg) (F := F)
      hF hlocal hρ hB hδ hτ
      hM0
      hMbound
      hacc with ⟨lambdaU, lambdaV, hval⟩
  refine ⟨lambdaU, lambdaV, ?_⟩
  simpa [M0] using hval

theorem longCodeConditionalSoundness_contrapositive
    {q R D M : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ B δ τ : ℝ) (Ldeg : ℕ) (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    (hlocal : LongCodeLocalSoundness (q := q) (R := R) ρ B δ Ldeg τ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hB : B < 1) (hδ : 0 ≤ δ) (hτ : 0 < τ) (hM : 0 < M)
    (hMbound : ((2 : ℝ) * Ldeg * (1 - 1 / q)) / τ ≤ M)
    (hval :
      ∀ lambdaU : G.U → Fin R, ∀ lambdaV : G.V → Fin R,
        longCodeOuterValue G lambdaU lambdaV < (δ / (1 - B)) * (τ / 2) / M) :
    longCodeVerifierAcceptance (q := q) G ρ F ≤ B + 2 * δ := by
  exact longCodeVerifierAcceptance_le_of_localSoundness_outerValue_lt
    (q := q) (R := R) (D := D) (M := M) G ρ B δ τ Ldeg F
    hF hlocal hρ hB hδ hτ hM hMbound hval

theorem longCodeConditionalSoundness_of_powerLaw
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
  exact exists_longCodeOuterLabeling_of_acceptance_gt_of_powerLaw
    (q := q) (R := R) (D := D) G ρ δ F hq hρ hpow hF hB hδ

theorem longCodeConditionalSoundness_contrapositive_of_powerLaw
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
  exact longCodeVerifierAcceptance_le_of_powerLaw_outerValue_lt
    (q := q) (R := R) (D := D) G ρ δ F hq hρ hpow hF hB hδ

theorem longCodeBoundedDegreeC3PrimitiveWolff
    {q : ℕ} [NeZero q] :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  exact
    mooUniformQaryBoundedDegreeC3Primitive_unconditional (q := q)

theorem longCodeVerifierAcceptance_eq_packagedShortCodeUG_val_of_folded
    {q n D : ℕ} [NeZero q] [NeZero (n + 1)] [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U]
    {ρ : ℚ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (q := q) (R := n + 1) (F v)) :
    longCodeVerifierAcceptance (q := q) G (ρ : ℝ) F
      =
    (longCodeShortCodeUG (q := q) (n := n) G ρ).val
      (longCodeShortCodeVertexLabeling (q := q) (n := n) G
        (longCodeQuotientLabelFamilyToShortCodeLabelFamily (q := q) (n := n) G
          (longCodeFoldedProofFamilyToQuotientLabelFamily (q := q) (R := n + 1) G F hF))) := by
  exact longCodeVerifierAcceptance_eq_shortCodeUG_val_of_folded
    (q := q) (n := n) (D := D) G hρ F hF

theorem longCodeConditionalSoundness_explicit_contrapositive
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ B δ τ : ℝ) (Ldeg : ℕ) (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    (hlocal : LongCodeLocalSoundness (q := q) (R := R) ρ B δ Ldeg τ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hB : B < 1) (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hval :
      ∀ lambdaU : G.U → Fin R, ∀ lambdaV : G.V → Fin R,
        longCodeOuterValue G lambdaU lambdaV
          <
        (δ / (1 - B)) * (τ / 2) /
          ((((Nat.ceil (((2 : ℝ) * Ldeg * (1 - 1 / q)) / τ)) + 1 : ℕ) : ℝ))) :
    longCodeVerifierAcceptance (q := q) G ρ F ≤ B + 2 * δ := by
  by_contra hacc
  have hlt : B + 2 * δ < longCodeVerifierAcceptance (q := q) G ρ F := by linarith
  rcases longCodeConditionalSoundness_explicit
      (q := q) (R := R) (D := D) (G := G)
      (ρ := ρ) (B := B) (δ := δ) (τ := τ) (Ldeg := Ldeg) (F := F)
      hF hlocal hρ hB hδ hτ hlt with ⟨lambdaU, lambdaV, hgood⟩
  have hbad := hval lambdaU lambdaV
  linarith

end

end UniqueGames.ConstantRegime
