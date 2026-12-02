import PCP.BGHSV04.Bundle.Paper.IdentityAverage
import PCP.BGHSV04.Bundle.Paper.EdgeAverage
import PCP.BGHSV04.Bundle.Paper.ZeroAverage
import PCP.BGHSV04.Common.Identity.Average
import PCP.BGHSV04.Common.Zero.Average
import PCP.BGHSV04.Common.Edge.FieldAverage

/-!
# Proof distance for valid symbols of the Equation (5) bundled verifier

This file combines the three field-query families of the bundled two-index verifier (identity
or terminal tests, zero-propagation tests, and edge tests) into one lower bound on the average
exact-weighted proof distance to acceptance, for a proof whose symbols encode the Equation (5)
bundles of low-degree polynomials. Each family's bound is first transported to the complete
bundled proof symbol; the zero-propagation bound keeps its normalization over the three kinds of
query (the two side queries and the interpolation nodes).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- Suppose the proof `π` of the binary lift of the bundled two-index verifier encodes, at every
point, the Equation (5) bundle of polynomials `A`, `P` of the given degrees, and that one of the
terminal, zero-propagation or edge alternatives holds with error `ε`. Then the average over the
randomness of the exact-weighted proof distance to acceptance is at least `proofLower`, the
minimum of `1 - 9ε`, the zero-propagation bound and `(1 / (5 * hX)) * ((1 - 41ε) / 5)`, with
`hX` the dimension parameter of the padded circuit. -/
theorem commonTwoIndexPaperBundled_validSymbolProofDistance_avg_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {ε : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (hProof : 0 < proofRepeat)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (y : Fin n → Bool)
    (π : Fin (paperBundledProofLength F 1) → Fin answerBits → Bool)
    (hdir : ∀ line : canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignment : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (A : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → MvPolynomial (Fin 1) F)
    (P : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hdegreeA : ∀ i, (A i).totalDegree ≤ assignmentDegree)
    (hdegreeP : ∀ i j b, (P i j b).totalDegree ≤ constraintDegree)
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤ degreeBound)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max
                (Fintype.card (Fin (RouteDimension
                    (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤ degreeBound)
    (hrootConstraint : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hroot : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hvalid : commonTwoIndexTerminalAlternative ε constraint P ∨
      commonTwoIndexZeroAlternative basis
          ((commonTwoIndexRouteDimension_le X hB).trans hBf) ε constraint P ∨
      commonTwoIndexEdgeAlternative ε (commonTwoIndexLayerPos X) assignment constraint A P
        (commonTwoIndexEdgeTarget basis hh4 X
          ((commonTwoIndexRouteDimension_le X hB).trans hBf)
          hGateCardCommon (commonTwoIndexLayerPos X) A))
    (hbundle : Fintype.card (paperBundleAlphabet F
        (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) ≤
      2 ^ answerBits)
    (hencode : ∀ p : paperBundledOneDimensionalSlot (F := F),
      paperBundleEncode hbundle
          (paperBundledFieldOracle assignment constraint
            (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2))
            (commonTwoIndexLayerPos X)
            ((Fintype.equivFin (Fin 1 → F)).symm p.1)) =
        Fin.ofBits (π p.1))
    (hC : ∀ R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot,
      (exactWeightedAcceptingBaseCandidates
        (symbolQueryLift
          (commonTwoIndexPaperBundledQueryVerifier
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
          hbits) X R).Nonempty) :
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let QV := commonTwoIndexPaperBundledQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    let MV := symbolQueryLift QV hbits
    let cardPair : ℝ := Fintype.card (Fin (5 * hX) × Fin 2)
    let cardZero : ℝ :=
      Fintype.card (zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)))
    let cardBundle : ℝ := Fintype.card (paperBundledOneDimensionalSlot (F := F))
    let zeroFieldLower : ℝ :=
      (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ) *
        (1 / cardPair) *
        ((Fintype.card (Fin 2 × F) : ℝ) / cardZero) * ((1 - 19 * ε) / 2))
    let proofLower : ℝ :=
      min (1 - 9 * ε)
        (min (cardZero / (3 * cardBundle) * zeroFieldLower)
          ((1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5)))
    proofLower ≤
      Probability.avg (fun R =>
        exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) MV X R (MV.localView X y π R)) := by
  classical
  let : Nonempty (paperBundledOneDimensionalSlot (F := F)) :=
    ⟨paperBundledOneDimensionalSlotOfParameter (0 : F)⟩
  dsimp
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot →
      AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot := fun R =>
    projectAlgebraicTestRandom pivot hlX R
  let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F :=
    structuredHNodes basis hXf
  let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
    fun j => wrappedDeBruijnLayerSuccessor hlX j
  let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun _ x => x
  let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
  let QV := commonTwoIndexPaperBundledQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let MV := symbolQueryLift QV hbits
  let identityDistance :
      AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : identityQuerySlot F (5 * hX) → F | algebraicIdentityAccepts view}
      (fun q : identityQuerySlot F (5 * hX) =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inr (Sum.inr q))))
  let zeroDistance :
      AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
        algebraicZeroPropagationAccepts constraintDegree nodes view}
      (fun q : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inr (Sum.inl q))))
  let edgeDistance :
      AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : edgeQuerySlot F (5 * hX) → F |
        algebraicEdgeAccepts pivot (structuredEdgeRule₀ basis hh4)
          (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon)
          (rX R) view}
      (fun q : edgeQuerySlot F (5 * hX) =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inl q)))
  let cardPair : ℝ := Fintype.card (Fin (5 * hX) × Fin 2)
  let cardZero : ℝ :=
    Fintype.card (zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)))
  let cardBundle : ℝ := Fintype.card (paperBundledOneDimensionalSlot (F := F))
  let zeroFieldLower : ℝ :=
    (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ) *
      (1 / cardPair) *
      ((Fintype.card (Fin 2 × F) : ℝ) / cardZero) * ((1 - 19 * ε) / 2))
  let identityLower : ℝ := 1 - 9 * ε
  let edgeLower : ℝ :=
    (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5)
  let proofLower : ℝ :=
    min identityLower (min (cardZero / (3 * cardBundle) * zeroFieldLower) edgeLower)
  have hproofLower : proofLower ≤
      Probability.avg (fun R => exactWeightedProofDistanceToAccept
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) MV X R
          (MV.localView X y π R)) := by
    rcases hvalid with hterminal | hzero | hedge
    · have hidentityProof : identityLower ≤
          Probability.avg (fun R => exactWeightedProofDistanceToAccept
            (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) MV X R
              (MV.localView X y π R)) := by
        rcases hterminal with ⟨i, b, hclose, hnonzero⟩
        obtain ⟨x₀, hnonzero'⟩ := hnonzero
        simpa only [identityLower, cardPair, identityDistance, MV, QV, rX, nodes, nextLayer,
          gamma₀, gamma₁, D, hX, hXle, hXf, hlX] using
          (commonTwoIndexPaperBundled_terminal_identityField_to_exactWeightedProofDistanceToAccept_avg_ge
            (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) hProof basis hh4 hBf hB
            hGateCardCommon hbits direction pivot X y π hdir assignment constraint P hdegreeP
            i b hclose x₀ hnonzero' hrootConstraint hbundle hencode hC)
      exact (min_le_left _ _).trans hidentityProof
    · have hzeroField : zeroFieldLower ≤ Probability.avg zeroDistance := by
        simpa only [zeroFieldLower, cardPair, cardZero, zeroDistance, rX, nodes, nextLayer,
          gamma₀, gamma₁, D, hX, hXle, hXf, hlX] using
          (commonTwoIndex_zeroAlternative_zeroDistance_avg_lower
            (constraintDegree := constraintDegree) basis hBf hB direction pivot X assignment
            constraint P hdegreeP hzero hrootConstraint)
      have hzeroProof : cardZero / (3 * cardBundle) * Probability.avg zeroDistance ≤
          Probability.avg (fun R => exactWeightedProofDistanceToAccept
            (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) MV X R
              (MV.localView X y π R)) := by
        have hraw : cardZero * Probability.avg zeroDistance ≤
            3 * cardBundle * Probability.avg (fun R => exactWeightedProofDistanceToAccept
              (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) MV X R
                (MV.localView X y π R)) := by
          simpa only [cardZero, cardBundle, zeroDistance, MV, QV, rX, nodes, nextLayer,
            gamma₀, gamma₁, D, hX, hXle, hXf, hlX] using
            (commonTwoIndexPaperBundled_valid_zero_to_exactWeightedProofDistanceToAccept_avg_ge
              (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) hProof basis hh4 hBf hB
              hGateCardCommon hbits direction pivot X y π assignment constraint hbundle
              hencode hC)
        have hden : 0 < 3 * cardBundle := by
          dsimp [cardBundle]
          exact_mod_cast Nat.mul_pos (by omega) (Fintype.card_pos :
            0 < Fintype.card (paperBundledOneDimensionalSlot (F := F)))
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ hden).2
        calc
          cardZero * Probability.avg zeroDistance ≤
              3 * cardBundle * Probability.avg (fun R => exactWeightedProofDistanceToAccept
                (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) MV X R
                  (MV.localView X y π R)) := hraw
          _ = Probability.avg (fun R => exactWeightedProofDistanceToAccept
              (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) MV X R
                (MV.localView X y π R)) * (3 * cardBundle) := by ring
      have hzeroLower : cardZero / (3 * cardBundle) * zeroFieldLower ≤
          Probability.avg (fun R => exactWeightedProofDistanceToAccept
            (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) MV X R
              (MV.localView X y π R)) := by
        have hscale : 0 ≤ cardZero / (3 * cardBundle) := by
          positivity
        calc
          cardZero / (3 * cardBundle) * zeroFieldLower ≤
              cardZero / (3 * cardBundle) * Probability.avg zeroDistance :=
            mul_le_mul_of_nonneg_left hzeroField hscale
          _ ≤ _ := hzeroProof
      exact (min_le_right _ _).trans ((min_le_left _ _).trans hzeroLower)
    · have hedgeField : edgeLower ≤ Probability.avg edgeDistance := by
        simpa only [edgeLower, edgeDistance, rX, nodes, nextLayer, gamma₀, gamma₁,
          D, hX, hXle, hXf, hlX] using
          (commonTwoIndex_edgeAlternative_edgeDistance_avg_lower
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon direction pivot X
            assignment constraint A P hdegreeA hdegreeP hedge hresDegree₀ hresDegree₁ hroot)
      have hedgeProof : Probability.avg edgeDistance ≤
          Probability.avg (fun R => exactWeightedProofDistanceToAccept
            (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) MV X R
              (MV.localView X y π R)) := by
        simpa only [edgeDistance, MV, QV, rX, nodes, nextLayer, gamma₀, gamma₁,
          D, hX, hXle, hXf, hlX] using
          (commonTwoIndexPaperBundled_valid_edge_to_exactWeightedProofDistanceToAccept_avg_ge
            (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) hProof basis hh4 hBf hB
            hGateCardCommon hbits direction pivot X y π hdir assignment constraint hbundle
            hencode hC)
      have hedgeLower : edgeLower ≤
          Probability.avg (fun R => exactWeightedProofDistanceToAccept
            (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) MV X R
              (MV.localView X y π R)) := hedgeField.trans hedgeProof
      exact (min_le_right _ _).trans ((min_le_right _ _).trans hedgeLower)
  simpa only [proofLower, identityLower, cardZero, cardBundle, zeroFieldLower, cardPair,
    edgeLower, identityDistance, zeroDistance, edgeDistance, MV, QV, rX, nodes, nextLayer,
    gamma₀, gamma₁, D, hX, hXle, hXf, hlX] using hproofLower

end

end
end PCP.BGHSV04
