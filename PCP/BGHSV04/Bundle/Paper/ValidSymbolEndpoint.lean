import PCP.BGHSV04.Common.ValidSymbolEndpoint
import PCP.BGHSV04.Bundle.Paper.ProofCarrier

/-!
# Binary local distance for valid symbols of the bundled verifier

This file applies the generic transport from exact-weighted proof distance to binary local
distance (`exactWeightedBinaryLocalDistToAccept_avg_ge_of_proof_distance`) to the bundled
two-index verifier. It combines three separately proved factors: the field-level proof-distance
bound `commonTwoIndexPaperBundled_validSymbolProofDistance_avg_ge`, the proof share of the
repeated query carrier `commonTwoIndexPaperBundled_weightedProofCarrier_lower`, and the binary
error-correcting-code factor `spielmanRobustFactor answerBits`.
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

/-- Let `z` be a binary word (input bits followed by an encoded proof) whose nearest-codeword
decoding encodes, at every point, the Equation (5) bundle of low-degree polynomials `A`, `P`,
and suppose one of the terminal, zero-propagation or edge alternatives holds with error `ε`.
Then the average binary local distance to acceptance of the exact-weighted binary verifier is at
least `spielmanRobustFactor answerBits * (proofWeight * proofLower)`, where `proofWeight` is the
proof share `proofRepeat / 2 / (inputRepeat + proofRepeat)` and `proofLower` is the bound of
`commonTwoIndexPaperBundled_validSymbolProofDistance_avg_ge`. -/
theorem commonTwoIndexPaperBundled_validSymbolProofDistance_avg_ge_of_binary
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {ε : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hA : 0 < answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hn : 0 < n)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (paperBundledProofLength F 1)) → Fin 2)
    (hdir : ∀ line : canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignment : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (A : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      MvPolynomial (Fin 1) F)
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
        Fin.ofBits (binaryDecodedProofNearest z p.1))
    (hC : ∀ R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot,
      (exactWeightedAcceptingBaseCandidates
        (symbolQueryLift
          (commonTwoIndexPaperBundledQueryVerifier
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
          hbits) X R).Nonempty) :
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hProofLen : 0 < paperBundledProofLength F 1 := by
      rw [paperBundledProofLength_one_eq_card]
      exact Fintype.card_pos
    let proofWeight : ℝ :=
      (proofRepeat : ℝ) / 2 / (inputRepeat + proofRepeat : ℝ)
    let cardPair : ℝ := Fintype.card (Fin (5 * hX) × Fin 2)
    let cardZero : ℝ :=
      Fintype.card (zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)))
    let cardBundle : ℝ :=
      Fintype.card (paperBundledOneDimensionalSlot (F := F))
    let zeroFieldLower : ℝ :=
      (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ) *
        (1 / cardPair) *
        ((Fintype.card (Fin 2 × F) : ℝ) / cardZero) * ((1 - 19 * ε) / 2))
    let proofLower : ℝ :=
      min (1 - 9 * ε)
        (min (cardZero / (3 * cardBundle) * zeroFieldLower)
          ((1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5)))
    let QV := commonTwoIndexPaperBundledQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    let V := symbolQueryLift QV hbits
    spielmanRobustFactor answerBits * (proofWeight * proofLower) ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R) := by
  classical
  let : Nonempty (paperBundledOneDimensionalSlot (F := F)) :=
    ⟨paperBundledOneDimensionalSlotOfParameter (0 : F)⟩
  dsimp
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hProofLen : 0 < paperBundledProofLength F 1 := by
    rw [paperBundledProofLength_one_eq_card]
    exact Fintype.card_pos
  let proofWeight : ℝ :=
    (proofRepeat : ℝ) / 2 / (inputRepeat + proofRepeat : ℝ)
  let cardPair : ℝ := Fintype.card (Fin (5 * hX) × Fin 2)
  let cardZero : ℝ :=
    Fintype.card (zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)))
  let cardBundle : ℝ :=
    Fintype.card (paperBundledOneDimensionalSlot (F := F))
  let zeroFieldLower : ℝ :=
    (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ) *
      (1 / cardPair) *
      ((Fintype.card (Fin 2 × F) : ℝ) / cardZero) * ((1 - 19 * ε) / 2))
  let proofLower : ℝ :=
    min (1 - 9 * ε)
      (min (cardZero / (3 * cardBundle) * zeroFieldLower)
        ((1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5)))
  let QV := commonTwoIndexPaperBundledQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  have hproofAvg : proofLower ≤ Probability.avg (fun R =>
      exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R)) := by
    simpa only [proofLower, cardPair, cardZero, cardBundle, zeroFieldLower, V, QV,
      D, hX, hXle, hXf] using
      (commonTwoIndexPaperBundled_validSymbolProofDistance_avg_ge
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) hProof basis hh4 hBf hB
        hGateCardCommon hbits direction pivot X (binaryExtractInput z)
        (binaryDecodedProofNearest z) hdir assignment constraint A P hdegreeA hdegreeP
        hresDegree₀ hresDegree₁ hrootConstraint hroot hvalid hbundle hencode hC)
  have hQ : 0 < factorialQueryCount (2 * Fintype.card F) := by
    dsimp [factorialQueryCount]
    exact Nat.factorial_pos _
  have hcarrier : ∀ R,
      proofWeight ≤
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) /
          (weightedQueryCount (factorialQueryCount (2 * Fintype.card F))
            inputRepeat proofRepeat : ℝ) := by
    intro R
    have h := commonTwoIndexPaperBundled_weightedProofCarrier_lower
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hBf hB hGateCardCommon hbits direction pivot hInput hProof X R
    change (proofRepeat : ℝ) / 2 / (inputRepeat + proofRepeat : ℝ) ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) /
        (weightedQueryCount (factorialQueryCount (2 * Fintype.card F))
          inputRepeat proofRepeat : ℝ) at h
    exact h
  have hC' : ∀ R, Set.Nonempty {c | V.acceptLocal X R c ∧ V.queryCompatible X R c} := by
    intro R
    rcases hC R with ⟨c, hc⟩
    exact ⟨c, by simpa [exactWeightedAcceptingBaseCandidates] using hc⟩
  have hweight : 0 < proofWeight := by
    dsimp [proofWeight]
    positivity
  have hbin := exactWeightedBinaryLocalDistToAccept_avg_ge_of_proof_distance
    V hQ hn hProofLen hInput hProof hA X (fun _ => z) proofWeight proofLower
    hweight hcarrier hC' hproofAvg
  simpa [proofWeight, V, QV, D, hX, hXle, hXf, hProofLen, proofLower,
    cardPair, cardZero, cardBundle, zeroFieldLower, mul_assoc] using hbin

end

end
end PCP.BGHSV04
