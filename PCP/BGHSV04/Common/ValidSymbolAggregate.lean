import PCP.BGHSV04.Common.WeightedBinaryDistance
import PCP.BGHSV04.Common.Zero.Average
import PCP.BGHSV04.Common.Edge.FieldAverage

/-!
# Proof-distance bound in the valid-symbol case of Lemma 8.8

This file treats the case of the proof of Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan
(*Robust PCPs of Proximity*) in which the proof decodes to field tables that are close to
polynomials and one of the identity, zero-propagation or edge alternatives holds
(`commonTwoIndex_validSymbolProofDistance_avg_ge`). Each alternative bounds the distance on its own
family of field queries; these are first rescaled to the proof queries of the repeat-weighted
verifier, and then the minimum of the three bounds is taken. The bound is on the expected distance
restricted to proof queries, not on the distance of the full query word.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-- In the valid-symbol case, if the tables encoded in the binary proof `z` satisfy the terminal,
zero-propagation or edge alternative (with the degree hypotheses and `degreeBound / |F| ≤ ε`,
`constraintDegree / |F| ≤ ε`), the expected proof-query distance of the repeat-weighted lifted
verifier from acceptance is at least `proofLower`, the minimum of the three rescaled bounds
`|F| / |P| · (1 - 9ε)`, the zero-propagation bound with factor `(1 - 19ε)/2`, and the edge bound
`|edge slot| / |P| · (1/(5h)) · (1 - 41ε)/5`, where `|P| = |A| + |F|`. -/
theorem commonTwoIndex_validSymbolProofDistance_avg_ge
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
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (assignment : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (A : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      MvPolynomial (Fin 1) F)
    (P : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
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
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s)))) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let Aalg := algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))
    let QV := commonTwoIndexQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    let V := symbolQueryLift QV hbits
    let u := fun R =>
      V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R
    let cardProof : ℝ :=
      ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ)
    let proofLower : ℝ :=
      min ((Fintype.card F : ℝ) / cardProof * (1 - 9 * ε))
        (min
          ((Fintype.card (zeroPropagationQueryIndex F
              (Fintype.card (Fin hX → ZMod 2))) : ℝ) / cardProof *
            (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ) *
              (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
              ((Fintype.card (Fin 2 × F) : ℝ) /
                (Fintype.card (zeroPropagationQueryIndex F
                  (Fintype.card (Fin hX → ZMod 2))) : ℝ)) *
              ((1 - 19 * ε) / 2)))
          ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) / cardProof *
            ((1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5))))
    proofLower ≤
      Probability.avg (fun R => exactWeightedProofDistanceToAccept
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R (u R)) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
  let gamma₀ : (Fin (5 * hX)) → (Fin 1 → F) → (Fin 1 → F) := fun _ x => x
  let gamma₁ : (Fin (5 * hX)) → (Fin 1 → F) → (Fin 1 → F) :=
    fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
  let Aalg := algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2))
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  let u := fun R =>
    V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R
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
  let edgeRule₀ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let edgeDistance :
      AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : edgeQuerySlot F (5 * hX) → F |
        algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ (rX R) view}
      (fun q : edgeQuerySlot F (5 * hX) =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inl q)))
  let cardProof : ℝ := ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ)
  let zeroFieldLower : ℝ :=
    (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ) *
      (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
      ((Fintype.card (Fin 2 × F) : ℝ) /
        (Fintype.card (zeroPropagationQueryIndex F
          (Fintype.card (Fin hX → ZMod 2))) : ℝ)) * ((1 - 19 * ε) / 2))
  let edgeFieldLower : ℝ :=
    (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5)
  have hcardProofNonneg : 0 ≤ cardProof := by
    dsimp [cardProof]
    positivity
  let proofLower : ℝ :=
    min ((Fintype.card F : ℝ) / cardProof * (1 - 9 * ε))
      (min
        ((Fintype.card (zeroPropagationQueryIndex F
            (Fintype.card (Fin hX → ZMod 2))) : ℝ) / cardProof * zeroFieldLower)
        ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) / cardProof * edgeFieldLower))
  have hproofLower : proofLower ≤
      Probability.avg (fun R => exactWeightedProofDistanceToAccept
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R (u R)) := by
    rcases hvalid with hterminal' | hzero' | hedge'
    · have hterminalLower :
          (Fintype.card F : ℝ) / cardProof * (1 - 9 * ε) ≤
            Probability.avg (fun R => exactWeightedProofDistanceToAccept
              (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R (u R)) := by
        simpa only [cardProof, identityDistance, u, V, QV, rX, nodes, nextLayer,
          gamma₀, gamma₁, D, hX, hXle, hXf, hlX, Aalg] using
          (commonTwoIndex_terminal_identityField_to_exactWeightedProofDistanceToAccept_avg_lower
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) hProof basis hh4 hBf hB hGateCardCommon hbits hcard
            direction pivot X z assignment constraint P hdegreeP hterminal'
            hrootConstraint hencode)
      exact (min_le_left _ _).trans hterminalLower
    · have hzeroField : zeroFieldLower ≤ Probability.avg zeroDistance := by
        simpa [zeroFieldLower, zeroDistance, rX, nodes, nextLayer, gamma₀, gamma₁,
          D, hX, hXle, hXf, hlX] using
          (commonTwoIndex_zeroAlternative_zeroDistance_avg_lower
            (constraintDegree := constraintDegree) basis hBf hB direction pivot X assignment
            constraint P hdegreeP hzero' hrootConstraint)
      have hzeroProof :
          (Fintype.card (zeroPropagationQueryIndex F
              (Fintype.card (Fin hX → ZMod 2))) : ℝ) / cardProof * Probability.avg zeroDistance ≤
            Probability.avg (fun R => exactWeightedProofDistanceToAccept
              (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R (u R)) := by
        simpa only [cardProof, zeroDistance, u, V, QV, rX, nodes, nextLayer,
          gamma₀, gamma₁, D, hX, hXle, hXf, hlX, Aalg] using
          (commonTwoIndex_zeroPropagation_to_exactWeightedProofDistanceToAccept_avg_ge
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) hProof basis hh4 hBf hB hGateCardCommon hbits hcard
            direction pivot X z assignment constraint hencode)
      have hzeroLower :
          (Fintype.card (zeroPropagationQueryIndex F
              (Fintype.card (Fin hX → ZMod 2))) : ℝ) / cardProof * zeroFieldLower ≤
            Probability.avg (fun R => exactWeightedProofDistanceToAccept
              (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R (u R)) := by
        calc
          _ ≤ (Fintype.card (zeroPropagationQueryIndex F
              (Fintype.card (Fin hX → ZMod 2))) : ℝ) / cardProof * Probability.avg zeroDistance :=
            mul_le_mul_of_nonneg_left hzeroField
              (div_nonneg (Nat.cast_nonneg _) hcardProofNonneg)
          _ ≤ _ := hzeroProof
      exact (min_le_right _ _).trans ((min_le_left _ _).trans hzeroLower)
    · have hedgeField : edgeFieldLower ≤ Probability.avg edgeDistance := by
        have hfield := commonTwoIndex_edgeAlternative_edgeDistance_avg_lower
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon direction pivot X
          assignment constraint A P hdegreeA hdegreeP hedge' hresDegree₀ hresDegree₁ hroot
        simpa only [edgeFieldLower, edgeDistance, rX, edgeRule₀, edgeRule₁, nodes, nextLayer,
          gamma₀, gamma₁, D, hX, hXle, hXf] using hfield
      have hedgeProof :
          (Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) / cardProof * Probability.avg edgeDistance ≤
            Probability.avg (fun R => exactWeightedProofDistanceToAccept
              (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R (u R)) := by
        simpa only [cardProof, edgeDistance, u, V, QV, rX, edgeRule₀, edgeRule₁, nodes,
          nextLayer, gamma₀, gamma₁, D, hX, hXle, hXf, hlX, Aalg] using
          (commonTwoIndex_edge_to_exactWeightedProofDistanceToAccept_avg_ge
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) hProof basis hh4 hBf hB hGateCardCommon hbits hcard
            direction pivot X z assignment constraint hencode)
      have hedgeLower :
          (Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) / cardProof * edgeFieldLower ≤
            Probability.avg (fun R => exactWeightedProofDistanceToAccept
              (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R (u R)) := by
        calc
          _ ≤ (Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) / cardProof * Probability.avg edgeDistance :=
            mul_le_mul_of_nonneg_left hedgeField
              (div_nonneg (Nat.cast_nonneg _) hcardProofNonneg)
          _ ≤ _ := hedgeProof
      exact (min_le_right _ _).trans ((min_le_right _ _).trans hedgeLower)
  simpa only [proofLower, zeroFieldLower, edgeFieldLower] using hproofLower

end

end
end PCP.BGHSV04
