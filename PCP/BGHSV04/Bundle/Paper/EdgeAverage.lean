import PCP.BGHSV04.Bundle.Paper.EdgeAggregate
import PCP.BGHSV04.Common.WeightedBinaryDistance

/-!
# Averaged edge-test distance for the Equation-(5) bundled verifier

This file takes the fixed-random-string bound of
`commonTwoIndexPaperBundled_valid_edge_weightedProofRelativeDistance_ge` to the infimum over
accepted candidates (`exactWeightedProofDistanceToAccept`) and averages over the random string.
The edge-test field distance is kept as an explicit expression on the left-hand side.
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

/-- For a proof `π` whose every symbol is the bundled encoding of the field oracle
`(assignment, constraint)`, and assuming every random string has an accepted compatible base
candidate, the average over random strings of the edge-test field distance is at most the average
of `exactWeightedProofDistanceToAccept` of the local view of `π`. -/
theorem commonTwoIndexPaperBundled_valid_edge_to_exactWeightedProofDistanceToAccept_avg_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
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
    Probability.avg edgeDistance ≤
      Probability.avg (fun R =>
        exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) MV X R (MV.localView X y π R)) := by
  classical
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
  have hC' : ∀ R, (exactWeightedAcceptingBaseCandidates MV X R).Nonempty := by
    intro R
    simpa [MV, QV] using hC R
  have hbase : ∀ R, ∀ c ∈ exactWeightedAcceptingBaseCandidates MV X R,
      edgeDistance R ≤ weightedProofRelativeDistance
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) MV X R
          (MV.localView X y π R) c := by
    intro R c hc
    have hfixed := commonTwoIndexPaperBundled_valid_edge_weightedProofRelativeDistance_ge
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      hProof basis hh4 hBf hB hGateCardCommon hbits direction pivot X y π hbundle hdir
      assignment constraint hencode R c hc
    simpa only [edgeDistance, MV, QV, rX, nodes, nextLayer, gamma₀, gamma₁, D, hX, hXle,
      hXf, hlX] using hfixed
  have hfold : ∀ R, edgeDistance R ≤
      exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) MV X R (MV.localView X y π R) := by
    intro R
    exact exactWeightedProofDistanceToAccept_ge_of_candidate_lower_bound
      MV X R (MV.localView X y π R) (hC' R) (hbase R)
  apply Probability.avg_le_avg
  intro R
  exact hfold R

end

end
end PCP.BGHSV04
