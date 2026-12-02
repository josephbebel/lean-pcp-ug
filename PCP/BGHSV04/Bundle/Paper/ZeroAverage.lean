import PCP.BGHSV04.Bundle.Paper.ZeroAggregate
import PCP.BGHSV04.Common.WeightedBinaryDistance

/-!
# Average zero-propagation distance for the Equation (5) bundled verifier

This file passes the fixed-random-string bound
`commonTwoIndexPaperBundled_valid_zero_weightedProofRelativeDistance_ge` through the infimum over
accepting candidates and averages it over the random string of the two-index verifier. The
zero-propagation query count and the factor `3` (two side queries plus the interpolation-node
queries) stay explicit in the statement.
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

/-- If `π` encodes the Equation (5) bundles of `assignment` and `constraint` and every random
string has an accepting candidate, then `|Q|` times the average distance of the
zero-propagation field view from the accepted views is at most `3 * N` times the average
exact-weighted proof distance to acceptance, where `Q` is the zero-propagation query index and
`N` the number of bundled proof positions. -/
theorem commonTwoIndexPaperBundled_valid_zero_to_exactWeightedProofDistanceToAccept_avg_ge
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
    (Fintype.card (zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2))) : ℝ) *
        Probability.avg (fun R =>
          distanceToCode
            {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
              algebraicZeroPropagationAccepts constraintDegree (structuredHNodes basis hXf) view}
            (fun q : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) =>
              algebraicTestFieldView assignment constraint direction pivot
                (structuredHNodes basis hXf) (wrappedDeBruijnLayerSuccessor hlX)
                (fun _ x => x)
                (fun j x => structuredNeighborOneAt basis hXf
                  (Nat.succ_pos 0) (by omega) j.1 x)
                (rX R) (Sum.inr (Sum.inr (Sum.inl q))))) ≤
      3 * (Fintype.card (paperBundledOneDimensionalSlot (F := F)) : ℝ) *
        Probability.avg (fun R =>
          exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat)
            (symbolQueryLift
              (commonTwoIndexPaperBundledQueryVerifier
                (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
                (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
              hbits) X R
            ((symbolQueryLift
              (commonTwoIndexPaperBundledQueryVerifier
                (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
                (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
              hbits).localView X y π R)) := by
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
  let zeroDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
        algebraicZeroPropagationAccepts constraintDegree nodes view}
      (fun q : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inr (Sum.inl q))))
  let cardZero : ℝ :=
    Fintype.card (zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)))
  let cardProof : ℝ :=
    3 * (Fintype.card (paperBundledOneDimensionalSlot (F := F)) : ℝ)
  have hcardProof : 0 < cardProof := by
    dsimp [cardProof]
    positivity
  have hC' : ∀ R, (exactWeightedAcceptingBaseCandidates MV X R).Nonempty := by
    intro R
    simpa [MV, QV] using hC R
  have hbase : ∀ R, ∀ c ∈ exactWeightedAcceptingBaseCandidates MV X R,
      cardZero / cardProof * zeroDistance R ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          MV X R (MV.localView X y π R) c := by
    intro R c hc
    have hfixed := commonTwoIndexPaperBundled_valid_zero_weightedProofRelativeDistance_ge
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      hProof basis hh4 hBf hB hGateCardCommon hbits direction pivot X y π hbundle
      assignment constraint hencode R c hc
    have hfixed' : cardZero * zeroDistance R ≤ cardProof *
        weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          MV X R (MV.localView X y π R) c := by
      simpa only [cardZero, cardProof, zeroDistance, MV, QV, rX, nodes, nextLayer, gamma₀, gamma₁,
        D, hX, hXle, hXf, hlX] using hfixed
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hcardProof).2
    calc
      cardZero * zeroDistance R ≤ cardProof *
          weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            MV X R (MV.localView X y π R) c := hfixed'
      _ = weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          MV X R (MV.localView X y π R) c * cardProof := by ring
  have hfold : ∀ R,
      cardZero / cardProof * zeroDistance R ≤
        exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) MV X R (MV.localView X y π R) := by
    intro R
    exact exactWeightedProofDistanceToAccept_ge_of_candidate_lower_bound
      MV X R (MV.localView X y π R) (hC' R) (hbase R)
  have havg :
      Probability.avg (fun R =>
        cardZero / cardProof * zeroDistance R) ≤
        Probability.avg (fun R =>
          exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) MV X R (MV.localView X y π R)) := by
    apply Probability.avg_le_avg
    intro R
    exact hfold R
  calc
    cardZero * Probability.avg zeroDistance =
        Probability.avg (fun R =>
          cardZero * zeroDistance R) := by
      rw [Probability.avg_mul_left]
    _ = cardProof * Probability.avg (fun R => cardZero / cardProof * zeroDistance R) := by
      rw [← Probability.avg_mul_left]
      apply congrArg Probability.avg
      funext R
      field_simp [ne_of_gt hcardProof]
    _ ≤ cardProof * Probability.avg (fun R =>
        exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) MV X R (MV.localView X y π R)) := by
      exact mul_le_mul_of_nonneg_left havg (le_of_lt hcardProof)
    _ = 3 * (Fintype.card (paperBundledOneDimensionalSlot (F := F)) : ℝ) *
        Probability.avg (fun R =>
          exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) MV X R (MV.localView X y π R)) := by
      rfl

end

end
end PCP.BGHSV04
