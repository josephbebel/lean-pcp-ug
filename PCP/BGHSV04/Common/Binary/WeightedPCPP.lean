import PCP.BGHSV04.Common.WeightedBinaryDistance
import PCP.BGHSV04.Common.Binary.Verifier
import PCP.BGHSV04.Common.MixedCompleteness

/-!
# The weighted binary PCPP verifier for Circuit Value

This file builds the weighted binary PCPP verifier of §8.3 of
Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*, from the common two-index
verifier: input queries and proof queries are repeated `inputRepeat` and `proofRepeat` times
(`exactWeightedMixedQueryVerifier`) before the binary encoding. The parameter conditions of the
soundness analysis are hypotheses of `commonTwoIndex_weightedBinaryPCPPVerifier_of_threshold`.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

set_option maxHeartbeats 60000000 in
/-- Under the field-size, degree, small-bias and sampling hypotheses, and if `ρ` is at most the
weighted robust threshold `commonTwoIndexWeightedBinaryRobustThresholdValid` of every input,
the weighted binary query verifier of the common two-index construction is a PCPP verifier for
the circuit-value language with proximity parameter `inputFarDelta` and soundness error `1 - ρ`,
and it has robust soundness `ρ`. -/
theorem commonTwoIndex_weightedBinaryPCPPVerifier_of_threshold
    {n B f answerBits assignmentDegree constraintDegree degreeBound repairDegree
      inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta lambda rho : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hn : 0 < n)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hA : 0 < answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hcardEq : Fintype.card F = 2 ^ answerBits)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
    (hassignment : ∀ X : CircuitValueInput n,
      1 * Fintype.card (Fin (RouteDimension
        (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        assignmentDegree)
    (hdegree : ∀ X : CircuitValueInput n,
      1 * Fintype.card (Fin (RouteDimension
        (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        degreeBound)
    (hconstraint : ∀ X : CircuitValueInput n,
      commonTwoIndexConstraintBound (constraintDegree := constraintDegree) X)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤ degreeBound)
    (hresDegree₁ : ∀ X : CircuitValueInput n,
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max (Fintype.card
                  (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤ degreeBound)
    (hrootConstraint : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hrootDegreeBound : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hdegreeRepair : degreeBound ≤ repairDegree)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hε : 8 * ε ≤ (1 / 4 : ℝ))
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hdegree_param : ((repairDegree + 1 : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ≤ 1 / 6)
    (hparam : ∀ X : CircuitValueInput n,
      419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 *
          Probability.eventProb (inputLocationEvent
            (commonTwoIndexInputPoint basis hBf hB X))) ≤ samplingDelta / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
    (hthreshold : ∀ X : CircuitValueInput n,
      rho ≤ commonTwoIndexWeightedBinaryRobustThresholdValid
        (answerBits := answerBits) (ε := ε) (samplingDelta := samplingDelta)
        (inputFarDelta := inputFarDelta) (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) basis hBf hB X) :
    ∃ V : PCPPVerifier (CircuitValueInput n) n
        (binaryProofLength answerBits (proofOracleLength F (5 * B) 1)) 1
        (binaryQueryCount answerBits
          (weightedQueryCount
            (factorialQueryCount
              (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
                2 * Fintype.card F)) inputRepeat proofRepeat))
        (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
        (circuitValueLanguage n) inputFarDelta (1 - rho),
      V.toQueryVerifier =
          binaryProofQueryVerifier
            (commonTwoIndexWeightedBinaryQueryVerifier
              (assignmentDegree := assignmentDegree)
              (constraintDegree := constraintDegree) (degreeBound := degreeBound)
              basis hh4 hBf hB hGateCardCommon hbits direction pivot
              hn hInput hProof) hA ∧
        V.RobustSoundness rho := by
  classical
  let MV := commonTwoIndexSymbolQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  have hBpos : 0 < B := by
    exact (Nat.clog_pos (by omega) (by omega)).trans_le hB
  have h5B : 0 < 5 * B := by omega
  let R₀ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot :=
    Classical.choice (algebraicTestRandom_zero_nonempty pivot h5B)
  let : Nonempty (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) := ⟨R₀⟩
  let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
    rw [proofOracleLength_eq]
    have hF : 0 < Fintype.card F := Fintype.card_pos
    positivity
  let WV := exactWeightedMixedQueryVerifier MV hn hProofLen hInput hProof
  let Q := binaryProofQueryVerifier WV hA
  let V : PCPPVerifier (CircuitValueInput n) n
      (binaryProofLength answerBits (proofOracleLength F (5 * B) 1)) 1
      (binaryQueryCount answerBits
        (weightedQueryCount
          (factorialQueryCount
            (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
              2 * Fintype.card F)) inputRepeat proofRepeat))
      (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
      (circuitValueLanguage n) inputFarDelta (1 - rho) := {
    toQueryVerifier := Q
    completeness := by
      intro X y hy
      let yBool : Fin n → Bool := fun i => eccFinTwoToBool (y i)
      have hyBool : circuitValueLanguage n X
          (fun i => eccBoolToFinTwo (yBool i)) := by
        simpa [yBool] using hy
      obtain ⟨π, hπ⟩ := commonTwoIndex_mixed_completeness
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        hcard hassignment hdegree hconstraint X yBool hyBool
      refine ⟨augmentedBinaryProof answerBits
        (proofOracleLength F (5 * B) 1) π, ?_⟩
      intro R
      have hacc : (binaryProofQueryVerifier WV hA).accepts X
          (binaryAugmentedOracle yBool π) R :=
        (binaryProofQueryVerifier_accepts_augmented_iff WV hA X yBool π R).2
          ((exactWeightedMixedQueryVerifier_accepts_iff
            MV hn hProofLen hInput hProof X yBool π R).2 (hπ R))
      simpa [Q, combineProof, binaryAugmentedOracle, yBool] using hacc
    soundness := by
      intro X y hfar π
      have hinputZ : ∀ i : Fin n,
          eccBoolToFinTwo (binaryExtractInput (combineProof y π) i) = y i := by
        intro i
        unfold binaryExtractInput combineProof
        rw [Fin.append_left]
        simp
      have hbound := commonTwoIndex_weightedBinaryDistance_avg_ge_of_sixWay
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (repairDegree := repairDegree)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (lambda := lambda) (basis := basis) (hh4 := hh4) (hBf := hBf) (hB := hB)
        (hGateCardCommon := hGateCardCommon) (hbits := hbits) (hA := hA)
        (hcard := hcard) (hcardEq := hcardEq) (direction := direction) (pivot := pivot)
        (hcardRepair := hcardRepair) (hn := hn) (hInput := hInput) (hProof := hProof)
        (X := X) (W := y) (hfar := hfar) (z := combineProof y π)
        (hinputZ := hinputZ) (hdegree := hdegreeRepair) (hdir := hdir)
        (hsmall := hsmall) (hlambda := hlambda) (hsamplingDelta := hsamplingDelta)
        (hε := hε) (hinput_lt := hinput_lt) (hinput_le_one := hinput_le_one)
        (hdegree_param := hdegree_param) (hparam := hparam X)
        (hproof_param := hproof_param) (hresDegree₀ := hresDegree₀)
        (hresDegree₁ := hresDegree₁ X) (hrootConstraint := hrootConstraint)
        (hrootDegreeBound := hrootDegreeBound)
      have hdist : rho ≤ Probability.avg (fun R => binaryLocalDistToAccept WV hA X
          (combineProof y π) R) := by
        simpa [commonTwoIndexWeightedBinaryDistance,
          commonTwoIndexWeightedBinaryQueryVerifier, MV, WV] using
          (show rho ≤ commonTwoIndexWeightedBinaryDistance
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) (inputRepeat := inputRepeat)
              (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hA
              direction pivot hn hInput hProof X (combineProof y π) from
            (calc
              rho ≤ commonTwoIndexWeightedBinaryRobustThresholdValid
                  (answerBits := answerBits) (ε := ε) (samplingDelta := samplingDelta)
                  (inputFarDelta := inputFarDelta) (inputRepeat := inputRepeat)
                  (proofRepeat := proofRepeat) basis hBf hB X := hthreshold X
              _ ≤ commonTwoIndexWeightedBinaryDistance
                  (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
                  (degreeBound := degreeBound) (inputRepeat := inputRepeat)
                  (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hA
                  direction pivot hn hInput hProof X (combineProof y π) := hbound))
      have hacc := binaryProofQueryVerifier_acceptanceProb_le_one_sub_of_avg_localDist
        (V := WV) hA X (combineProof y π) hdist
      simpa [Q, binaryProofQueryVerifier] using hacc
  }
  refine ⟨V, ?_, ?_⟩
  · simp [V, Q, WV, commonTwoIndexWeightedBinaryQueryVerifier, MV,
      commonTwoIndexSymbolQueryVerifier]
  · intro X y hfar π
    have hinputZ : ∀ i : Fin n,
        eccBoolToFinTwo (binaryExtractInput (combineProof y π) i) = y i := by
      intro i
      unfold binaryExtractInput combineProof
      rw [Fin.append_left]
      simp
    have hbound := commonTwoIndex_weightedBinaryDistance_avg_ge_of_sixWay
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (repairDegree := repairDegree)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (lambda := lambda) (basis := basis) (hh4 := hh4) (hBf := hBf) (hB := hB)
      (hGateCardCommon := hGateCardCommon) (hbits := hbits) (hA := hA)
      (hcard := hcard) (hcardEq := hcardEq) (direction := direction) (pivot := pivot)
      (hcardRepair := hcardRepair) (hn := hn) (hInput := hInput) (hProof := hProof)
      (X := X) (W := y) (hfar := hfar) (z := combineProof y π)
      (hinputZ := hinputZ) (hdegree := hdegreeRepair) (hdir := hdir)
      (hsmall := hsmall) (hlambda := hlambda) (hsamplingDelta := hsamplingDelta)
      (hε := hε) (hinput_lt := hinput_lt) (hinput_le_one := hinput_le_one)
      (hdegree_param := hdegree_param) (hparam := hparam X)
      (hproof_param := hproof_param) (hresDegree₀ := hresDegree₀)
      (hresDegree₁ := hresDegree₁ X) (hrootConstraint := hrootConstraint)
      (hrootDegreeBound := hrootDegreeBound)
    have hdist : rho ≤ Probability.avg (fun R => binaryLocalDistToAccept WV hA X
        (combineProof y π) R) := by
      simpa [commonTwoIndexWeightedBinaryDistance,
        commonTwoIndexWeightedBinaryQueryVerifier, MV, WV] using
        (show rho ≤ commonTwoIndexWeightedBinaryDistance
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hA
            direction pivot hn hInput hProof X (combineProof y π) from
          (calc
            rho ≤ commonTwoIndexWeightedBinaryRobustThresholdValid
                (answerBits := answerBits) (ε := ε) (samplingDelta := samplingDelta)
                (inputFarDelta := inputFarDelta) (inputRepeat := inputRepeat)
                (proofRepeat := proofRepeat) basis hBf hB X := hthreshold X
            _ ≤ commonTwoIndexWeightedBinaryDistance
                (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
                (degreeBound := degreeBound) (inputRepeat := inputRepeat)
                (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hA
                direction pivot hn hInput hProof X (combineProof y π) := hbound))
    simpa [V, PCPPVerifier.localDistToAccept, Q, binaryProofQueryVerifier,
      binaryLocalDistToAccept, WV] using hdist

end

end
end PCP.BGHSV04
