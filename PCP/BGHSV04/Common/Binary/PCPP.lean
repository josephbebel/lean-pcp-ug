import PCP.BGHSV04.Common.Binary.Verifier
import PCP.BGHSV04.Common.Binary.ThresholdUniform

/-!
# A robust binary PCPP verifier for Circuit Value from the common two-index verifier

This file packages the binary query verifier obtained from the common two-index verifier of
Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*, as a `PCPPVerifier` for
the circuit-value language with soundness `1 - ρ` and robust soundness `ρ`. The field size,
degree and sampling conditions under which the soundness analysis (Claim 8.5) applies are
hypotheses of the theorems; choosing parameters that satisfy them is not done in this file.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- Under the parameter conditions of the soundness analysis (Claim 8.5), if `ρ` is at most the
robust threshold `commonTwoIndex_binaryRobustThreshold` of every input, then the binary query
verifier of the common two-index construction is a PCPP verifier for the circuit-value language
with proximity parameter `inputFarDelta` and soundness error `1 - ρ`, and it has robust
soundness `ρ`. -/
theorem commonTwoIndex_binaryPCPPVerifier_of_threshold
    {n B f answerBits assignmentDegree constraintDegree degreeBound repairDegree : ℕ}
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
    (R₀ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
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
      rho ≤ commonTwoIndex_binaryRobustThreshold (n := n) (B := B) (F := F)
        (answerBits := answerBits)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        X) :
    ∃ V : PCPPVerifier (CircuitValueInput n) n
        (binaryProofLength answerBits (proofOracleLength F (5 * B) 1)) 1
        (binaryQueryCount answerBits
          (factorialQueryCount
            (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
              2 * Fintype.card F)))
        (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
        (circuitValueLanguage n) inputFarDelta (1 - rho),
      V.toQueryVerifier =
          binaryProofQueryVerifier
            (symbolQueryLift
              (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
                (constraintDegree := constraintDegree) (degreeBound := degreeBound)
                basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) hA ∧
        V.RobustSoundness rho := by
  let Q := binaryProofQueryVerifier
    (symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) hA
  let V : PCPPVerifier (CircuitValueInput n) n
      (binaryProofLength answerBits (proofOracleLength F (5 * B) 1)) 1
      (binaryQueryCount answerBits
        (factorialQueryCount
          (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
            2 * Fintype.card F)))
      (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
      (circuitValueLanguage n) inputFarDelta (1 - rho) := {
    toQueryVerifier := Q
    completeness := by
      intro X y hy
      simpa [Q] using
        (commonTwoIndex_binaryQueryVerifier_completeness_fin
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits hA
          direction pivot hcard hassignment hdegree hconstraint X y hy)
    soundness := by
      intro X y hfar π
      have hinputZ : ∀ i : Fin n,
          eccBoolToFinTwo (binaryExtractInput (combineProof y π) i) = y i := by
        intro i
        unfold binaryExtractInput combineProof
        rw [Fin.append_left]
        simp
      have hbound := commonTwoIndex_binaryQueryVerifier_soundness_of_claim85
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (lambda := lambda) (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        (repairDegree := repairDegree) basis hh4 hBf hB hGateCardCommon hbits hA
        direction pivot hcard hcardRepair X y hn hfar (combineProof y π) hinputZ R₀ hdir
        hresDegree₀ (hresDegree₁ X) hrootConstraint hrootDegreeBound hdegreeRepair hsmall
        hlambda hsamplingDelta hε hinput_lt hinput_le_one hdegree_param (hparam X)
        hproof_param
      change Q.acceptanceProb X (combineProof y π) ≤ 1 - rho
      calc
        Q.acceptanceProb X (combineProof y π) ≤
            1 - commonTwoIndex_binaryRobustThreshold (n := n) (B := B) (F := F)
              (answerBits := answerBits) (ε := ε) (samplingDelta := samplingDelta)
              (inputFarDelta := inputFarDelta) X := by
                linarith [hbound]
        _ ≤ 1 - rho := by linarith [hthreshold X]
  }
  refine ⟨V, ?_, ?_⟩
  · rfl
  ·
    intro X y hfar π
    have hinputZ : ∀ i : Fin n,
        eccBoolToFinTwo (binaryExtractInput (combineProof y π) i) = y i := by
      intro i
      unfold binaryExtractInput combineProof
      rw [Fin.append_left]
      simp
    have hbound := commonTwoIndex_binaryQueryVerifier_robustness_of_claim85
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (lambda := lambda) (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      (repairDegree := repairDegree) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot
      hcard hcardRepair X y hn hfar (combineProof y π) hinputZ R₀ hdir hresDegree₀
      (hresDegree₁ X) hrootConstraint hrootDegreeBound hdegreeRepair hsmall hlambda
      hsamplingDelta hε hinput_lt hinput_le_one hdegree_param (hparam X) hproof_param
    change rho ≤ Probability.avg (fun R =>
      RobustLTC.distanceToCode {w | Q.acceptLocal X R w} (Q.localView X (combineProof y π) R))
    calc
      rho ≤ commonTwoIndex_binaryRobustThreshold (n := n) (B := B) (F := F)
          (answerBits := answerBits)
          (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
          X := hthreshold X
      _ ≤ Probability.avg (fun R =>
          RobustLTC.distanceToCode {w | Q.acceptLocal X R w}
            (Q.localView X (combineProof y π) R)) := by
        simpa [Q, binaryLocalDistToAccept] using hbound

/-- The same verifier as in `commonTwoIndex_binaryPCPPVerifier_of_threshold`, with the per-input
threshold condition replaced by `ρ ≤ commonTwoIndex_binaryRobustThresholdUniform` together with
`0 ≤ ε` and `41ε ≤ 1`: the binary query verifier is a PCPP verifier for the circuit-value language
with soundness error `1 - ρ` and robust soundness `ρ`. -/
theorem commonTwoIndex_binaryPCPPVerifier_of_uniform_threshold
    {n B f answerBits assignmentDegree constraintDegree degreeBound repairDegree : ℕ}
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
    (R₀ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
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
    (hε_nonneg : 0 ≤ ε)
    (hε41 : 41 * ε ≤ 1)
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
    (hrhoUniform :
      rho ≤ commonTwoIndex_binaryRobustThresholdUniform
        (n := n) (B := B) (F := F) (answerBits := answerBits) (ε := ε)
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)) :
    ∃ V : PCPPVerifier (CircuitValueInput n) n
        (binaryProofLength answerBits (proofOracleLength F (5 * B) 1)) 1
        (binaryQueryCount answerBits
          (factorialQueryCount
            (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
              2 * Fintype.card F)))
        (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
        (circuitValueLanguage n) inputFarDelta (1 - rho),
      V.toQueryVerifier =
          binaryProofQueryVerifier
            (symbolQueryLift
              (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
                (constraintDegree := constraintDegree) (degreeBound := degreeBound)
                basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) hA ∧
        V.RobustSoundness rho := by
  have hε : 8 * ε ≤ (1 / 4 : ℝ) := by
    nlinarith
  have hthreshold : ∀ X : CircuitValueInput n,
      rho ≤ commonTwoIndex_binaryRobustThreshold (n := n) (B := B) (F := F)
        (answerBits := answerBits) (ε := ε) (samplingDelta := samplingDelta)
        (inputFarDelta := inputFarDelta) X := by
    intro X
    exact hrhoUniform.trans
      (commonTwoIndex_binaryRobustThresholdUniform_le hB X hε_nonneg hε41
        hsamplingDelta hinput_lt hinput_le_one hn)
  exact commonTwoIndex_binaryPCPPVerifier_of_threshold
    (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
    (rho := rho) (assignmentDegree := assignmentDegree)
    (constraintDegree := constraintDegree) (degreeBound := degreeBound)
    (repairDegree := repairDegree) basis hn hh4 hBf hB hGateCardCommon hbits hA direction pivot
    hcard hcardRepair hassignment hdegree hconstraint R₀ hdir hresDegree₀ hresDegree₁
    hrootConstraint hrootDegreeBound hdegreeRepair hsmall hlambda hsamplingDelta hε
    hinput_lt hinput_le_one hdegree_param hparam hproof_param hthreshold

end

end
end PCP.BGHSV04
