import PCP.BGHSV04.Common.Binary.PCPP
import PCP.BGHSV04.Transform.ErrorReduction
import PCP.BGHSV04.Common.RepeatedDistance

/-!
# Error reduction for the binary two-index PCPP

This file applies the sampler-based error reduction of Lemma 2.11 of
Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*, to the binary PCPP verifier
of `commonTwoIndex_binaryPCPPVerifier_of_threshold`. Repeating the verifier on the samples of a
hitter (`goldreichPoweredWalkHitterRepeat_of_parameters`) turns expected robustness `ρ` into the
statement that, with probability at most `γ`, the local view is within `(1 - γ) · inputFarDelta`
of acceptance. The per-input lower bound on the robust threshold of Claim 8.5 is a hypothesis.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

set_option linter.style.haveILetI false in
/-- Under the hypotheses of `commonTwoIndex_binaryPCPPVerifier_of_threshold`, together with
`0 < ρ ≤ 1`, `0 < γ ≤ 1` and `(1 - γ) · inputFarDelta < ρ`, the binary PCPP verifier `V` for
Circuit Value exists and admits a hitter sampler `H` (with a positive repetition count `t` and a
bound on its additional randomness) such that, for every input far from the language and every
proof, the repeated verifier `V.hitterRepeat H` has local distance to acceptance at most
`(1 - γ) · inputFarDelta` with probability at most `γ` (`RobustSoundnessProb`). -/
theorem commonTwoIndex_binaryPCPP_poweredErrorReduction
    {n B f answerBits assignmentDegree constraintDegree degreeBound repairDegree : ℕ}
    {ε samplingDelta inputFarDelta lambda rho gamma : ℝ}
    {F : Type} {Y : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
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
        X)
    (hrho0 : 0 < rho)
    (hrho1 : rho ≤ 1)
    (hgamma0 : 0 < gamma)
    (hgamma1 : gamma ≤ 1)
    (hgap : 0 < rho - (1 - gamma) * inputFarDelta) :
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
        ∃ (t : ℕ) (Sample : Type) (_ : Fintype Sample),
          0 < t ∧ 0 < Fintype.card Sample ∧
            PCP.AdditiveRandomBitsBound
              (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) Sample t ∧
            ∃ H : PCP.HitterSampler
                (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
                Sample t (1 - rho) gamma,
              (PCPPVerifier.hitterRepeat V H).RobustSoundnessProb
                ((1 - gamma) * inputFarDelta) gamma := by
  have hquery : 0 < binaryQueryCount answerBits
      (factorialQueryCount
        (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
          2 * Fintype.card F)) := by
    unfold binaryQueryCount
    apply Nat.mul_pos
    · simpa [factorialQueryCount] using
        (Nat.factorial_pos
          (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
            2 * Fintype.card F))
    · omega
  obtain ⟨V, hVQ, hVrobust⟩ := commonTwoIndex_binaryPCPPVerifier_of_threshold
    (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
    (rho := rho) (assignmentDegree := assignmentDegree)
    (constraintDegree := constraintDegree) (degreeBound := degreeBound)
    (repairDegree := repairDegree) basis hn hh4 hBf hB hGateCardCommon hbits hA direction pivot
    hcard hcardRepair hassignment hdegree hconstraint R₀ hdir hresDegree₀ hresDegree₁
    hrootConstraint hrootDegreeBound hdegreeRepair hsmall hlambda hsamplingDelta hε hinput_lt
    hinput_le_one hdegree_param hparam hproof_param hthreshold
  have hlocal : ∀ (X : CircuitValueInput n)
      (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot),
      Set.Nonempty {w | V.toQueryVerifier.acceptLocal X R w} := by
    intro X R
    obtain ⟨view, hview⟩ := commonTwoIndex_mixedAcceptingCode_nonempty
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard X R
    have hmixed : Set.Nonempty {w |
        (symbolQueryLift
          (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
            (constraintDegree := constraintDegree) (degreeBound := degreeBound)
            basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits).acceptLocal X R w ∧
          (symbolQueryLift
            (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
              (constraintDegree := constraintDegree) (degreeBound := degreeBound)
              basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits).queryCompatible
            X R w} := ⟨view, hview⟩
    have hbinary := binaryAcceptLocal_nonempty_of_mixed_nonempty
      (symbolQueryLift
        (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits)
      hA X R hmixed
    rw [hVQ]
    simpa [binaryProofQueryVerifier] using hbinary
  have hs0 : 0 ≤ 1 - rho := by linarith
  have hs1 : 1 - rho < 1 := by linarith
  letI : Nonempty (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) := ⟨R₀⟩
  obtain ⟨t, Sample, sampleFintype, ht, hSample, hbitsSampler, H, hH⟩ :=
    goldreichPoweredWalkHitterRepeat_of_parameters
      (ε := gamma) (γ := rho - (1 - gamma) * inputFarDelta)
      hs0 hs1 hgamma0 hgamma1 hgap hquery V hlocal hVrobust
  refine ⟨V, hVQ, t, Sample, sampleFintype, ht, hSample, hbitsSampler, H, ?_⟩
  simpa only [sub_sub_cancel] using hH

end

end
end PCP.BGHSV04
