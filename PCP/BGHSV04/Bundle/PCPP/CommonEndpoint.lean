import PCP.BGHSV04.Bundle.PCPP.CommonCase
import PCP.BGHSV04.Bundle.PCPP.Weighted
import PCP.BGHSV04.Bundle.Physical.AcceptingWord

/-!
# Weighted robustness bound for the concrete two-index construction

This file combines the general aggregate bound of Section 8.3 and Lemma 8.11 of "Robust PCPs of
Proximity" (BGHSV04), `bundledPhysicalShort_weightedBinaryDistance_avg_ge_of_sixWay`, with the
six-way case split for the concrete circuit-value instance,
`bundledPhysicalShort_sixWayCase_of_common`. The result,
`bundledPhysicalShort_weightedBinaryDistance_avg_ge_of_common`, is the weighted robustness bound
for the two-index construction of `PCP.BGHSV04.Common`.

The case-split hypothesis `hcase` of the general bound is supplied, for every decoded assignment
and constraint table, by `bundledPhysicalShort_sixWayCase_of_common`. The hypothesis
`hCphysical` that the local accepting set is nonempty holds in general
(`bundledPhysicalAlgebraicVerifier_acceptLocal_nonempty`): `bundledPhysicalAlgebraicBinaryAccepts`
quantifies existentially over a bundle view and does not require it to agree with the
`assignment`/`constraint` tables. The explicit accepting word uses zero assignments and
sets the two edge constraint coordinates to the values forced by the edge rules.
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

set_option maxHeartbeats 60000000 in
/-- Weighted robustness of the bundled short verifier for the concrete circuit-value instance
(Section 8.3 and Lemma 8.11 of BGHSV04). If the implicit input `W` is `inputFarDelta`-far from the
circuit-value language and the parameters satisfy the stated bounds, then for every choice of
decoded assignment and constraint tables the average over the verifier's randomness of the
binary distance to acceptance of the exact weighted verifier is at least
`bundledPhysicalShortWeightedRobustThreshold`. -/
theorem bundledPhysicalShort_weightedBinaryDistance_avg_ge_of_common
    {n B f bundleBits assignmentDegree constraintDegree repairDegree inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta lambda : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W inputFarDelta)
    (hn : 0 < n)
    (z : Fin (n + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (hinputZ : ∀ i, eccBoolToFinTwo (binaryExtractInput z i) = W i)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hε : 8 * ε ≤ (1 / 4 : ℝ))
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hdegree_param : ((repairDegree + 1 : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ≤ 1 / 6)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
    (hassignRepair : assignmentDegree ≤ repairDegree)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 * Probability.eventProb (inputLocationEvent
          (commonTwoIndexInputPoint basis hBf hB X))) ≤ samplingDelta / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤
        constraintDegree)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max (Fintype.card
                  (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤
        constraintDegree)
    -- Hypotheses of `bundledPhysicalShort_weightedBinaryDistance_avg_ge_of_sixWay` not implied by
    -- those above: the (arbitrary) decoded tables read by the query verifier, the bound on the
    -- bundle alphabet size, positivity of the repeat counts and of the answer-bit length, and the
    -- root bound `constraintDegree / |F| ≤ ε` used in Claim 8.5.
    (assignment : Fin (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hcard : Fintype.card
        (bundledProofAlphabet F (5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let V := bundledPhysicalShortSymbolQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := repairDegree) basis hh4 hlX (commonTwoIndexInputPoint basis hBf hB X)
      (commonTwoIndexInputPoint_injective basis hBf hB X) hcard
      (by
        have h1 : (2 : ℕ) ^ 1 ≤ 2 ^ bundleBits := Nat.pow_le_pow_right (by norm_num) hA
        simpa using h1)
      (structuredHNodes basis hXf) direction pivot
      (fun j => wrappedDeBruijnLayerSuccessor hlX j)
      (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
      (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
      (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
      (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint
    let hProofLen : 0 < bundledProofLength F 1 := by
      rw [bundledProofLength_eq]
      simpa using (Fintype.card_pos : 0 < Fintype.card F)
    bundledPhysicalShortWeightedRobustThreshold
        (F := F) (K := n)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (h := Fintype.card (Fin hX → ZMod 2)) (bundleBits := bundleBits)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2)) pivot =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof)
          hA () z r) := by
  classical
  dsimp only
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  have hbits : 2 ≤ 2 ^ bundleBits := by
    have h1 : (2 : ℕ) ^ 1 ≤ 2 ^ bundleBits := Nat.pow_le_pow_right (by norm_num) hA
    simpa using h1
  let V := bundledPhysicalShortSymbolQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := repairDegree) basis hh4 hlX
    (commonTwoIndexInputPoint basis hBf hB X)
    (commonTwoIndexInputPoint_injective basis hBf hB X) hcard hbits
    (structuredHNodes basis hXf) direction pivot
    (fun j => wrappedDeBruijnLayerSuccessor hlX j)
    (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
    (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
    (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
    (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint
  let hProofLen : 0 < bundledProofLength F 1 := by
    rw [bundledProofLength_eq]
    simpa using (Fintype.card_pos : 0 < Fintype.card F)
  change _ ≤ Probability.avg (fun r : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot =>
    binaryLocalDistToAccept
      (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof)
      hA () z r)
  exact bundledPhysicalShort_weightedBinaryDistance_avg_ge_of_sixWay
    basis hh4 hlX (commonTwoIndexInputPoint basis hBf hB X)
    (commonTwoIndexInputPoint_injective basis hBf hB X) hcard hbits hn hInput hProof hA
    (structuredHNodes basis hXf) direction pivot
    (fun j => wrappedDeBruijnLayerSuccessor hlX j)
    (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
    (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
    (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
    (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon)
    assignment constraint z hdir hsamplingDelta hinput_lt hroot
    (fun r => bundledPhysicalAlgebraicVerifier_acceptLocal_nonempty hcard direction pivot
      assignmentDegree constraintDegree (structuredHNodes basis hXf)
      (fun j => wrappedDeBruijnLayerSuccessor hlX j)
      (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
      (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
      (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
      (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint r)
    (fun assignment' constraint' =>
      bundledPhysicalShort_sixWayCase_of_common basis hh4 hBf hB hGateCardCommon X W hfar hn
        z hinputZ direction pivot hdir hsmall hlambda hsamplingDelta hε hinput_lt hinput_le_one
        hdegree_param hcardRepair hassignRepair hparam hproof_param hresDegree₀ hresDegree₁
        assignment' constraint')

end

end
end PCP.BGHSV04
