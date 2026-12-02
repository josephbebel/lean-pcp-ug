import PCP.BGHSV04.General.Window.BalancedPCPP
import PCP.BGHSV04.General.Balanced.PadCompleteness
import PCP.BGHSV04.General.Balanced.Nonempty
import PCP.BGHSV04.General.Window.PadPCPP

/-!
# The balanced general-`m` window PCPP at an arbitrary pad count

`exists_bundledPhysicalGeneralWindowBalanced_weightedBinaryPCPPVerifierAlpha` (module
`PCP.BGHSV04.General.Window.BalancedPCPP`) is the balanced window PCPP for the padded circuit
`inputPaddedTranslatedCircuit X.2.1 X.1.2` used at `m = 1`. Its block hypothesis
`(n + 1) · h = RouteDimension …` cannot hold for `m ≥ 2` (`not_dvd_uniformRouteDimension`).

This file relates to `PCP.BGHSV04.General.Window.BalancedPCPP` as
`PCP.BGHSV04.General.Window.PadPCPP` relates to `PCP.BGHSV04.General.Window.PCPP`: it proves the
same statement for `padTranslatedCircuitOf X padCount`, for any pad count with `17 ≤ padCount`.
Taking `padCount = blockRoutePadCount (n + 1) X.2.1 X.1.2` makes the block hypothesis hold by
construction; this is how `PCP.BGHSV04.General.Window.BalancedUniform` uses it.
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

set_option linter.unusedVariables.analyzeTactics true in
set_option maxHeartbeats 60000000 in
/-- **General-`m` binary PCPP at the balanced query count, for any pad count.**

There is `α > 0` such that for every `L > 0`, every `rep > 0`, every pad count `padCount ≥ 17` and
parameters satisfying the listed hypotheses, if `rho` is at most the balanced window threshold
(the unbalanced one minus `1 / L`), then the circuit `padTranslatedCircuitOf X padCount` has a
binary `PCPPVerifier` at the interface query count `balancedQueryCount M L = M · L` with
`RobustSoundness rho`.

Completeness is transported by
`padCanonical_bundledPhysicalGeneralBalanced_canonical_completenessRep`; soundness is the averaged
bound of the factorial-count verifier, less the pointwise `1 / L` of
`generalBalanced_avg_sub_le_of_avg_le`. Together with
`balancedGeneralWindowBinaryQueryCount_pow_lt_of_blockHeight` this gives the
`n^{1/m}·poly(log n, 1/δ)` query count of Theorem 3.1, which the factorial count cannot
(`generalWindowBinaryQueryCount_ge_factorial`).

Both `L` and `rep` are quantified inside `∃ α`. The low-degree constant `α` comes from
`exists_padGeneralWindow_soundness_constantAlpha`, which involves neither `L` nor `rep`. The
parameter selection of `exists_generalMainConstructExpectedRobust` must fix the universal constant
`c`, and hence `α`, before `γ` and `δ`, while the balanced arity width must grow like `1/(γ·δ)`
(`balancedArityPrice_forces_L_ge`); with the order `∀ L, ∃ α` this would be circular. -/
theorem exists_padGeneralWindowBalanced_weightedBinaryPCPPVerifierAlphaUniformL :
    ∃ α : ℝ, 0 < α ∧
      ∀ (L : ℕ), 0 < L →
      ∀ (rep : ℕ), 0 < rep →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
          inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta rho : ℝ)
        (basis : Module.Basis (Fin f) (ZMod 2) F)
        (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h)
        {padCount : ℕ} [Fact (17 ≤ padCount)]
        (X : CircuitValueInput inputN)
        (hmh : (n + 1) * h =
          RouteDimension (padTranslatedCircuitOf X padCount))
        (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
        (direction : Y → (Fin (n + 1) → F))
        (hdirY : ∀ y : Y, direction y ≠ 0)
        (assignment : Fin (5 * RouteDimension
          (padTranslatedCircuitOf X padCount)) → (Fin (n + 1) → F) → F)
        (constraint : Fin (5 * RouteDimension
          (padTranslatedCircuitOf X padCount)) →
            Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
        (hcard : Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1)) ≤
            2 ^ bundleBits)
        (hcardEq : Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1)) =
            2 ^ bundleBits)
        (hn : 0 < inputN)
        (hdA : 5 * dA ≤ Fintype.card F)
        (hdP : 5 * dP ≤ Fintype.card F)
        (hdim : ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F)
        (hlambda : 0 ≤ lambda)
        (hsmall : finiteFieldSmallBias (F := F) direction lambda)
        (hlambdaBound : lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F))
        (hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1))
        (hεpos : 0 < ε)
        (hεα : ε / 2 ^ 28 ≤ α)
        (hgate : ∀ j,
          (structuredGateInterpolants basis hhf (canonicalConstantGateNodesOf hGateCard)
            (canonicalConstantGateTableBlocked
              (padTranslatedCircuitOf X padCount) hmh
              (padTranslatedCircuitOf_routeDimension_ge_five X padCount)) j).totalDegree ≤ gateDegree)
        (hpsi : (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F))).totalDegree ≤ psiDegree)
        (hresDegree₀ : max ((n + 1) * dP)
          (Fintype.card (Fin 4 → ZMod 2) * ((n + 1) * dA)) ≤ degreeBound)
        (hresDegree₁ : max ((n + 1) * dP)
          (psiDegree * max gateDegree ((n + 1) * dA)) ≤ degreeBound)
        (hrootZero : ((((n + 1) * dP + Fintype.card (Fin h → ZMod 2) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤ ε)
        (hrootEdge : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε)
        (hbits : 2 ≤ 2 ^ bundleBits)
        (hInput : 0 < inputRepeat)
        (hProof : 0 < proofRepeat)
        (hA : 0 < bundleBits)
        (hsampling0 : 0 < samplingDelta)
        (hsampling1 : samplingDelta ≤ 1)
        (hinput_lt : samplingDelta < inputFarDelta)
        (hinput_le_one : inputFarDelta ≤ 1)
        (hε : 8 * ε ≤ (1 / 4 : ℝ))
        (hdegree_param : ((degreeBound + 1 : ℕ) : ℝ) /
          (Fintype.card F : ℝ) ≤ 1 / 6)
        (hdegree_card : degreeBound + 1 ≤ Fintype.card F)
        (_ : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
          (samplingDelta ^ 2 *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12)
        (_ : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
          (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
        (_ : 0 ≤ inputFarDelta - samplingDelta / 324)
        (_ : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ dA)
        (_ : ∀ (_i : Fin (5 * RouteDimension
          (padTranslatedCircuitOf X padCount))) (j : Fin (n + 2)) (b : Fin 2),
          (if b = 0 then
              Fintype.card (Fin 4 → ZMod 2) *
                ((n + 1) * Fintype.card (Fin h → ZMod 2))
            else
              ((Fintype.card ConstantGateType - 1) +
                3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
                ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
            (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ dP)
        (_ : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ degreeBound)
        (_ : rho ≤ bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta) inputRepeat
          proofRepeat (Fintype.card (Fin h → ZMod 2)) bundleBits inputN n L F ε
          samplingDelta inputFarDelta),
        let l := 5 * RouteDimension (padTranslatedCircuitOf X padCount)
        let nodeCount := Fintype.card (Fin h → ZMod 2)
        let pivot := nonzeroDirectionPivot (F := F) direction hdirY
        ∃ V : PCPPVerifier Unit inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (weightedQueryCount
                (balancedQueryCount
                  (bundledPhysicalGeneralFullQueryCountRep rep F nodeCount) L)
                inputRepeat proofRepeat))
            (GeneralTestRandom F Y l n nodeCount pivot)
            (fun _ W => circuitValueLanguage inputN X W) inputFarDelta (1 - rho),
          V.RobustSoundness rho ∧
            ∀ (x : Unit) (R : GeneralTestRandom F Y l n nodeCount pivot), Set.Nonempty
              {w : Fin (binaryQueryCount bundleBits
                  (weightedQueryCount
                    (balancedQueryCount
                      (bundledPhysicalGeneralFullQueryCountRep rep F nodeCount) L)
                    inputRepeat proofRepeat)) → Fin (2 ^ 1) |
                V.toQueryVerifier.acceptLocal x R w} := by
  classical
  obtain ⟨α, hα, hsoundAll⟩ := exists_padGeneralWindow_soundness_constantAlpha
  refine ⟨α, hα, ?_⟩
  intro L hL rep hrep
  have hsound := hsoundAll rep hrep
  intro F _ _ _ _ Y _ _ inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
    inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hhh
    padCount _ X hmh
    hGateCard direction hdirY assignment constraint hcard hcardEq hn hdA hdP hdim hlambda
    hsmall hlambdaBound hcardY hεpos hεα hgate hpsi hresDegree₀ hresDegree₁ hrootZero
    hrootEdge hbits hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one hε
    hdegree_param hdegree_card hparam hproof_param hτ hassignment hconstraint hdegree hthreshold
  dsimp only
  let l := 5 * RouteDimension (padTranslatedCircuitOf X padCount)
  let hl : 0 < l := padTranslatedCircuitOf_layerPos X padCount
  let nodeCount := Fintype.card (Fin h → ZMod 2)
  let nodes : Fin nodeCount → F := structuredHNodes basis hhf
  let pivot := nonzeroDirectionPivot (F := F) direction hdirY
  let nextLayer : Fin l → Fin l := wrappedDeBruijnLayerSuccessor hl
  let edgeFlag : Fin l → Fin 2 := bundledPhysicalEdgeLineFlag h nextLayer
  let edgeNudge : Fin l → F := bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh
  let psi1 : MvPolynomial (Fin 4) F :=
    gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
      (fun v : Fin 4 → ZMod 2 => structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
      (constantGateRule (F := F))
  let gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F :=
    structuredGateInterpolants basis hhf (canonicalConstantGateNodesOf hGateCard)
      (canonicalConstantGateTableBlocked
        (padTranslatedCircuitOf X padCount) hmh
        (padTranslatedCircuitOf_routeDimension_ge_five X padCount))
  let inputPoint := padGeneralRawInputPoint basis hhf X hmh
  let MV := bundledPhysicalGeneralSymbolQueryVerifierRep rep
    (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
    basis hh4 hl inputPoint (padGeneralRawInputPoint_injective basis hhf X hmh)
    hcard hbits h nodes direction pivot nextLayer edgeFlag edgeNudge
    (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
    assignment constraint
  let MVb := bundledPhysicalGeneralBalancedSymbolQueryVerifierRep rep L
    (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
    basis hh4 hl inputPoint (padGeneralRawInputPoint_injective basis hhf X hmh)
    hcard hbits h nodes direction pivot nextLayer edgeFlag edgeNudge
    (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
    assignment constraint
  have hMV_eq
      (assignment' : Fin l → (Fin (n + 1) → F) → F)
      (constraint' : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :
      bundledPhysicalGeneralSymbolQueryVerifierRep rep
        (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
        basis hh4 hl inputPoint (padGeneralRawInputPoint_injective basis hhf X hmh)
        hcard hbits h nodes direction pivot nextLayer edgeFlag edgeNudge
        (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
        assignment' constraint' = MV := by
    rfl
  have hMVb_eq
      (assignment' : Fin l → (Fin (n + 1) → F) → F)
      (constraint' : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :
      bundledPhysicalGeneralBalancedSymbolQueryVerifierRep rep L
        (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
        basis hh4 hl inputPoint (padGeneralRawInputPoint_injective basis hhf X hmh)
        hcard hbits h nodes direction pivot nextLayer edgeFlag edgeNudge
        (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
        assignment' constraint' = MVb := by
    rfl
  have hProofLen : 0 < bundledProofLength F (n + 1) := by
    rw [bundledProofLength_eq]
    positivity
  let WVb := exactWeightedMixedQueryVerifier MVb hn hProofLen hInput hProof
  let Q := exactWeightedBinaryQueryVerifier MVb hn hProofLen hInput hProof hA
  have hline : Nonempty (canonicalLineCarrier (F := F) pivot) :=
    nonempty_canonicalLineCarrier pivot
  have hzero : Nonempty (zeroPropagationRandom F l (n + 1)) :=
    nonempty_zeroPropagationRandom (F := F) (n := n) hl
  have hgeneral : Nonempty (GeneralTestRandom F Y l n nodeCount pivot) := by
    let algebraic : AlgebraicTestRandom F Y l n nodeCount pivot :=
      { lowLine := Classical.choice hline
        edgeFiber := fun _ => 0
        zeroLine := Classical.choice hzero
        identityFiber := fun _ => 0 }
    let zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)) :=
      ⟨fun _ => 0, by simp⟩
    exact ⟨(algebraic, zeroBase)⟩
  let : Nonempty (GeneralTestRandom F Y l n nodeCount pivot) := hgeneral
  have hdist : ∀ (W : ImplicitInput inputN 1),
      IsFarFromLanguage (circuitValueLanguage inputN) X W inputFarDelta →
      ∀ π : Fin (binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2,
      rho ≤ Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
        binaryLocalDistToAccept WVb hA () (combineProof W π) R) := by
    intro W hfar π
    have hinputZ :
        (fun i => eccBoolToFinTwo (binaryExtractInput (combineProof W π) i)) = W := by
      funext i
      simp [binaryExtractInput, combineProof]
    have hfarZ : IsFarFromLanguage (circuitValueLanguage inputN) X
        (fun i => eccBoolToFinTwo (binaryExtractInput (combineProof W π) i))
        inputFarDelta := by
      rw [hinputZ]
      exact hfar
    have hsoundPrefix := hsound F Y inputN f n h dA dP gateDegree psiDegree degreeBound
      bundleBits inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta basis hh4 hhf hhh
      X hmh hGateCard direction hdirY (combineProof W π) hcard hcardEq hn hfarZ hdA hdP
      hdim hlambda hsmall hlambdaBound hcardY hεpos hεα hgate hpsi hresDegree₀ hresDegree₁
      hrootZero hrootEdge hbits hInput hProof hA hsampling0 hsampling1 hinput_lt
      hinput_le_one hε hdegree_param hdegree_card
    have hbound := hsoundPrefix hparam hproof_param hτ
    dsimp only [l, hl, nodeCount, nodes, pivot, nextLayer, edgeFlag, edgeNudge, psi1,
      gatePolynomial, inputPoint, MV] at hMV_eq hbound
    rw [hMV_eq] at hbound
    have hbal := generalBalanced_avg_sub_le_of_avg_le rep L hL
      (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hl inputPoint (padGeneralRawInputPoint_injective basis hhf X hmh)
      hcard hbits hA hn hProofLen hInput hProof h nodes direction pivot nextLayer edgeFlag
      edgeNudge (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
      assignment constraint (combineProof W π) hgeneral hbound
    exact hthreshold.trans (by
      rw [bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold_eq]
      simpa [WVb, MVb, binaryLocalDistToAccept] using hbal)
  refine ⟨{
    toQueryVerifier := Q
    completeness := ?_
    soundness := ?_ }, ?_, ?_⟩
  · intro _ W hW
    let σ : Fin inputN → Bool := fun i => eccFinTwoToBool (W i)
    have hσ : ∀ i : Fin inputN, eccBoolToFinTwo (σ i) = W i := by
      intro i
      simp [σ]
    have hdec : ∀ j : Fin 2, eccFinTwoToBool j = decide (j = 1) := by decide
    have hsat : X.2.1.satByInput
        (fun i => σ (Fin.castLE X.1.2 i)) := by
      refine cast (congrArg _ ?_) hW
      funext i
      exact (hdec (W (Fin.castLE X.1.2 i))).symm
    have hDval : (padTranslatedCircuitOf X padCount).eval σ
        (padTranslatedCircuitOf X padCount).output = true := by
      calc
        _ = X.2.1.value (fun i => σ (Fin.castLE X.1.2 i)) X.2.1.output := by
          simpa using padTranslatedCircuit_eval_of_input X.2.1 X.1.2 padCount σ
        _ = true := by
          simpa [PCP.Circuit.satByInput] using hsat
    have houtput : (fanoutCircuit
        (padTranslatedCircuitOf X padCount)).eval σ
        (fanoutCircuit (padTranslatedCircuitOf X padCount)).output = true := by
      rw [fanoutCircuit_preserves_function]
      exact hDval
    let canonicalAssignment := padCanonicalRawAssignment basis hh4 hhf X hmh σ
      (padTranslatedCircuitOf_routeDimension_ge_five X padCount)
    let canonicalConstraint := padCanonicalRawConstraint basis hh4 hhf hhh X hmh hGateCard σ
      (padTranslatedCircuitOf_routeDimension_ge_five X padCount)
    let proofSymbols := bundledPhysicalBinaryProof hcard h canonicalAssignment canonicalConstraint
    let proofBits : Fin (bundledProofLength F (n + 1)) → Fin bundleBits → Bool :=
      fun q => symbolBits (proofSymbols q)
    refine ⟨augmentedBinaryProof bundleBits (bundledProofLength F (n + 1)) proofBits, ?_⟩
    intro R
    have hcanonicalComplete := padCanonical_bundledPhysicalGeneralBalanced_canonical_completenessRep
      (rep := rep) (L := L) (assignmentDegree := dA) (constraintDegree := dP)
      (degreeBound := degreeBound) basis hh4 hhf hhh X hmh σ houtput
      (padTranslatedCircuitOf_routeDimension_ge_five X padCount)
      hGateCard hcard hbits direction pivot
    have hsymbol := hcanonicalComplete hassignment hconstraint hdegree R
    rw [hMVb_eq] at hsymbol
    have hweighted : MVb.accepts () σ proofBits R := by
      simpa [canonicalAssignment, canonicalConstraint, proofSymbols, proofBits] using hsymbol
    have hbinary := (exactWeightedBinaryQueryVerifier_accepts_augmented_iff
      MVb hn hProofLen hInput hProof hA () σ proofBits R).2 hweighted
    have horacle : binaryAugmentedOracle σ proofBits =
        combineProof W
          (augmentedBinaryProof bundleBits (bundledProofLength F (n + 1)) proofBits) := by
      funext q
      induction q using Fin.addCases with
      | left i => simp [binaryAugmentedOracle, combineProof, hσ]
      | right j => simp [binaryAugmentedOracle, combineProof]
    simpa [Q, horacle] using hbinary
  · rintro ⟨⟩ W hfar π
    exact binaryProofQueryVerifier_acceptanceProb_le_one_sub_of_avg_localDist
      (V := WVb) hA () (combineProof W π) (hdist W hfar π)
  · rintro ⟨⟩ W hfar π
    exact hdist W hfar π
  · rintro ⟨⟩ R
    exact exactWeightedBinaryQueryVerifier_acceptLocal_nonempty MVb hn hProofLen hInput hProof hA
      () R
      (bundledPhysicalGeneralBalanced_acceptingBaseCandidates_nonempty rep L basis hh4 hl
        inputPoint (padGeneralRawInputPoint_injective basis hhf X hmh) hcard hbits h nodes
        direction pivot nextLayer edgeFlag edgeNudge (structuredEdgeRule₀ basis hh4)
        (structuredEdgeRule₁ psi1 gatePolynomial) assignment constraint R)


set_option linter.unusedVariables.analyzeTactics true in
/-- **The balanced general-`m` window PCPP at a fixed arity width `L`.**

The case of `exists_padGeneralWindowBalanced_weightedBinaryPCPPVerifierAlphaUniformL` at one `L`. -/
theorem exists_padGeneralWindowBalanced_weightedBinaryPCPPVerifierAlpha
    (L : ℕ) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (rep : ℕ), 0 < rep →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
          inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta rho : ℝ)
        (basis : Module.Basis (Fin f) (ZMod 2) F)
        (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h)
        {padCount : ℕ} [Fact (17 ≤ padCount)]
        (X : CircuitValueInput inputN)
        (hmh : (n + 1) * h =
          RouteDimension (padTranslatedCircuitOf X padCount))
        (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
        (direction : Y → (Fin (n + 1) → F))
        (hdirY : ∀ y : Y, direction y ≠ 0)
        (assignment : Fin (5 * RouteDimension
          (padTranslatedCircuitOf X padCount)) → (Fin (n + 1) → F) → F)
        (constraint : Fin (5 * RouteDimension
          (padTranslatedCircuitOf X padCount)) →
            Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
        (hcard : Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1)) ≤
            2 ^ bundleBits)
        (hcardEq : Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1)) =
            2 ^ bundleBits)
        (hn : 0 < inputN)
        (hdA : 5 * dA ≤ Fintype.card F)
        (hdP : 5 * dP ≤ Fintype.card F)
        (hdim : ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F)
        (hlambda : 0 ≤ lambda)
        (hsmall : finiteFieldSmallBias (F := F) direction lambda)
        (hlambdaBound : lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F))
        (hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1))
        (hεpos : 0 < ε)
        (hεα : ε / 2 ^ 28 ≤ α)
        (hgate : ∀ j,
          (structuredGateInterpolants basis hhf (canonicalConstantGateNodesOf hGateCard)
            (canonicalConstantGateTableBlocked
              (padTranslatedCircuitOf X padCount) hmh
              (padTranslatedCircuitOf_routeDimension_ge_five X padCount)) j).totalDegree ≤ gateDegree)
        (hpsi : (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F))).totalDegree ≤ psiDegree)
        (hresDegree₀ : max ((n + 1) * dP)
          (Fintype.card (Fin 4 → ZMod 2) * ((n + 1) * dA)) ≤ degreeBound)
        (hresDegree₁ : max ((n + 1) * dP)
          (psiDegree * max gateDegree ((n + 1) * dA)) ≤ degreeBound)
        (hrootZero : ((((n + 1) * dP + Fintype.card (Fin h → ZMod 2) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤ ε)
        (hrootEdge : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε)
        (hbits : 2 ≤ 2 ^ bundleBits)
        (hInput : 0 < inputRepeat)
        (hProof : 0 < proofRepeat)
        (hA : 0 < bundleBits)
        (hsampling0 : 0 < samplingDelta)
        (hsampling1 : samplingDelta ≤ 1)
        (hinput_lt : samplingDelta < inputFarDelta)
        (hinput_le_one : inputFarDelta ≤ 1)
        (hε : 8 * ε ≤ (1 / 4 : ℝ))
        (hdegree_param : ((degreeBound + 1 : ℕ) : ℝ) /
          (Fintype.card F : ℝ) ≤ 1 / 6)
        (hdegree_card : degreeBound + 1 ≤ Fintype.card F)
        (_ : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
          (samplingDelta ^ 2 *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12)
        (_ : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
          (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
        (_ : 0 ≤ inputFarDelta - samplingDelta / 324)
        (_ : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ dA)
        (_ : ∀ (_i : Fin (5 * RouteDimension
          (padTranslatedCircuitOf X padCount))) (j : Fin (n + 2)) (b : Fin 2),
          (if b = 0 then
              Fintype.card (Fin 4 → ZMod 2) *
                ((n + 1) * Fintype.card (Fin h → ZMod 2))
            else
              ((Fintype.card ConstantGateType - 1) +
                3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
                ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
            (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ dP)
        (_ : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ degreeBound)
        (_ : rho ≤ bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta) inputRepeat
          proofRepeat (Fintype.card (Fin h → ZMod 2)) bundleBits inputN n L F ε
          samplingDelta inputFarDelta),
        let l := 5 * RouteDimension (padTranslatedCircuitOf X padCount)
        let nodeCount := Fintype.card (Fin h → ZMod 2)
        let pivot := nonzeroDirectionPivot (F := F) direction hdirY
        ∃ V : PCPPVerifier Unit inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (weightedQueryCount
                (balancedQueryCount
                  (bundledPhysicalGeneralFullQueryCountRep rep F nodeCount) L)
                inputRepeat proofRepeat))
            (GeneralTestRandom F Y l n nodeCount pivot)
            (fun _ W => circuitValueLanguage inputN X W) inputFarDelta (1 - rho),
          V.RobustSoundness rho ∧
            ∀ (x : Unit) (R : GeneralTestRandom F Y l n nodeCount pivot), Set.Nonempty
              {w : Fin (binaryQueryCount bundleBits
                  (weightedQueryCount
                    (balancedQueryCount
                      (bundledPhysicalGeneralFullQueryCountRep rep F nodeCount) L)
                    inputRepeat proofRepeat)) → Fin (2 ^ 1) |
                V.toQueryVerifier.acceptLocal x R w} := by
  obtain ⟨α, hα, hmain⟩ := exists_padGeneralWindowBalanced_weightedBinaryPCPPVerifierAlphaUniformL
  refine ⟨α, hα, ?_⟩
  intro rep hrep F _ _ _ _ Y _ _ inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
    inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hhh
    padCount _ X hmh
    hGateCard direction hdirY assignment constraint hcard hcardEq hn hdA hdP hdim hlambda
    hsmall hlambdaBound hcardY hεpos hεα hgate hpsi hresDegree₀ hresDegree₁ hrootZero
    hrootEdge hbits hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one hε
    hdegree_param hdegree_card hparam hproof_param hτ hassignment hconstraint hdegree hthreshold
  have hPrefix := hmain L hL rep hrep F Y inputN f n h dA dP gateDegree psiDegree degreeBound
    bundleBits inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hhh
    X hmh hGateCard direction hdirY assignment constraint hcard hcardEq hn hdA hdP hdim hlambda
    hsmall hlambdaBound hcardY hεpos hεα hgate hpsi hresDegree₀ hresDegree₁ hrootZero hrootEdge
    hbits hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one hε hdegree_param
    hdegree_card
  exact hPrefix hparam hproof_param hτ hassignment hconstraint hdegree hthreshold
end

end
end PCP.BGHSV04
