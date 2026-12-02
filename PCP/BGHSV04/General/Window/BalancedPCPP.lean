import PCP.BGHSV04.General.Window.PCPP
import PCP.BGHSV04.General.Balanced.Robustness
import PCP.BGHSV04.General.Balanced.Completeness

/-!
# The general-`m` window PCPP at the balanced query count

`exists_bundledPhysicalGeneralWindow_weightedBinaryPCPPVerifierRep` (module
`PCP.BGHSV04.General.Window.PCPP`) has query count
`binaryQueryCount bundleBits (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat)`,
which `generalWindowBinaryQueryCount_ge_factorial` shows is at least `|F|!`, not the
`n^{1/m}·poly(log n, 1/δ)` of Theorem 3.1 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan.

This file proves the same PCPP statement at the balanced query count
`balancedQueryCount M L = M · L`, which only changes the map from interface query slots to the
verifier's query positions:

* completeness transfers unchanged
  (`blockedCanonical_bundledPhysicalGeneralBalanced_canonical_completenessRep`), because both
  interface verifiers pull back the same local view and the factorial slot map is surjective;
* soundness loses exactly `1 / L` (`generalBalanced_avg_sub_le_of_avg_le`), recorded in the
  threshold `bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold` as one explicit
  subtraction.

With `balancedGeneralWindowBinaryQueryCount_pow_lt_of_blockHeight` this gives the
`n^{1/m}·poly(log n, 1/δ)` query count of Theorem 3.1.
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

/-! ### 1. The `1 / L` price, as a named constant -/

/-- **The balanced general-`m` window robustness threshold**:
`bundledPhysicalGeneralWindowWeightedRobustThreshold` minus `1 / L`.

The subtraction is kept as a separate term because it is the cost of the polynomial query count
`M · L` and is controlled by the choice of `L`: for instance `L = ⌈3/ρ⌉` keeps `2ρ/3` of a target
`ρ` at query count `O(M/ρ)`, within Theorem 3.1's `poly(1/δ)`. -/
def bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold
    (rep slotUpper inputRepeat proofRepeat nodeCount bundleBits inputN n L : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε samplingDelta inputFarDelta : ℝ) : ℝ :=
  bundledPhysicalGeneralWindowWeightedRobustThreshold rep slotUpper inputRepeat proofRepeat
      nodeCount bundleBits inputN n F ε samplingDelta inputFarDelta -
    1 / (L : ℝ)

theorem bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold_eq
    (rep slotUpper inputRepeat proofRepeat nodeCount bundleBits inputN n L : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε samplingDelta inputFarDelta : ℝ) :
    bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold rep slotUpper inputRepeat
        proofRepeat nodeCount bundleBits inputN n L F ε samplingDelta inputFarDelta =
      bundledPhysicalGeneralWindowWeightedRobustThreshold rep slotUpper inputRepeat proofRepeat
          nodeCount bundleBits inputN n F ε samplingDelta inputFarDelta -
        1 / (L : ℝ) := rfl

/-- The balanced threshold is at most the unbalanced window threshold. -/
theorem bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold_le
    (rep slotUpper inputRepeat proofRepeat nodeCount bundleBits inputN n L : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε samplingDelta inputFarDelta : ℝ) :
    bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold rep slotUpper inputRepeat
        proofRepeat nodeCount bundleBits inputN n L F ε samplingDelta inputFarDelta ≤
      bundledPhysicalGeneralWindowWeightedRobustThreshold rep slotUpper inputRepeat proofRepeat
        nodeCount bundleBits inputN n F ε samplingDelta inputFarDelta := by
  rw [bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold_eq]
  have : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
  linarith

/-! ### 2. The balanced general-`m` window PCPP -/

set_option linter.unusedVariables.analyzeTactics true in
set_option maxHeartbeats 60000000 in
/-- **General-`m` binary PCPP at the balanced query count.**

For every `L > 0` there is `α > 0` such that, for every `rep > 0` and parameters satisfying the
listed hypotheses, the statement of
`exists_bundledPhysicalGeneralWindow_weightedBinaryPCPPVerifierRep` holds at the interface
query count `balancedQueryCount M L = M · L`, with robustness taken against the balanced window
threshold (the unbalanced one minus `1 / L`).

Completeness is transported by
`blockedCanonical_bundledPhysicalGeneralBalanced_canonical_completenessRep`; soundness is the
averaged bound of the factorial-count verifier, less the pointwise `1 / L` of
`generalBalanced_avg_sub_le_of_avg_le`. Together with
`balancedGeneralWindowBinaryQueryCount_pow_lt_of_blockHeight` this gives the
`n^{1/m}·poly(log n, 1/δ)` query count of Theorem 3.1, which the factorial count cannot
(`generalWindowBinaryQueryCount_ge_factorial`). -/
theorem exists_bundledPhysicalGeneralWindowBalanced_weightedBinaryPCPPVerifierAlpha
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
        (X : CircuitValueInput inputN)
        (hmh : (n + 1) * h =
          RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2))
        (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
        (direction : Y → (Fin (n + 1) → F))
        (hdirY : ∀ y : Y, direction y ≠ 0)
        (assignment : Fin (5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → (Fin (n + 1) → F) → F)
        (constraint : Fin (5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
            Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
        (hcard : Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) (n + 1)) ≤
            2 ^ bundleBits)
        (hcardEq : Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) (n + 1)) =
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
              (inputPaddedTranslatedCircuit X.2.1 X.1.2) hmh
              (commonTwoIndexRouteDimension_ge_five X)) j).totalDegree ≤ gateDegree)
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
        (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
          (samplingDelta ^ 2 *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12)
        (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
          (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
        (hτ : 0 ≤ inputFarDelta - samplingDelta / 324)
        (hassignment : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ dA)
        (hconstraint : ∀ (_i : Fin (5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2))) (j : Fin (n + 2)) (b : Fin 2),
          (if b = 0 then
              Fintype.card (Fin 4 → ZMod 2) *
                ((n + 1) * Fintype.card (Fin h → ZMod 2))
            else
              ((Fintype.card ConstantGateType - 1) +
                3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
                ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
            (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ dP)
        (hdegree : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ degreeBound)
        (hthreshold : rho ≤ bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta) inputRepeat
          proofRepeat (Fintype.card (Fin h → ZMod 2)) bundleBits inputN n L F ε
          samplingDelta inputFarDelta),
        let l := 5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)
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
          V.RobustSoundness rho := by
  classical
  obtain ⟨α, hα, hsoundAll⟩ := exists_bundledPhysicalGeneralWindow_soundness_constantAlpha
  refine ⟨α, hα, ?_⟩
  intro rep hrep
  have hsound := hsoundAll rep hrep
  intro F _ _ _ _ Y _ _ inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
    inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hhh X hmh
    hGateCard direction hdirY assignment constraint hcard hcardEq hn hdA hdP hdim hlambda
    hsmall hlambdaBound hcardY hεpos hεα hgate hpsi hresDegree₀ hresDegree₁ hrootZero
    hrootEdge hbits hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one hε
    hdegree_param hdegree_card hparam hproof_param hτ hassignment hconstraint hdegree hthreshold
  dsimp only
  let l := 5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)
  let hl : 0 < l := commonTwoIndexLayerPos X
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
        (inputPaddedTranslatedCircuit X.2.1 X.1.2) hmh
        (commonTwoIndexRouteDimension_ge_five X))
  let inputPoint := blockedGeneralRawInputPoint basis hhf X hmh
  let MV := bundledPhysicalGeneralSymbolQueryVerifierRep rep
    (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
    basis hh4 hl inputPoint (blockedGeneralRawInputPoint_injective basis hhf X hmh)
    hcard hbits h nodes direction pivot nextLayer edgeFlag edgeNudge
    (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
    assignment constraint
  let MVb := bundledPhysicalGeneralBalancedSymbolQueryVerifierRep rep L
    (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
    basis hh4 hl inputPoint (blockedGeneralRawInputPoint_injective basis hhf X hmh)
    hcard hbits h nodes direction pivot nextLayer edgeFlag edgeNudge
    (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
    assignment constraint
  have hMV_eq
      (assignment' : Fin l → (Fin (n + 1) → F) → F)
      (constraint' : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :
      bundledPhysicalGeneralSymbolQueryVerifierRep rep
        (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
        basis hh4 hl inputPoint (blockedGeneralRawInputPoint_injective basis hhf X hmh)
        hcard hbits h nodes direction pivot nextLayer edgeFlag edgeNudge
        (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
        assignment' constraint' = MV := by
    rfl
  have hMVb_eq
      (assignment' : Fin l → (Fin (n + 1) → F) → F)
      (constraint' : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :
      bundledPhysicalGeneralBalancedSymbolQueryVerifierRep rep L
        (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
        basis hh4 hl inputPoint (blockedGeneralRawInputPoint_injective basis hhf X hmh)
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
    have hbound := hsound F Y inputN f n h dA dP gateDegree psiDegree degreeBound
      bundleBits inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta basis hh4 hhf hhh
      X hmh hGateCard direction hdirY (combineProof W π) hcard hcardEq hn hfarZ hdA hdP
      hdim hlambda hsmall hlambdaBound hcardY hεpos hεα hgate hpsi hresDegree₀ hresDegree₁
      hrootZero hrootEdge hbits hInput hProof hA hsampling0 hsampling1 hinput_lt
      hinput_le_one hε hdegree_param hdegree_card hparam hproof_param hτ
    dsimp only [l, hl, nodeCount, nodes, pivot, nextLayer, edgeFlag, edgeNudge, psi1,
      gatePolynomial, inputPoint, MV] at hMV_eq hbound
    rw [hMV_eq] at hbound
    have hbal := generalBalanced_avg_sub_le_of_avg_le rep L hL
      (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hl inputPoint (blockedGeneralRawInputPoint_injective basis hhf X hmh)
      hcard hbits hA hn hProofLen hInput hProof h nodes direction pivot nextLayer edgeFlag
      edgeNudge (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
      assignment constraint (combineProof W π) hgeneral hbound
    refine hthreshold.trans ?_
    rw [bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold_eq]
    simpa [WVb, MVb, binaryLocalDistToAccept] using hbal
  refine ⟨{
    toQueryVerifier := Q
    completeness := ?_
    soundness := ?_ }, ?_⟩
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
    have hDval : (inputPaddedTranslatedCircuit X.2.1 X.1.2).eval σ
        (inputPaddedTranslatedCircuit X.2.1 X.1.2).output = true := by
      calc
        _ = X.2.1.value (fun i => σ (Fin.castLE X.1.2 i)) X.2.1.output := by
          simpa using inputPaddedTranslatedCircuit_eval_of_input X.2.1 X.1.2 σ
        _ = true := by
          simpa [PCP.Circuit.satByInput] using hsat
    have houtput : (fanoutCircuit
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)).eval σ
        (fanoutCircuit (inputPaddedTranslatedCircuit X.2.1 X.1.2)).output = true := by
      rw [fanoutCircuit_preserves_function]
      exact hDval
    let canonicalAssignment := blockedCanonicalRawAssignment basis hh4 hhf X hmh σ
      (commonTwoIndexRouteDimension_ge_five X)
    let canonicalConstraint := blockedCanonicalRawConstraint basis hh4 hhf hhh X hmh hGateCard σ
      (commonTwoIndexRouteDimension_ge_five X)
    let proofSymbols := bundledPhysicalBinaryProof hcard h canonicalAssignment canonicalConstraint
    let proofBits : Fin (bundledProofLength F (n + 1)) → Fin bundleBits → Bool :=
      fun q => symbolBits (proofSymbols q)
    refine ⟨augmentedBinaryProof bundleBits (bundledProofLength F (n + 1)) proofBits, ?_⟩
    intro R
    have hsymbol := blockedCanonical_bundledPhysicalGeneralBalanced_canonical_completenessRep
      rep L basis hh4 hhf hhh X hmh σ houtput (commonTwoIndexRouteDimension_ge_five X)
      hGateCard hcard hbits direction pivot hassignment hconstraint hdegree R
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

end

end
end PCP.BGHSV04
