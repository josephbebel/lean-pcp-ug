import PCP.BGHSV04.General.DummyFree.PCPP
import PCP.BGHSV04.General.DummyFree.BalancedRobustness
import PCP.BGHSV04.General.Balanced.PadCompleteness
import PCP.BGHSV04.General.Balanced.Nonempty

/-!
# The general-`m` binary PCPP without dummy padding, at the balanced query count

Part of the formalization of the Main Construct (Theorem 3.1) of Ben-Sasson, Goldreich, Harsha,
Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*.

`PCP.BGHSV04.General.DummyFree.PCPP` builds the binary PCPP obtained by applying
`binaryProofQueryVerifier` directly to the symbol verifier, without the repetition layer
`exactWeightedMixedQueryVerifier` ("dummy-free"), at the factorial query count
`factorialQueryCount M = M !`, which is far above the `n^{1/m}·poly(log n, 1/δ)` of Theorem 3.1.
This file proves the analogue at `balancedQueryCount M L = M · L`
(`exists_padGeneralWindowBaseBalanced_binaryPCPPVerifierAlphaUniformL`), the dummy-free
counterpart of `PCP.BGHSV04.General.Window.PadBalancedPCPP`.

Compared with the weighted balanced construction, only the binary layer changes:

* completeness transfers unchanged, through `binaryProofQueryVerifier_accepts_augmented_iff`
  instead of `exactWeightedBinaryQueryVerifier_accepts_augmented_iff`;
* the robustness threshold drops by `1 / L`, by `generalBaseBalanced_avg_sub_le_of_avg_le`;
* the set of accepted local views stays nonempty, from the same accepted base candidate as in the
  weighted case (`bundledPhysicalGeneralBalanced_acceptingBaseCandidates_nonempty`).

The query count is the weighted one divided by `inputRepeat + proofRepeat`
(`binaryQueryCount_weighted_eq`).
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-! ### 1. The robustness threshold with the `1 / L` loss -/

/-- **The robustness threshold of the balanced dummy-free general-`m` window PCPP:**
`bundledPhysicalGeneralWindowBaseRobustThreshold … - 1 / L`.

The `1 / L` loss is kept as a separate term; with `L = ⌈4/(γδ)⌉` it is absorbed by halving `γ`
(`generalWindowBalancedThreshold_ge_of_halved`). -/
def bundledPhysicalGeneralWindowBaseBalancedRobustThreshold
    (rep slotUpper nodeCount bundleBits inputN n L : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε samplingDelta inputFarDelta : ℝ) : ℝ :=
  bundledPhysicalGeneralWindowBaseRobustThreshold rep slotUpper nodeCount bundleBits inputN n F
      ε samplingDelta inputFarDelta -
    1 / (L : ℝ)

theorem bundledPhysicalGeneralWindowBaseBalancedRobustThreshold_eq
    (rep slotUpper nodeCount bundleBits inputN n L : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε samplingDelta inputFarDelta : ℝ) :
    bundledPhysicalGeneralWindowBaseBalancedRobustThreshold rep slotUpper nodeCount bundleBits
        inputN n L F ε samplingDelta inputFarDelta =
      bundledPhysicalGeneralWindowBaseRobustThreshold rep slotUpper nodeCount bundleBits inputN n
          F ε samplingDelta inputFarDelta -
        1 / (L : ℝ) := rfl

/-- The balanced threshold is at most the threshold without the `1 / L` loss. -/
theorem bundledPhysicalGeneralWindowBaseBalancedRobustThreshold_le
    (rep slotUpper nodeCount bundleBits inputN n L : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε samplingDelta inputFarDelta : ℝ) :
    bundledPhysicalGeneralWindowBaseBalancedRobustThreshold rep slotUpper nodeCount bundleBits
        inputN n L F ε samplingDelta inputFarDelta ≤
      bundledPhysicalGeneralWindowBaseRobustThreshold rep slotUpper nodeCount bundleBits inputN n
        F ε samplingDelta inputFarDelta := by
  rw [bundledPhysicalGeneralWindowBaseBalancedRobustThreshold_eq]
  have : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
  linarith

/-! ### 2. Nonempty accepted local views for the dummy-free binary verifier -/

/-- `hlocal` for the dummy-free binary verifier: if the base verifier `V` has a compatible accepted
base candidate at `x`, `R`, then `binaryProofQueryVerifier V` has a nonempty set of accepted local
views there.

The analogue of `exactWeightedBinaryQueryVerifier_acceptLocal_nonempty` without the weighting
layer.  The candidate set `exactWeightedAcceptingBaseCandidates V x R` depends only on `V`, so the
same witness serves both binary verifiers. -/
theorem binaryProofQueryVerifier_acceptLocal_nonempty
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (R : Rand)
    (hC : (exactWeightedAcceptingBaseCandidates V x R).Nonempty) :
    Set.Nonempty {w : Fin (binaryQueryCount a queryCount) → Fin (2 ^ 1) |
      (binaryProofQueryVerifier V hA).acceptLocal x R w} := by
  classical
  obtain ⟨c, hc⟩ := hC
  simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter, Finset.mem_univ,
    true_and] at hc
  exact binaryAcceptLocal_nonempty_of_mixed_nonempty V hA x R ⟨c, hc.1, hc.2⟩

/-! ### 3. Comparison of the query counts -/

/-- **Dropping the weighting divides the binary query count by `inputRepeat + proofRepeat`.**

Hence every arity and size hypothesis of the dummy-free construction is weaker than the
corresponding hypothesis of the weighted one. -/
theorem binaryQueryCount_weighted_eq (a Q inputRepeat proofRepeat : ℕ) :
    binaryQueryCount a (weightedQueryCount Q inputRepeat proofRepeat) =
      binaryQueryCount a Q * (inputRepeat + proofRepeat) := by
  simp only [binaryQueryCount, weightedQueryCount]
  ring

/-- For `0 < inputRepeat`, the dummy-free binary query count is at most the weighted one. -/
theorem binaryQueryCount_le_weighted (a Q : ℕ) {inputRepeat proofRepeat : ℕ}
    (hInput : 0 < inputRepeat) :
    binaryQueryCount a Q ≤
      binaryQueryCount a (weightedQueryCount Q inputRepeat proofRepeat) := by
  rw [binaryQueryCount_weighted_eq]
  exact Nat.le_mul_of_pos_right _ (by omega)

/-! ### 4. The balanced dummy-free general-`m` window PCPP -/

set_option linter.unusedVariables.analyzeTactics true in
set_option maxHeartbeats 60000000 in
/-- **Binary PCPP over a general ambient space without dummy padding, at the balanced query count,
for an arbitrary pad count `padCount ≥ 17`.**

There is a constant `α > 0` such that for every `L > 0`, `rep > 0` and parameters satisfying the
listed hypotheses, with `rho` at most `bundledPhysicalGeneralWindowBaseBalancedRobustThreshold`,
there is a PCPP verifier for the Circuit Value language at proximity `inputFarDelta`, with
`binaryQueryCount bundleBits (balancedQueryCount M L)` binary queries, that has robust soundness
`rho` and a nonempty set of accepted local views at every random string.  The query count is
the one of `exists_padGeneralWindowBalanced_weightedBinaryPCPPVerifierAlphaUniformL` divided by
`inputRepeat + proofRepeat`.

Both `L` and `rep` are quantified inside `∃ α`: the constant must be fixed before `γ` and `δ`,
while `balancedArityPrice_forces_L_ge` forces `L` to grow like `1/(γ·δ)`. -/
theorem exists_padGeneralWindowBaseBalanced_binaryPCPPVerifierAlphaUniformL :
    ∃ α : ℝ, 0 < α ∧
      ∀ (L : ℕ), 0 < L →
      ∀ (rep : ℕ), 0 < rep →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits : ℕ)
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
              (padTranslatedCircuitOf_routeDimension_ge_five X padCount)) j).totalDegree ≤
                gateDegree)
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
        (_ : rho ≤ bundledPhysicalGeneralWindowBaseBalancedRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta)
          (Fintype.card (Fin h → ZMod 2)) bundleBits inputN n L F ε
          samplingDelta inputFarDelta),
        let l := 5 * RouteDimension (padTranslatedCircuitOf X padCount)
        let nodeCount := Fintype.card (Fin h → ZMod 2)
        let pivot := nonzeroDirectionPivot (F := F) direction hdirY
        ∃ V : PCPPVerifier Unit inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (balancedQueryCount
                (bundledPhysicalGeneralFullQueryCountRep rep F nodeCount) L))
            (GeneralTestRandom F Y l n nodeCount pivot)
            (fun _ W => circuitValueLanguage inputN X W) inputFarDelta (1 - rho),
          V.RobustSoundness rho ∧
            ∀ (x : Unit) (R : GeneralTestRandom F Y l n nodeCount pivot), Set.Nonempty
              {w : Fin (binaryQueryCount bundleBits
                  (balancedQueryCount
                    (bundledPhysicalGeneralFullQueryCountRep rep F nodeCount) L)) →
                Fin (2 ^ 1) | V.toQueryVerifier.acceptLocal x R w} := by
  classical
  obtain ⟨α, hα, hsoundAll⟩ := exists_padGeneralWindowBase_soundness_constantAlpha
  refine ⟨α, hα, ?_⟩
  intro L hL rep hrep
  have hsound := hsoundAll rep hrep
  intro F _ _ _ _ Y _ _ inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
    lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hhh
    padCount _ X hmh
    hGateCard direction hdirY assignment constraint hcard hcardEq hn hdA hdP hdim hlambda
    hsmall hlambdaBound hcardY hεpos hεα hgate hpsi hresDegree₀ hresDegree₁ hrootZero
    hrootEdge hbits hA hsampling0 hsampling1 hinput_lt hinput_le_one hε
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
  let Q := binaryProofQueryVerifier MVb hA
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
        binaryLocalDistToAccept MVb hA () (combineProof W π) R) := by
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
      bundleBits lambda ε samplingDelta inputFarDelta basis hh4 hhf hhh
      X hmh hGateCard direction hdirY (combineProof W π) hcard hcardEq hn hfarZ hdA hdP
      hdim hlambda hsmall hlambdaBound hcardY hεpos hεα hgate hpsi hresDegree₀ hresDegree₁
      hrootZero hrootEdge hbits hA hsampling0 hsampling1 hinput_lt
      hinput_le_one hε hdegree_param hdegree_card
    have hbound := hsoundPrefix hparam hproof_param hτ
    dsimp only [l, hl, nodeCount, nodes, pivot, nextLayer, edgeFlag, edgeNudge, psi1,
      gatePolynomial, inputPoint, MV] at hMV_eq hbound
    rw [hMV_eq] at hbound
    have hbal := generalBaseBalanced_avg_sub_le_of_avg_le rep L hL
      (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
      basis hh4 hl inputPoint (padGeneralRawInputPoint_injective basis hhf X hmh)
      hcard hbits hA h nodes direction pivot nextLayer edgeFlag
      edgeNudge (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
      assignment constraint (combineProof W π) hgeneral hbound
    exact hthreshold.trans (by
      rw [bundledPhysicalGeneralWindowBaseBalancedRobustThreshold_eq]
      simpa [MVb, binaryLocalDistToAccept] using hbal)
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
    have hmixed : MVb.accepts () σ proofBits R := by
      simpa [canonicalAssignment, canonicalConstraint, proofSymbols, proofBits] using hsymbol
    have hbinary := (binaryProofQueryVerifier_accepts_augmented_iff
      MVb hA () σ proofBits R).2 hmixed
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
      (V := MVb) hA () (combineProof W π) (hdist W hfar π)
  · rintro ⟨⟩ W hfar π
    exact hdist W hfar π
  · rintro ⟨⟩ R
    exact binaryProofQueryVerifier_acceptLocal_nonempty MVb hA () R
      (bundledPhysicalGeneralBalanced_acceptingBaseCandidates_nonempty rep L basis hh4 hl
        inputPoint (padGeneralRawInputPoint_injective basis hhf X hmh) hcard hbits h nodes
        direction pivot nextLayer edgeFlag edgeNudge (structuredEdgeRule₀ basis hh4)
        (structuredEdgeRule₁ psi1 gatePolynomial) assignment constraint R)

end

end
end PCP.BGHSV04
