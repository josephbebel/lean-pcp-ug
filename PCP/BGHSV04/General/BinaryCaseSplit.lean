import PCP.BGHSV04.General.QuantitativeCaseSplit
import PCP.BGHSV04.General.BinaryDistance
import PCP.BGHSV04.Fanout.PaddedInstance

/-!
# The binary form of the quantitative Lemma 8.8 case split at general ambient dimension

`exists_blockedGeneral_fieldDistance_quantitative_constant` proves the case split of Lemma 8.8 of
Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan for general `m`, with every numerical alternative a lower
bound on the average *field-level* local distance.  When the binary proof decodes everywhere to a
field-symbol oracle, `bundledPhysicalGeneralVerifier_binaryDistanceMass_ge_of_valid` turns each
such bound into the same bound on the average local *binary* distance of
`bundledPhysicalGeneralVerifier`.  This file applies that transfer to the four numerical
alternatives; the corrected polynomial tables and the input-farness alternative are unchanged.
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


set_option maxHeartbeats 30000000 in
/-- **The quantitative binary-distance case split of Lemma 8.8 at general ambient dimension.**

There is a constant `α > 0` such that, for a binary proof that decodes at every point to the
field-symbol oracle `oracle`, and under the field-size, small-bias and degree hypotheses listed,
either the scaled average local binary distance `binaryMass` of `bundledPhysicalGeneralVerifier`
is at least `|F| · ε / 2^28`, or there are corrected polynomial tables `A`, `P` of the stated
degrees, `8ε`-close to the decoded tables, such that `binaryMass` is at least `|F|(1 - 9ε)`,
`|F × 𝔽₂|(1 - 19ε)/2` or `|F|(1 - 41ε)/5`, or the input-farness alternative
`blockedGeneralInputFar` holds for `A`. -/
theorem exists_blockedGeneral_binaryDistance_quantitative_constant :
    ∃ α : ℝ, 0 < α ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits : ℕ)
        (lambda ε δ : ℝ)
        (basis : Module.Basis (Fin f) (ZMod 2) F)
        (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h)
        {padCount : ℕ} [Fact (17 ≤ padCount)]
        (X : CircuitValueInput inputN)
        (hmh : (n + 1) * h =
          RouteDimension (padTranslatedCircuitOf X padCount))
        (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
        (W : ImplicitInput inputN 1)
        (direction : Y → (Fin (n + 1) → F))
        (pivot : Y → Fin (n + 1))
        (oracle : (Fin (n + 1) → F) →
          bundledProofAlphabet F
            (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1))
        (proof : Fin (bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits))
        (hcard : Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1)) ≤
            2 ^ bundleBits)
        (_ : ∀ x,
          fieldSymbolDecode (F := bundledProofAlphabet F
            (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1))
              (proof (bundledProofPosition x)) = some (oracle x)),
        let l := 5 * RouteDimension (padTranslatedCircuitOf X padCount)
        let hl : 0 < l := padTranslatedCircuitOf_layerPos X padCount
        let nodeCount := Fintype.card (Fin h → ZMod 2)
        let nodes : Fin nodeCount → F := structuredHNodes basis hhf
        let nextLayer : Fin l → Fin l := wrappedDeBruijnLayerSuccessor hl
        let edgeFlag : Fin l → Fin 2 := bundledPhysicalEdgeLineFlag h nextLayer
        let edgeNudge : Fin l → F :=
          bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh
        let psi1 : MvPolynomial (Fin 4) F :=
          gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
            (constantGateRule (F := F))
        let gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F :=
          structuredGateInterpolants basis hhf
            (canonicalConstantGateNodesOf hGateCard)
            (canonicalConstantGateTableBlocked
              (padTranslatedCircuitOf X padCount) hmh
              (padTranslatedCircuitOf_routeDimension_ge_five X padCount))
        let V := bundledPhysicalGeneralVerifier
          (F := F) (Y := Y) (bundleBits := bundleBits)
          hcard
          h direction pivot dA dP nodes nextLayer edgeFlag edgeNudge
          (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
          (generalRawAssignmentOfOracle h oracle) (generalRawConstraintOfOracle h oracle)
        let binaryMass : ℝ :=
          (Fintype.card (bundledPhysicalGeneralQuerySlot F nodeCount) : ℝ) *
            Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
              distanceToCode {w | V.acceptLocal () R w} (V.localView () proof R))
        0 < inputN →
        IsFarFromLanguage (circuitValueLanguage inputN) X W δ →
        (∀ y : Y, direction y (pivot y) ≠ 0) →
        5 * dA ≤ Fintype.card F →
        5 * dP ≤ Fintype.card F →
        ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F →
        0 ≤ lambda →
        finiteFieldSmallBias (F := F) direction lambda →
        lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F) →
        (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1) →
        0 < ε →
        ε / 2 ^ 28 ≤ α →
        (∀ j, (gatePolynomial j).totalDegree ≤ gateDegree) →
        psi1.totalDegree ≤ psiDegree →
        max ((n + 1) * dP)
            (Fintype.card (Fin 4 → ZMod 2) * ((n + 1) * dA)) ≤ degreeBound →
        max ((n + 1) * dP)
            (psiDegree * max gateDegree ((n + 1) * dA)) ≤ degreeBound →
        ((((n + 1) * dP + nodeCount : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤ ε →
        (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε →
        ((Fintype.card F : ℝ) * (ε / 2 ^ 28) ≤ binaryMass ∨
          ∃ A : Fin l → MvPolynomial (Fin (n + 1)) F,
            ∃ P : Fin l → Fin (n + 2) → Fin 2 → MvPolynomial (Fin (n + 1)) F,
              (∀ i, (A i).totalDegree ≤ (n + 1) * dA) ∧
              (∀ i, relativeDistance (generalEdgeAssignmentOfOracle h oracle i)
                (fun x => MvPolynomial.eval x (A i)) < 8 * ε) ∧
              (∀ i j b, (P i j b).totalDegree ≤ (n + 1) * dP ∧
                relativeDistance (generalEdgeConstraintOfOracle h oracle i j b)
                  (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε) ∧
              ((Fintype.card F : ℝ) * (1 - 9 * ε) ≤ binaryMass ∨
                (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2) ≤ binaryMass ∨
                (Fintype.card F : ℝ) * ((1 - 41 * ε) / 5) ≤ binaryMass ∨
                blockedGeneralInputFar basis hh4 hhf X hmh W δ A)) := by
  obtain ⟨α, hα, hfield⟩ :=
    exists_blockedGeneral_fieldDistance_quantitative_constant
  refine ⟨α, hα, ?_⟩
  intro F _ _ _ _ Y _ _ inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
    lambda ε δ basis hh4 hhf hhh padCount _ X hmh hGateCard W direction pivot oracle proof hcard hdecode
  dsimp only
  intro hn hfar hdir hdA hdP hdim hlambda0 hbias hlambda hcardY hε hεα
    hgate hpsi hresDegree₀ hresDegree₁ hrootZero hrootEdge
  let l := 5 * RouteDimension (padTranslatedCircuitOf X padCount)
  let hl : 0 < l := padTranslatedCircuitOf_layerPos X padCount
  let nodeCount := Fintype.card (Fin h → ZMod 2)
  let nodes : Fin nodeCount → F := structuredHNodes basis hhf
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
  let fieldMass : ℝ :=
    (Fintype.card (bundledPhysicalGeneralQuerySlot F nodeCount) : ℝ) *
      Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
        distanceToCode
          (bundledPhysicalGeneralFieldAcceptingCode pivot h dA dP nodes nextLayer edgeFlag
            edgeNudge (structuredEdgeRule₀ basis hh4)
            (structuredEdgeRule₁ psi1 gatePolynomial) R.1)
          (fun q => oracle (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 q)))
  let V := bundledPhysicalGeneralVerifier hcard h direction pivot dA dP nodes nextLayer edgeFlag
    edgeNudge (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
    (generalRawAssignmentOfOracle h oracle) (generalRawConstraintOfOracle h oracle)
  let binaryMass : ℝ :=
    (Fintype.card (bundledPhysicalGeneralQuerySlot F nodeCount) : ℝ) *
      Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
        distanceToCode {w | V.acceptLocal () R w} (V.localView () proof R))
  have htransport (M : ℝ) (hM : M ≤ fieldMass) : M ≤ binaryMass := by
    simpa [fieldMass, binaryMass, V, l, nodeCount, nodes, nextLayer, edgeFlag, edgeNudge,
      psi1, gatePolynomial] using
      (bundledPhysicalGeneralVerifier_binaryDistanceMass_ge_of_valid hcard direction pivot h dA
        dP nodes nextLayer edgeFlag edgeNudge (structuredEdgeRule₀ basis hh4)
        (structuredEdgeRule₁ psi1 gatePolynomial) (generalRawAssignmentOfOracle h oracle)
        (generalRawConstraintOfOracle h oracle) proof oracle hdecode M hM)
  have hsplit := hfield F Y inputN f n h dA dP gateDegree psiDegree degreeBound lambda ε δ
    basis hh4 hhf hhh X hmh hGateCard W direction pivot oracle hn hfar hdir hdA hdP hdim
    hlambda0 hbias hlambda hcardY hε hεα hgate hpsi hresDegree₀ hresDegree₁ hrootZero
    hrootEdge
  rcases hsplit with hlow | ⟨A, P, hdegreeA, hcloseA, hcloseP, halternative⟩
  · left
    exact htransport _ hlow
  · right
    refine ⟨A, P, hdegreeA, hcloseA, hcloseP, ?_⟩
    rcases halternative with hterminal | hzero | hedge | hinput
    · left
      exact htransport _ hterminal
    · right
      left
      exact htransport _ hzero
    · right
      right
      left
      exact htransport _ hedge
    · right
      right
      right
      exact hinput

end

end
end PCP.BGHSV04
