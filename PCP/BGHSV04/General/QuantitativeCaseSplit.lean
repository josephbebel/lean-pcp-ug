import PCP.BGHSV04.General.CaseSplit
import PCP.BGHSV04.General.LowDegree.Relabel
import PCP.BGHSV04.General.Identity.Alternative
import PCP.BGHSV04.General.Zero.Alternative
import PCP.BGHSV04.General.Edge.Alternative
import PCP.BGHSV04.Fanout.PaddedInstance

/-!
# Quantitative general-dimensional Lemma 8.8 case split

This file proves the five-way case split of Lemma 8.8 at general ambient dimension, measured on the
full bundled physical query set of the general-`m` verifier (the positions
`bundledPhysicalGeneralQuerySlot F h` it reads on each random string).  Either the expected distance
of the oracle's local view to the local accepting code is large because the Low-Degree test fails,
or the oracle's assignment and constraint tables are close to low-degree polynomials and one of the
remaining three tests contributes a large expected distance, or the decoded input table is far from
the given implicit input.  The Low-Degree case uses the single global cyclic relabeling between the
Edge-Consistency table convention and the raw Equation (5) tables
(`exists_bundledPhysicalGeneralLowDegree_edgeRelabel_fieldDistance_avg_ge_constant`); the other
three cases use the per-test bounds of `PCP.BGHSV04.General.Edge.Alternative`,
`PCP.BGHSV04.General.Identity.Alternative` and `PCP.BGHSV04.General.Zero.Alternative`.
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


set_option maxHeartbeats 24000000 in
/-- **Lemma 8.8's quantitative field-level disjunction at general ambient dimension.**

There is `α > 0` such that, for every padded Circuit Value instance `X` whose implicit input `W` is
`δ`-far from the language, every small-bias direction family, every oracle, and degree parameters
satisfying the stated side conditions, the quantity `fieldMass` (the number of physical query
positions times the average, over random strings, of the distance of the oracle's view to the
local accepting code) satisfies one of:

* `|F| · (ε / 2^28) ≤ fieldMass` (the Low-Degree case); or
* there are polynomials `A i` of total degree `≤ (n+1)·dA` and `P i j b` of total degree
  `≤ (n+1)·dP` within relative distance `< 8ε` of the oracle's assignment and constraint tables,
  and then `fieldMass` is at least `|F|·(1 - 9ε)` (Identity test, terminal stage),
  `|Fin 2 × F|·((1 - 19ε)/2)` (Zero-Propagation test) or `|F|·((1 - 41ε)/5)` (Edge-Consistency
  test), or the input table decoded from `A` is `δ`-far from `W` (`blockedGeneralInputFar`). -/
theorem exists_blockedGeneral_fieldDistance_quantitative_constant :
    ∃ α : ℝ, 0 < α ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n h dA dP gateDegree psiDegree degreeBound : ℕ)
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
            (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1)),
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
        let fieldMass : ℝ :=
          (Fintype.card (bundledPhysicalGeneralQuerySlot F nodeCount) : ℝ) *
            Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
              distanceToCode
                (bundledPhysicalGeneralFieldAcceptingCode pivot h dA dP nodes nextLayer
                  edgeFlag edgeNudge (structuredEdgeRule₀ basis hh4)
                  (structuredEdgeRule₁ psi1 gatePolynomial) R.1)
                (fun q => oracle
                  (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 q)))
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
        ((Fintype.card F : ℝ) * (ε / 2 ^ 28) ≤ fieldMass ∨
          ∃ A : Fin l → MvPolynomial (Fin (n + 1)) F,
            ∃ P : Fin l → Fin (n + 2) → Fin 2 → MvPolynomial (Fin (n + 1)) F,
              (∀ i, (A i).totalDegree ≤ (n + 1) * dA) ∧
              (∀ i, relativeDistance (generalEdgeAssignmentOfOracle h oracle i)
                (fun x => MvPolynomial.eval x (A i)) < 8 * ε) ∧
              (∀ i j b, (P i j b).totalDegree ≤ (n + 1) * dP ∧
                relativeDistance (generalEdgeConstraintOfOracle h oracle i j b)
                  (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε) ∧
              ((Fintype.card F : ℝ) * (1 - 9 * ε) ≤ fieldMass ∨
                (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2) ≤ fieldMass ∨
                (Fintype.card F : ℝ) * ((1 - 41 * ε) / 5) ≤ fieldMass ∨
                blockedGeneralInputFar basis hh4 hhf X hmh W δ A)) := by
  obtain ⟨α, hα, hlowDegree⟩ :=
    exists_bundledPhysicalGeneralLowDegree_edgeRelabel_fieldDistance_avg_ge_constant
  refine ⟨α, hα, ?_⟩
  intro F _ _ _ _ Y _ _ inputN f n h dA dP gateDegree psiDegree degreeBound
    lambda ε δ basis hh4 hhf hhh padCount _ X hmh hGateCard W direction pivot oracle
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
  have hsplit := blockedGeneral_tables_lowDegree_or_fourWay
    (m := n + 1) (h := h) (assignmentDegree := (n + 1) * dA)
    (constraintDegree := (n + 1) * dP) (ε := ε) basis hh4 hhf (Nat.succ_pos n) hhh
    X hmh hGateCard W δ hn hfar (generalEdgeAssignmentOfOracle h oracle)
    (generalEdgeConstraintOfOracle h oracle)
  rcases hsplit with hA | hP | htables
  · left
    have hscale : (2 ^ 32 * (ε / 2 ^ 29) : ℝ) = 8 * ε := by ring
    have hbranch :
        (∃ i : Fin l,
          (2 ^ 32 * (ε / 2 ^ 29) : ℝ) ≤
            distanceToCode
              {v : (Fin (n + 1) → F) → F |
                ∃ Q : MvPolynomial (Fin (n + 1)) F,
                  Q.totalDegree ≤ (n + 1) * dA ∧
                    v = fun x => MvPolynomial.eval x Q}
              (generalEdgeAssignmentOfOracle h oracle i)) ∨
        (∃ (i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
          (2 ^ 32 * (ε / 2 ^ 29) : ℝ) ≤
            distanceToCode
              {v : (Fin (n + 1) → F) → F |
                ∃ Q : MvPolynomial (Fin (n + 1)) F,
                  Q.totalDegree ≤ (n + 1) * dP ∧
                    v = fun x => MvPolynomial.eval x Q}
              (generalEdgeConstraintOfOracle h oracle i j b)) := by
      left
      simpa only [hscale] using hA
    have hεsmall : 0 < ε / 2 ^ 29 := by positivity
    have hεalpha : 2 * (ε / 2 ^ 29) ≤ α := by
      convert hεα using 1; ring
    have hlow := hlowDegree F Y l n nodeCount h dA dP lambda (ε / 2 ^ 29)
      direction pivot nodes nextLayer edgeFlag edgeNudge (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁ psi1 gatePolynomial) oracle hl hdir hdA hdP hdim hlambda0 hbias
      hlambda hcardY hεsmall hεalpha hbranch
    have hendpoint : 2 * (ε / 2 ^ 29) = ε / 2 ^ 28 := by ring
    rw [hendpoint] at hlow
    simpa [fieldMass, l, nodeCount, nodes, nextLayer, edgeFlag, edgeNudge, psi1,
      gatePolynomial] using hlow
  · left
    have hscale : (2 ^ 32 * (ε / 2 ^ 29) : ℝ) = 8 * ε := by ring
    have hbranch :
        (∃ i : Fin l,
          (2 ^ 32 * (ε / 2 ^ 29) : ℝ) ≤
            distanceToCode
              {v : (Fin (n + 1) → F) → F |
                ∃ Q : MvPolynomial (Fin (n + 1)) F,
                  Q.totalDegree ≤ (n + 1) * dA ∧
                    v = fun x => MvPolynomial.eval x Q}
              (generalEdgeAssignmentOfOracle h oracle i)) ∨
        (∃ (i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
          (2 ^ 32 * (ε / 2 ^ 29) : ℝ) ≤
            distanceToCode
              {v : (Fin (n + 1) → F) → F |
                ∃ Q : MvPolynomial (Fin (n + 1)) F,
                  Q.totalDegree ≤ (n + 1) * dP ∧
                    v = fun x => MvPolynomial.eval x Q}
              (generalEdgeConstraintOfOracle h oracle i j b)) := by
      right
      simpa only [hscale] using hP
    have hεsmall : 0 < ε / 2 ^ 29 := by positivity
    have hεalpha : 2 * (ε / 2 ^ 29) ≤ α := by
      convert hεα using 1; ring
    have hlow := hlowDegree F Y l n nodeCount h dA dP lambda (ε / 2 ^ 29)
      direction pivot nodes nextLayer edgeFlag edgeNudge (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁ psi1 gatePolynomial) oracle hl hdir hdA hdP hdim hlambda0 hbias
      hlambda hcardY hεsmall hεalpha hbranch
    have hendpoint : 2 * (ε / 2 ^ 29) = ε / 2 ^ 28 := by ring
    rw [hendpoint] at hlow
    simpa [fieldMass, l, nodeCount, nodes, nextLayer, edgeFlag, edgeNudge, psi1,
      gatePolynomial] using hlow
  · rcases htables with ⟨A, P, hdegreeA, hcloseA, hcloseP, halternative⟩
    right
    refine ⟨A, P, hdegreeA, hcloseA, hcloseP, ?_⟩
    have hrootTerminal : (((n + 1) * dP : ℕ) : ℝ) /
        (Fintype.card F : ℝ) ≤ ε := by
      calc
        (((n + 1) * dP : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
            (((n + 1) * dP + nodeCount : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
              apply div_le_div_of_nonneg_right
              · exact_mod_cast Nat.le_add_right ((n + 1) * dP) nodeCount
              · positivity
        _ ≤ ε := hrootZero
    have hlineDegree : dP ≤ (n + 1) * dP :=
      Nat.le_mul_of_pos_left dP (Nat.succ_pos n)
    rcases halternative with hterminal | hzero | hedge | hinput
    · left
      simpa [fieldMass, l, hl, nodeCount, nodes, nextLayer, edgeFlag, edgeNudge, psi1,
        gatePolynomial] using
        (generalTerminalAlternative_physicalFieldDistance_lower
          (assignmentDegree := dA) (constraintDegree := dP)
          (correctedConstraintDegree := (n + 1) * dP) hl direction pivot nodes nextLayer
          edgeFlag edgeNudge (structuredEdgeRule₀ basis hh4)
          (structuredEdgeRule₁ psi1 gatePolynomial) oracle P
          (fun i j b => hcloseP i j b |>.1) hterminal hrootTerminal)
    · right
      left
      simpa [fieldMass, l, hl, nodeCount, nodes, nextLayer, edgeFlag, edgeNudge, psi1,
        gatePolynomial] using
        (generalZeroAlternative_physicalFieldDistance_lower basis hhf hl direction pivot
          nextLayer edgeFlag edgeNudge (structuredEdgeRule₀ basis hh4)
          (structuredEdgeRule₁ psi1 gatePolynomial) oracle P
          (fun i j b => hcloseP i j b |>.1) hlineDegree hzero hrootZero)
    · right
      right
      left
      have hc : 0 < 5 * (n + 1) := by omega
      have hlc : l = h * (5 * (n + 1)) := by
        change 5 * RouteDimension (padTranslatedCircuitOf X padCount) =
          h * (5 * (n + 1))
        calc
          5 * RouteDimension (padTranslatedCircuitOf X padCount) =
              5 * ((n + 1) * h) := congrArg (5 * ·) hmh.symm
          _ = h * (5 * (n + 1)) := by ring
      have hcm : (5 * (n + 1)) % (n + 1) = 0 := by simp
      have htarget :
          blockedGeneralEdgeTarget basis hh4 hhf (Nat.succ_pos n) hhh X hmh hGateCard A =
            (fun j x => structuredASConstraintValue basis hh4 hhf (Nat.succ_pos n) hhh hl
              psi1 gatePolynomial A j x) := by
        rfl
      have hedge' : generalEdgeAlternative ε hl
          (generalEdgeAssignmentOfOracle h oracle)
          (generalEdgeConstraintOfOracle h oracle) A P
          (fun j x => structuredASConstraintValue basis hh4 hhf (Nat.succ_pos n) hhh hl
            psi1 gatePolynomial A j x) := by
        rw [← htarget]
        exact hedge
      simpa [fieldMass, l, hl, nodeCount, nodes, nextLayer, edgeFlag, edgeNudge, psi1,
        gatePolynomial] using
        (structuredGeneralEdgeAlternative_physicalFieldDistance_lower basis hh4 hhf hhh hl hc
          hlc hcm psi1 gatePolynomial direction pivot nodes oracle A P hdegreeA
          (fun i j b => hcloseP i j b |>.1) hgate hpsi hedge' hresDegree₀ hresDegree₁
          hrootEdge)
    · right
      right
      right
      exact hinput

end

end
end PCP.BGHSV04
