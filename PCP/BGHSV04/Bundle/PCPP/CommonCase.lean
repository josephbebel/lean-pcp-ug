import PCP.BGHSV04.Bundle.PCPP.Weighted
import PCP.BGHSV04.Common.Edge.Polynomial
import PCP.BGHSV04.Common.Binary.Claim85Aggregate

/-!
# The edge case of the bundled short verifier

For the concrete circuit-value instance of the two-index construction, the edge alternative
`commonTwoIndexEdgeAlternative` (an edge constraint of some layer `i` fails although the
assignment and constraint tables of layers `i` and its successor are close to low-degree
polynomials) is restated in the form used by the bundled physical verifier of Section 8.3 of
"Robust PCPs of Proximity" (BGHSV04). The assignment and constraint tables are unchanged; the
statement records the five error events (each of probability at most `8ε`) and the two
degree-bounded univariate residual polynomials explicitly. The second theorem,
`bundledPhysicalShort_sixWayCase_of_common`, combines this with the other cases of the
two-index analysis to establish the six-way case split `bundledPhysicalShortSixWayCase` for
every assignment and constraint table.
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

set_option maxHeartbeats 20000000 in
/-- The edge alternative for the concrete circuit-value instance, in the form of the edge case of
`bundledPhysicalShortSixWayCase`: there is a layer `i` such that the two first-row constraint
tables and the assignment table of layer `i` are `8ε`-close to their polynomials, the
successor-layer assignment disagrees with its polynomial at the identity and nudge neighbours
with probability at most `8ε`, the edge rule fails somewhere, and the two residuals
(constraint polynomial minus edge rule) are univariate polynomials of degree at most
`degreeBound`. -/
theorem bundledPhysicalShort_commonEdgeAlternative_to_edgeBranch
    {n B f assignmentDegree constraintDegree degreeBound : ℕ}
    {ε : ℝ}
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (X : CircuitValueInput n)
    (assignment : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → Fin 2 → Fin 2 →
        (Fin 1 → F) → F)
    (A : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → MvPolynomial (Fin 1) F)
    (P : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → Fin (1 + 1) → Fin 2 →
        MvPolynomial (Fin 1) F)
    (hdegreeA : ∀ i, (A i).totalDegree ≤ assignmentDegree)
    (hdegreeP : ∀ i j b, (P i j b).totalDegree ≤ constraintDegree)
    (hedge : commonTwoIndexEdgeAlternative ε
      (commonTwoIndexLayerPos X) assignment constraint A P
      (commonTwoIndexEdgeTarget basis hh4 X
        ((commonTwoIndexRouteDimension_le X hB).trans hBf)
        hGateCardCommon (commonTwoIndexLayerPos X) A))
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤
        degreeBound)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max (Fintype.card
                  (Fin (RouteDimension
                    (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤
        degreeBound) :
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    ∃ (i : Fin (5 * hX)) (q₀ q₁ : Fin (5 * hX) → Polynomial F),
      relativeDistance (constraint i 0 0)
          (fun x => MvPolynomial.eval x (P i 0 0)) ≤ 8 * ε ∧
      relativeDistance (constraint i 0 1)
          (fun x => MvPolynomial.eval x (P i 0 1)) ≤ 8 * ε ∧
      relativeDistance (assignment i)
          (fun x => MvPolynomial.eval x (A i)) ≤ 8 * ε ∧
      Probability.eventProb (fun x : Fin 1 → F =>
        bundledFieldOracle assignment constraint x
            (assignmentSlot (wrappedDeBruijnLayerSuccessor hlX i)) ≠
          MvPolynomial.eval x (A (wrappedDeBruijnLayerSuccessor hlX i))) ≤ 8 * ε ∧
      Probability.eventProb (fun x : Fin 1 → F =>
        bundledFieldOracle assignment constraint
            (structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) i.1 x)
            (assignmentSlot (wrappedDeBruijnLayerSuccessor hlX i)) ≠
          MvPolynomial.eval
            (structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) i.1 x)
            (A (wrappedDeBruijnLayerSuccessor hlX i))) ≤ 8 * ε ∧
      (¬ ∀ x : Fin 1 → F,
        (MvPolynomial.eval x (P i 0 0), MvPolynomial.eval x (P i 0 1)) =
          (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4 (i, x)
            (MvPolynomial.eval x (A i))
            (MvPolynomial.eval x (A (wrappedDeBruijnLayerSuccessor hlX i)))
            (MvPolynomial.eval
              (structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) i.1 x)
              (A (wrappedDeBruijnLayerSuccessor hlX i))),
           (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) (i, x)
            (MvPolynomial.eval x (A i))
            (MvPolynomial.eval x (A (wrappedDeBruijnLayerSuccessor hlX i)))
            (MvPolynomial.eval
              (structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) i.1 x)
              (A (wrappedDeBruijnLayerSuccessor hlX i))))) ∧
      (∀ x : Fin 1 → F,
        (q₀ i).eval (x 0) =
          MvPolynomial.eval x (P i 0 0) -
            structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4 (i, x)
              (MvPolynomial.eval x (A i))
              (MvPolynomial.eval x (A (wrappedDeBruijnLayerSuccessor hlX i)))
              (MvPolynomial.eval
                (structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) i.1 x)
                (A (wrappedDeBruijnLayerSuccessor hlX i)))) ∧
      (∀ x : Fin 1 → F,
        (q₁ i).eval (x 0) =
          MvPolynomial.eval x (P i 0 1) -
            (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) (i, x)
              (MvPolynomial.eval x (A i))
              (MvPolynomial.eval x (A (wrappedDeBruijnLayerSuccessor hlX i)))
              (MvPolynomial.eval
                (structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) i.1 x)
                (A (wrappedDeBruijnLayerSuccessor hlX i)))) ∧
      (q₀ i).natDegree ≤ degreeBound ∧ (q₁ i).natDegree ≤ degreeBound := by
  classical
  dsimp
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F :=
    (constantGateType_card_le_common (n := n)).trans hGateCardCommon
  let gateNodes : ConstantGateType → F := canonicalConstantGateNodesOf hGateCard
  let rule := constantGateRule (F := F)
  let gateTable := canonicalConstantGateTable D
    (commonTwoIndexRouteDimension_ge_five X)
  let gatePolynomial : Fin (5 * hX) → MvPolynomial (Fin 1) F :=
    structuredGateInterpolants basis hXf gateNodes gateTable
  let assignmentNodes : (Fin 4 → ZMod 2) → F := fun v =>
    structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0
  let psi1 : MvPolynomial (Fin 4) F :=
    gateRuleInterpolate gateNodes assignmentNodes rule
  let edgeRule₀ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
    fun j => wrappedDeBruijnLayerSuccessor hlX j
  let neighborPolynomial : Fin (5 * hX) → Fin 1 → MvPolynomial (Fin 1) F :=
    fun j => structuredNeighborOneAtPolynomial basis hXf (Nat.succ_pos 0)
      (by omega) j.1
  let q₀ : Fin (5 * hX) → Polynomial F := fun j =>
    canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) (P j 0 0)
  let q₁ : Fin (5 * hX) → Polynomial F := fun j =>
    canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) (P j 0 1)
  let qa : Fin (5 * hX) → Polynomial F := fun j =>
    canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) (A j)
  let qb₀ : Fin (5 * hX) → Polynomial F := fun j =>
    canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) (A (nextLayer j))
  let qb₁ : Fin (5 * hX) → Polynomial F := fun j =>
    canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
      (MvPolynomial.aeval (neighborPolynomial j) (A (nextLayer j)))
  let p₀' : (Fin (5 * hX) × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.eval z.2 (P z.1 0 0)
  let p₁' : (Fin (5 * hX) × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.eval z.2 (P z.1 0 1)
  let a' : (Fin (5 * hX) × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.eval z.2 (A z.1)
  let b₀' : (Fin (5 * hX) × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.eval z.2 (A (nextLayer z.1))
  let b₁' : (Fin (5 * hX) × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.aeval (structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
      (by omega) z.1.1 z.2) (A (nextLayer z.1))
  rcases hedge with ⟨i, hP₀, hP₁, hA, hAnext, hnot⟩
  obtain ⟨hclose₀, hclose₁, hclose₂, hclose₃, hclose₄⟩ :=
    commonTwoIndex_edge_closeness_events_le basis (by omega) (by omega) hlX
      assignment constraint A P i (8 * ε) hP₀ hP₁ hA hAnext
  have hgate : ∀ j, (gatePolynomial j).totalDegree ≤
      Fintype.card (Fin hX → ZMod 2) := by
    intro j
    simpa [gatePolynomial, structuredGateInterpolants, gateNodes, gateTable, D, hX] using
      (totalDegree_structuredInterpolation_le_card basis hXf (fun w =>
        gateNodes (gateTable j (structuredBlockFlatten w))))
  have hpsi : psi1.totalDegree ≤
      (Fintype.card ConstantGateType - 1) +
        3 * (Fintype.card (Fin 4 → ZMod 2) - 1) := by
    simpa [psi1, assignmentNodes] using
      (totalDegree_gateRuleInterpolate_le gateNodes assignmentNodes rule)
  have hneighbor : ∀ j q, (neighborPolynomial j q).totalDegree ≤ 1 := by
    intro j q
    by_cases hq : q = ⟨(j.1 / hX) % 1, Nat.mod_lt _ (by omega)⟩
    · subst q
      simp only [neighborPolynomial, structuredNeighborOneAtPolynomial, ↓reduceIte]
      exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
    · simp [neighborPolynomial, structuredNeighborOneAtPolynomial, hq]
  have hneighborA : ∀ j,
      (MvPolynomial.aeval (neighborPolynomial j) (A (nextLayer j))).totalDegree ≤
        assignmentDegree := by
    intro j
    have hcomp := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
      (neighborPolynomial j) (hneighbor j) (A (nextLayer j))
    calc
      _ ≤ (A (nextLayer j)).totalDegree * 1 := hcomp
      _ ≤ assignmentDegree * 1 := Nat.mul_le_mul_right 1 (hdegreeA (nextLayer j))
      _ = assignmentDegree := by simp
  have hqa : ∀ j, (qa j).natDegree ≤ assignmentDegree := by
    intro j
    exact (canonicalLineRestriction_natDegree_le _ _ _).trans (hdegreeA j)
  have hqb₀ : ∀ j, (qb₀ j).natDegree ≤ assignmentDegree := by
    intro j
    exact (canonicalLineRestriction_natDegree_le _ _ _).trans (hdegreeA (nextLayer j))
  have hqb₁ : ∀ j, (qb₁ j).natDegree ≤ assignmentDegree := by
    intro j
    exact (canonicalLineRestriction_natDegree_le _ _ _).trans (hneighborA j)
  have hq₀ : ∀ j, (q₀ j).natDegree ≤ constraintDegree := by
    intro j
    exact (canonicalLineRestriction_natDegree_le _ _ _).trans (hdegreeP j 0 0)
  have hq₁ : ∀ j, (q₁ j).natDegree ≤ constraintDegree := by
    intro j
    exact (canonicalLineRestriction_natDegree_le _ _ _).trans (hdegreeP j 0 1)
  have hp₀ : ∀ z, p₀' z = (q₀ z.1).eval (z.2 0) := by
    intro z
    simpa [p₀', q₀] using
      (canonicalLineRestriction_one_eval (P z.1 0 0) z.2).symm
  have hp₁ : ∀ z, p₁' z = (q₁ z.1).eval (z.2 0) := by
    intro z
    simpa [p₁', q₁] using
      (canonicalLineRestriction_one_eval (P z.1 0 1) z.2).symm
  have hpa : ∀ z, a' z = (qa z.1).eval (z.2 0) := by
    intro z
    simpa [a', qa] using
      (canonicalLineRestriction_one_eval (A z.1) z.2).symm
  have hpb₀ : ∀ z, b₀' z = (qb₀ z.1).eval (z.2 0) := by
    intro z
    simpa [b₀', qb₀, nextLayer] using
      (canonicalLineRestriction_one_eval (A (nextLayer z.1)) z.2).symm
  have hpb₁ : ∀ z, b₁' z = (qb₁ z.1).eval (z.2 0) := by
    intro z
    simpa [b₁', qb₁, neighborPolynomial, nextLayer] using
      (structuredNeighborOneAt_canonicalLineRestriction_eval basis hXf
        (by omega) z.1.1 (A (nextLayer z.1)) z.2).symm
  let : Nonempty (Fin (5 * hX)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨r₀, r₁, hr₀, hr₁, hev₀, hev₁, hdeg₀all, hdeg₁all⟩ :=
    structuredEdge_residualPolynomial_natDegree_le basis hh4 psi1 gatePolynomial
      p₀' p₁' a' b₀' b₁' q₀ q₁ qa qb₀ qb₁
      (Fintype.card (Fin hX → ZMod 2)) assignmentDegree constraintDegree constraintDegree
      assignmentDegree assignmentDegree
      ((Fintype.card ConstantGateType - 1) +
        3 * (Fintype.card (Fin 4 → ZMod 2) - 1))
      hp₀ hp₁ hpa hpb₀ hpb₁ hgate hqa hq₀ hq₁ hqb₀ hqb₁ hpsi
  have hedgeRule₁ : structuredEdgeRule₁ psi1 gatePolynomial =
      commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon := by
    rfl
  have hpoly₀ : ∀ x : Fin 1 → F,
      (r₀ i).eval (x 0) =
        p₀' (i, x) - edgeRule₀ (i, x)
          (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)) := by
    intro x
    simpa [edgeRule₀] using hev₀ (i, x)
  have hpoly₁ : ∀ x : Fin 1 → F,
      (r₁ i).eval (x 0) =
        p₁' (i, x) - edgeRule₁ (i, x)
          (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)) := by
    intro x
    simpa [edgeRule₁, hedgeRule₁] using hev₁ (i, x)
  have hnotCode : ¬ ∀ x : Fin 1 → F,
      (p₀' (i, x), p₁' (i, x)) =
        (edgeRule₀ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)),
         edgeRule₁ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x))) := by
    intro hcode
    apply hnot
    intro x
    rw [commonTwoIndexEdgeTarget_eq_structuredRules basis hh4 X hXf
      hGateCardCommon hlX A i x]
    simpa only [p₀', p₁', a', b₀', b₁', edgeRule₀, edgeRule₁,
      nextLayer] using hcode x
  have hresDegree₀' :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤
        degreeBound := by
    simpa [D, hX] using hresDegree₀
  have hresDegree₁' :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max (Fintype.card (Fin hX → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤
        degreeBound := by
    simpa [D, hX] using hresDegree₁
  have hdeg₀ : (r₀ i).natDegree ≤ degreeBound :=
    (hdeg₀all i).trans hresDegree₀'
  have hdeg₁ : (r₁ i).natDegree ≤ degreeBound :=
    (hdeg₁all i).trans hresDegree₁'
  refine ⟨i, r₀, r₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hP₀
  · exact hP₁
  · exact hA
  · simpa [bundledFieldOracle, assignmentSlot, nextLayer] using hclose₃
  · simpa [bundledFieldOracle, assignmentSlot, nextLayer] using hclose₄
  · simpa [p₀', p₁', a', b₀', b₁', edgeRule₀, edgeRule₁, nextLayer,
      hedgeRule₁] using hnotCode
  · simpa [p₀', a', b₀', b₁', edgeRule₀, nextLayer] using hpoly₀
  · simpa [p₁', a', b₀', b₁', edgeRule₁, nextLayer, hedgeRule₁] using hpoly₁
  · exact ⟨hdeg₀, hdeg₁⟩

set_option maxHeartbeats 30000000 in
/-- For the concrete circuit-value instance `X`, with the field large enough and the
small-bias, sampling and degree parameters as in the hypotheses, every assignment and constraint
table of the bundled short verifier satisfies the six-way case split
`bundledPhysicalShortSixWayCase`: a table is far from low degree, a terminal, zero-propagation or
edge constraint fails, or the input repair alternative of Claim 8.5 holds. The hypothesis
`hfar`, that the implicit input `W` is `inputFarDelta`-far from the circuit-value language,
excludes the case in which every table is close to a low-degree polynomial and no constraint fails
(`commonTwoIndex_correctedTables_allGood_input_impossible`). -/
theorem bundledPhysicalShort_sixWayCase_of_common
    {n B f bundleBits assignmentDegree constraintDegree repairDegree : ℕ}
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
        constraintDegree) :
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    ∀ (assignment : Fin (5 * hX) → (Fin 1 → F) → F)
      (constraint : Fin (5 * hX) → Fin 2 → Fin 2 → (Fin 1 → F) → F),
      bundledPhysicalShortSixWayCase
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (bundleBits := bundleBits) (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := repairDegree)
        basis hh4 hlX
        (commonTwoIndexInputPoint basis hBf hB X)
        (structuredHNodes basis hXf) direction pivot
        (fun j => wrappedDeBruijnLayerSuccessor hlX j)
        (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
        (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
        (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon)
        assignment constraint
        (fun x => bundledPhysicalFieldOracle 1 assignment constraint x) z := by
  classical
  dsimp
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := (commonTwoIndexRouteDimension_le X hB).trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F :=
    structuredHNodes basis hXf
  let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
    fun j => wrappedDeBruijnLayerSuccessor hlX j
  let edgeFlag : Fin (5 * hX) → Fin 2 :=
    bundledPhysicalEdgeLineFlag hX nextLayer
  let edgeNudge : Fin (5 * hX) → F :=
    bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega)
  let edgeRule₀ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  have hdirY : ∀ y : Y, direction y ≠ 0 :=
    commonTwoIndex_direction_ne_zero_of_pivot direction pivot hdir
  intro assignment constraint
  have hsplit := lowDegreeAlternative_or_correctedTables
    (l := 5 * hX) (m := 1) (dA := assignmentDegree) (dP := constraintDegree)
    assignment constraint (ε := ε)
  rcases hsplit with hAfar | hPfar | htables
  · refine Or.inl ⟨(fun _ => 0), (fun _ _ _ => 0), ?_, Or.inl (Or.inl hAfar)⟩
    intro i j b
    simp
  · refine Or.inl ⟨(fun _ => 0), (fun _ _ _ => 0), ?_, Or.inl (Or.inr hPfar)⟩
    intro i j b
    simp
  · rcases htables with ⟨A, P, hdegreeA, hcloseA, hcloseP⟩
    have hdegreeP : ∀ i j b, (P i j b).totalDegree ≤ constraintDegree := by
      intro i j b
      exact (hcloseP i j b).1
    by_cases hterminal : commonTwoIndexTerminalAlternative ε constraint P
    · exact Or.inl ⟨A, P, hdegreeP, Or.inr (Or.inl hterminal)⟩
    by_cases hzero : commonTwoIndexZeroAlternative basis hXf ε constraint P
    · exact Or.inl ⟨A, P, hdegreeP, Or.inr (Or.inr (Or.inl hzero))⟩
    by_cases hedge : commonTwoIndexEdgeAlternative ε hlX assignment constraint A P
        (commonTwoIndexEdgeTarget basis hh4 X hXf hGateCardCommon hlX A)
    · have hedge' := bundledPhysicalShort_commonEdgeAlternative_to_edgeBranch
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := constraintDegree) basis hh4 hBf hB hGateCardCommon X assignment constraint
        A P hdegreeA hdegreeP hedge hresDegree₀ hresDegree₁
      exact Or.inl ⟨A, P, hdegreeP, Or.inr (Or.inr (Or.inr (by
        simpa [inputPoint, nodes, nextLayer, edgeFlag, edgeNudge, edgeRule₀, edgeRule₁,
          edgeIdentityNeighbor, edgeNudgeNeighbor,
          structuredNeighborOneAt_eq_edgeNudgeNeighbor, D, hX, hXle, hXf, hlX] using hedge')))⟩
    have hinput : commonTwoIndexInputFar basis hh4 X hXf W inputFarDelta hlX A := by
      by_contra hnot
      have hinput' : ¬ inputFarDelta ≤ relativeDistance W (fun i : Fin n =>
          if zmodTwoToBool
              (basis.repr
                (MvPolynomial.aeval
                  (fun q => structuredBinaryBlockNode basis hXf
                    (twoIndexInputGrid D (commonTwoIndexOneInputNodePerVar X) i q))
                  (A ⟨0, hlX⟩))
                ⟨2, lt_of_lt_of_le (by decide) hh4⟩)
          then 1 else 0) := by
        simpa [commonTwoIndexInputFar, D, hX, hXf, hlX] using hnot
      have hinputLt : relativeDistance W (fun i : Fin n =>
          if zmodTwoToBool
              (basis.repr
                (MvPolynomial.aeval
                  (fun q => structuredBinaryBlockNode basis hXf
                    (twoIndexInputGrid D (commonTwoIndexOneInputNodePerVar X) i q))
                  (A ⟨0, hlX⟩))
                ⟨2, lt_of_lt_of_le (by decide) hh4⟩)
          then 1 else 0) < inputFarDelta := lt_of_not_ge hinput'
      have hnotIdentity : ¬ ∃ i b,
          relativeDistance (constraint i (Fin.last 1) b)
              (fun x => MvPolynomial.eval x (P i (Fin.last 1) b)) ≤ 8 * ε ∧
            ∃ x, MvPolynomial.eval x (P i (Fin.last 1) b) ≠ 0 := by
        simpa [commonTwoIndexTerminalAlternative] using hterminal
      have hnotZero : ¬ ∃ i j b,
          relativeDistance (constraint i j.succ b)
              (fun x => MvPolynomial.eval x (P i j.succ b)) ≤ 8 * ε ∧
            relativeDistance (constraint i j.castSucc b)
              (fun x => MvPolynomial.eval x (P i j.castSucc b)) ≤ 8 * ε ∧
            ¬ zeroPropagationEquation (structuredHNodes basis hXf) j
              (fun x => MvPolynomial.eval x (P i j.castSucc b))
              (fun x => MvPolynomial.eval x (P i j.succ b)) := by
        simpa [commonTwoIndexZeroAlternative] using hzero
      have hnotEdge : ¬ ∃ i,
          relativeDistance (constraint i 0 0)
              (fun x => MvPolynomial.eval x (P i 0 0)) ≤ 8 * ε ∧
            relativeDistance (constraint i 0 1)
              (fun x => MvPolynomial.eval x (P i 0 1)) ≤ 8 * ε ∧
            relativeDistance (assignment i)
              (fun x => MvPolynomial.eval x (A i)) ≤ 8 * ε ∧
            relativeDistance (assignment (wrappedDeBruijnLayerSuccessor hlX i))
              (fun x => MvPolynomial.eval x
                (A (wrappedDeBruijnLayerSuccessor hlX i))) ≤ 8 * ε ∧
            ¬ ∀ x,
              (MvPolynomial.eval x (P i 0 0), MvPolynomial.eval x (P i 0 1)) =
                structuredASConstraintValue basis hh4 hXf (by decide)
                  (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2)
                  hlX
                  (commonTwoIndexGateRulePolynomial basis hh4 hGateCardCommon)
                  (commonTwoIndexGateInterpolants basis X hXf hGateCardCommon)
                  (fun j => A j) i x := by
        simpa only [commonTwoIndexEdgeAlternative, commonTwoIndexEdgeTarget] using hedge
      have hfalse := commonTwoIndex_correctedTables_allGood_input_impossible
        (F := F) (Y := Y) (n := n) (f := f) (ε := ε)
        basis hh4 hBf hB hGateCardCommon X W inputFarDelta hn hfar
        assignment constraint A P hcloseA
        (fun i j b => (hcloseP i j b).2)
        hnotIdentity hnotZero hnotEdge hinputLt
      exact hfalse.elim
    refine Or.inr ?_
    let actual : Fin n → Fin 2 := fun i => eccBoolToFinTwo (binaryExtractInput z i)
    let correctedWord : Fin n → Fin 2 :=
      commonTwoIndexCorrectedInputWord basis hh4 X hXf A
    let inputEvent : (Fin 1 → F) → Prop := inputLocationEvent inputPoint
    let mismatchEvent : (Fin 1 → F) → Prop :=
      commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A
    have hactual : actual = W := by
      funext i
      exact hinputZ i
    have hmismatch : mismatchEvent =
        inputMismatchEvent inputPoint actual correctedWord := by
      funext x
      dsimp [mismatchEvent, commonTwoIndexInputMismatchEvent, inputMismatchEvent,
        actual, correctedWord, inputPoint, D, hX, hXf]
      simp [hinputZ]
    have hinputFar' : inputFarDelta ≤ relativeDistance actual correctedWord := by
      change inputFarDelta ≤ relativeDistance W correctedWord at hinput
      simpa [actual, hactual, correctedWord] using hinput
    have hinputHalf : Probability.eventProb inputEvent ≤ (1 / 2 : ℝ) := by
      rw [eventProb_inputLocationEvent_eq_card_ratio inputPoint
        (commonTwoIndexInputPoint_injective basis hBf hB X)]
      simp only [Fintype.card_fin, Fintype.card_fun, pow_one]
      have hfield : 0 < Fintype.card F := by
        exact Nat.zero_lt_of_lt (by omega : 0 < Fintype.card F)
      have htwo : 2 * n ≤ Fintype.card F := by omega
      have htwo' : (2 * n : ℝ) ≤ Fintype.card F := by exact_mod_cast htwo
      have hfield' : (0 : ℝ) < Fintype.card F := by exact_mod_cast hfield
      apply (div_le_iff₀ hfield').2
      nlinarith
    let good : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot → Prop := fun r =>
      commonTwoIndexClaim85GoodLine
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot r.lowLine
    have hdegreeA0 : (A ⟨0, hlX⟩).totalDegree ≤ repairDegree := by
      exact (hdegreeA ⟨0, hlX⟩).trans hassignRepair
    have hcloseA0 : relativeDistance (assignment ⟨0, hlX⟩)
        (fun x => MvPolynomial.eval x (A ⟨0, hlX⟩)) < 8 * ε :=
      hcloseA ⟨0, hlX⟩
    have hrepairGood : 1 - samplingDelta / 3 ≤
        Probability.eventProb (fun s : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          commonTwoIndexClaim85GoodLine
            (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
            (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot s) := by
      have hrepairNonzero := commonTwoIndex_claim85_repair_event_with_mismatch_density
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (lambda := lambda) basis hh4 hBf hB hn X W A assignment direction hdirY hsmall
        hlambda hsamplingDelta hdegreeA0 hcloseA0 hinput hε hinput_lt hinput_le_one
        hdegree_param hcardRepair hparam hproof_param
      exact commonTwoIndex_claim85_good_line_probability_of_pivot
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot hdirY
        hrepairNonzero
    have hgood : 1 - samplingDelta / 3 ≤ Probability.eventProb good := by
      change 1 - samplingDelta / 3 ≤
        Probability.eventProb (fun r : AlgebraicTestRandom F Y (5 * hX) 0
            (Fintype.card (Fin hX → ZMod 2)) pivot =>
          commonTwoIndexClaim85GoodLine
            (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
            (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot r.lowLine)
      rw [algebraicTestRandom_eventProb_lowLine_eq hlX pivot]
      exact hrepairGood
    have hglobal : inputFarDelta * Probability.eventProb inputEvent ≤
        Probability.eventProb mismatchEvent := by
      simpa [inputEvent, mismatchEvent] using
        (commonTwoIndexInputFar_globalMismatchDensity basis hBf hB hh4 X W inputFarDelta A hinput)
    have hgoodDensity : ∀ r, good r →
        (inputFarDelta - samplingDelta / 648) * Probability.eventProb inputEvent ≤
          finiteFieldLineEventDensity
            (inputMismatchEvent inputPoint actual correctedWord) direction
            (r.lowLine.1, r.lowLine.2.1) := by
      intro r hr
      change commonTwoIndexClaim85GoodLine
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot r.lowLine at hr
      have hbad := le_of_not_gt hr.2
      have hbound : (inputFarDelta - samplingDelta / 648) *
          Probability.eventProb inputEvent ≤
            finiteFieldLineEventDensity mismatchEvent direction
              (r.lowLine.1, r.lowLine.2.1) := by
        nlinarith [hglobal, hbad]
      rw [← hmismatch]
      exact hbound
    let p₀ : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot → Polynomial F := fun r =>
      canonicalLineRestriction r.lowLine.2.1 (direction r.lowLine.1) (A ⟨0, hlX⟩)
    have hcorrected : ∀ r, good r →
        ∀ i : proximityInputSlot direction pivot r.lowLine inputPoint, ∀ t : F,
          inputPoint i.1 = canonicalLinePoint direction pivot r.lowLine t →
            correctedWord i.1 =
              if zmodTwoToBool (basis.repr ((p₀ r).eval t) ⟨2, by omega⟩)
              then 1 else 0 := by
      intro r hr i t hit
      have hline := commonTwoIndexCorrectedInputWord_eq_canonicalLineRestriction_on_inputSlot
        basis hh4 hBf hB X direction pivot r.lowLine A i t hit
      simpa [p₀, actual, correctedWord, inputPoint, D, hX, hXf, hlX] using hline
    have hpoint : ∀ (s : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) (t : F),
        canonicalLinePoint direction pivot s t =
          s.2.1 + subfieldLineMap (K := F) (F := F) 1 (direction s.1) t := by
      intro s t
      ext i
      simp [canonicalLinePoint, subfieldLineMap, Pi.smul_apply, Algebra.algebraMap_self]
    have hzeroIndex :
        (⟨0, commonTwoIndexLayerPos X⟩ : Fin (5 * hX)) = ⟨0, hlX⟩ := by
      apply Fin.ext
      rfl
    have hrepair : ∀ r, good r → claim85LocalRepairEvent
        (fun _ t => bundledPhysicalFieldOracle 1 assignment constraint
          (canonicalLinePoint direction pivot r.lowLine t) (assignmentSlot ⟨0, hlX⟩))
        (fun _ => p₀ r)
        (fun s => claim85InputRepairDistance
          (fun s => finiteFieldLineEventDensity inputEvent direction (s.1, s.2.1))
          (fun s => finiteFieldLineEventDensity
            (inputMismatchEvent inputPoint actual correctedWord) direction
              (s.1, s.2.1)) s)
        repairDegree (inputFarDelta - samplingDelta / 324) r.lowLine := by
      intro r hr
      rw [← hmismatch]
      have hline := hr
      change commonTwoIndexClaim85GoodLine
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot r.lowLine at hline
      have hrepairLine := hline.1
      change claim85LocalRepairEvent _ _ _ _ _ _ at hrepairLine
      unfold claim85LocalRepairEvent at hrepairLine ⊢
      simpa [bundledPhysicalFieldOracle, assignmentSlot, rightCyclicShiftIterate,
        rightCyclicShift, p₀, inputEvent, inputPoint, actual, correctedWord, hpoint,
        mismatchEvent, D, hX, hXf, hlX, hzeroIndex] using hrepairLine
    exact ⟨correctedWord, hinputFar', hinputHalf, good, hgood, hgoodDensity, p₀,
      hcorrected, hrepair⟩

end

end
end PCP.BGHSV04
