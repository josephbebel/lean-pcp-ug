import PCP.BGHSV05.PhysicalCircuit.BinaryPresentation
import PCP.BGHSV05.PhysicalCircuit.CostAccounting
import PCP.BGHSV05.MainConstruct.SymbolRelabel
import PCP.BGHSV04.General.TiledDummyFree.Selection
import PCP.BGHSV04.General.TiledDummyFree.BalancedUniform

/-!
# The Main Construct verifier with a polylogarithmic decision circuit

This file combines three ingredients of the Main Construct (Theorem 3.1 of Ben-Sasson, Goldreich,
Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*) in
the form the proofs of *Short PCPs Verifiable in Polylogarithmic Time* use: the query identity of
the binary verifier, the re-encoding of its proof symbols with the field-basis alphabet, and the
Boolean circuit deciding its local predicate (the modules `PCP.BGHSV05.PhysicalCircuit.*`).

The main result, `exists_generalBaseTiledMainConstructExpectedRobust_structuredPresented_selection`,
gives for all admissible `n`, `m`, `δ`, `γ` a robust PCPP verifier for Circuit Value with the
proof length, randomness and query bounds of the Main Construct, whose local predicate is decided
by a circuit of size at most `decisionBudget cIn` of the query count.
-/

namespace PCP.BGHSV05

section

open PCP.BGHSV04
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-- The field-size condition `100 · generalWindowRootNumerator m h ≤ |F|` implies the three
interpolation margins `100 · (d + 1) ≤ |F|` for the assignment degree, the constraint degree and
the degree bound used by the decision circuit, and `2 ^ h ≤ |F|`, so that `F` contains the binary
subspace used for the line nodes. -/
theorem generalWindow_physicalMargins_of_card_ge
    {F : Type} [Fintype F] {m h : ℕ} (hm : 0 < m)
    (hcard : 100 * generalWindowRootNumerator m h ≤ Fintype.card F) :
    100 * (generalWindowAssignmentDegree m h + 1) ≤ Fintype.card F ∧
      100 * (generalWindowConstraintDegree m h + 1) ≤ Fintype.card F ∧
      100 * (generalWindowDegreeBound m h + 1) ≤ Fintype.card F ∧
      2 ^ h ≤ Fintype.card F := by
  have hAssignment :
      generalWindowAssignmentDegree m h + 1 ≤ generalWindowRootNumerator m h := by
    have hcoef : m ≤ 118 * m * (m + 1) := by
      calc
        m = 1 * m := by omega
        _ ≤ (118 * (m + 1)) * m := Nat.mul_le_mul_right m (by omega)
        _ = 118 * m * (m + 1) := by ring
    calc
      generalWindowAssignmentDegree m h + 1
          ≤ 118 * m * (m + 1) * 2 ^ h + 2 ^ h := by
            unfold generalWindowAssignmentDegree
            exact Nat.add_le_add
              (Nat.mul_le_mul_right (2 ^ h) hcoef) Nat.one_le_two_pow
      _ = generalWindowRootNumerator m h := by
        unfold generalWindowRootNumerator
        ring
  have hConstraint :
      generalWindowConstraintDegree m h + 1 ≤ generalWindowRootNumerator m h := by
    have hcoef : 118 * (m + 1) ≤ 118 * m * (m + 1) := by
      calc
        118 * (m + 1) = 1 * (118 * (m + 1)) := by ring
        _ ≤ m * (118 * (m + 1)) := Nat.mul_le_mul_right _ hm
        _ = 118 * m * (m + 1) := by ring
    calc
      generalWindowConstraintDegree m h + 1
          ≤ 118 * m * (m + 1) * 2 ^ h + 2 ^ h := by
            unfold generalWindowConstraintDegree
            exact Nat.add_le_add
              (Nat.mul_le_mul_right (2 ^ h) hcoef) Nat.one_le_two_pow
      _ = generalWindowRootNumerator m h := by
        unfold generalWindowRootNumerator
        ring
  have hNodes : 2 ^ h ≤ generalWindowRootNumerator m h := by
    calc
      2 ^ h = 1 * 2 ^ h := by ring
      _ ≤ (118 * m * (m + 1) + 1) * 2 ^ h :=
        Nat.mul_le_mul_right _ (Nat.le_add_left 1 _)
      _ = generalWindowRootNumerator m h := by rfl
  refine ⟨(Nat.mul_le_mul_left 100 hAssignment).trans hcard,
    (Nat.mul_le_mul_left 100 hConstraint).trans hcard,
    (Nat.mul_le_mul_left 100 (generalWindowDegreeBound_succ_le m h)).trans hcard, ?_⟩
  exact hNodes.trans ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 100)).trans hcard)

/-- Re-encoding a balanced tiled binary verifier with the structured field-basis alphabet.  If
`Vbinary` has the query verifier `binaryProofQueryVerifier (symbolQueryLift …)`, has a nonempty
set of accepting answers at every random tape, and has robust soundness `rho ≥ 0`, then the
re-encoded verifier `Vstructured` has robust soundness `spielmanRobustFactorLowerBound * rho`,
still has accepting answers at every random tape, and its local predicate is decided by a Boolean
circuit with at most `max queryCount (3 + 7 * gateCost)` gates, where `gateCost` is
`structuredPhysicalFullBinaryLocalCircuitCost`. -/
theorem binaryPCPPVerifier_reencodedProofSymbols_structuredPhysicalPresentedTiled
    (w L : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {K f l n h assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K) (hL : 0 < L)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (hA : 0 < Fintype.card (proofOracleSlot l (n + 1)) * f)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (hAssignmentMargin : 100 * (assignmentDegree + 1) ≤ Fintype.card F)
    (hConstraintMargin : 100 * (constraintDegree + 1) ≤ Fintype.card F)
    (hProximityMargin : 100 * (degreeBound + 1) ≤ Fintype.card F)
    (hh : h ≤ Fintype.card F)
    (hdir : ∀ R : GeneralTestRandom F Y l n h pivot,
      direction R.1.lowLine.fst (pivot R.1.lowLine.fst) ≠ 0)
    {Lang : BinaryPairLanguage Unit K} {delta soundness rho : ℝ}
    (Vbinary : PCPPVerifier Unit K
      (binaryProofLength (Fintype.card (proofOracleSlot l (n + 1)) * f)
        (bundledProofLength F (n + 1))) 1
      (binaryQueryCount (Fintype.card (proofOracleSlot l (n + 1)) * f)
        (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L))
      (GeneralTestRandom F Y l n h pivot)
      (fun x y => Lang x (fun i => eccFinTwoToBool (y i))) delta soundness)
    (hquery : Vbinary.toQueryVerifier =
      binaryProofQueryVerifier
        (symbolQueryLift
          (bundledPhysicalGeneralFullBalancedQueryVerifierTiled w L
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl hK inputPoint
            (bundleBasisSymbol_card (proofOracleSlot l (n + 1)) basis).le hbits shiftHeight
            nodes direction pivot nextLayer edgeFlag edgeNudge
            (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
            assignment constraint)
          hbits)
        hA)
    (hlocal : ∀ (x : Unit) (R : GeneralTestRandom F Y l n h pivot), Set.Nonempty
      {answers : Fin (binaryQueryCount
          (Fintype.card (proofOracleSlot l (n + 1)) * f)
          (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L)) →
          Fin (2 ^ 1) |
        Vbinary.toQueryVerifier.acceptLocal x R answers})
    (hrho : 0 ≤ rho)
    (hrobust : Vbinary.RobustSoundness rho) :
    let symbolVerifier :=
      bundledPhysicalGeneralFullBalancedQueryVerifierTiled w L
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl hK inputPoint
        (bundleBasisSymbol_card (proofOracleSlot l (n + 1)) basis).le hbits shiftHeight
        nodes direction pivot nextLayer edgeFlag edgeNudge
        (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
        assignment constraint
    let mixedVerifier := symbolQueryLift symbolVerifier hbits
    let relabel := structuredToLegacyBundleEquiv (proofOracleSlot l (n + 1)) basis
    let Vstructured :=
      binaryPCPPVerifier_reencodedProofSymbols mixedVerifier hA Vbinary hquery relabel
    let queryCount := binaryQueryCount
      (Fintype.card (proofOracleSlot l (n + 1)) * f)
      (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L)
    let gateCost := structuredPhysicalFullBinaryLocalCircuitCost w L
      (l := l) (n := n) (h := h) basis hh4 psi1
    Vstructured.RobustSoundness (spielmanRobustFactorLowerBound * rho) ∧
      (∀ (x : Unit) (R : GeneralTestRandom F Y l n h pivot), Set.Nonempty
        {answers : Fin queryCount → Fin (2 ^ 1) |
          Vstructured.toQueryVerifier.acceptLocal x R answers}) ∧
      Nonempty (CircuitPresentation
        (Unit × GeneralTestRandom F Y l n h pivot) queryCount
        (max queryCount (3 + 7 * gateCost))
        (PCP.BGHSV04.compositionInnerLang Vstructured)) := by
  dsimp only
  let symbolVerifier :=
    bundledPhysicalGeneralFullBalancedQueryVerifierTiled w L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint
      (bundleBasisSymbol_card (proofOracleSlot l (n + 1)) basis).le hbits shiftHeight
      nodes direction pivot nextLayer edgeFlag edgeNudge
      (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
      assignment constraint
  let mixedVerifier := symbolQueryLift symbolVerifier hbits
  let relabel := structuredToLegacyBundleEquiv (proofOracleSlot l (n + 1)) basis
  let Vstructured :=
    binaryPCPPVerifier_reencodedProofSymbols mixedVerifier hA Vbinary hquery relabel
  have hstructuredQuery :
      Vstructured.toQueryVerifier =
        binaryProofQueryVerifier
          (symbolQueryLift (relabelProofQueryVerifier symbolVerifier relabel) hbits) hA := by
    exact binaryPCPPVerifier_reencodedProofSymbols_symbolQueryLift_toQueryVerifier
      symbolVerifier hbits hA Vbinary hquery relabel
  refine ⟨?_, ?_, ?_⟩
  · exact binaryPCPPVerifier_reencodedProofSymbols_uniformRobustSoundness
      mixedVerifier hA
      (balancedQueryCount_pos
        (bundledPhysicalGeneralFullQueryCountTiled_pos w F h) hL)
      Vbinary hquery relabel hrho hrobust
  · exact binaryPCPPVerifier_reencodedProofSymbols_acceptLocal_nonempty
      mixedVerifier hA Vbinary hquery relabel hlocal
  · obtain ⟨P⟩ :=
      exists_structuredPhysicalFullBinaryLocalCircuitPresentationTiled
        w L basis hh4 hl hK hL inputPoint hbits hA shiftHeight nodes direction pivot
        nextLayer edgeFlag edgeNudge psi1 gatePolynomial assignment constraint
        hAssignmentMargin hConstraintMargin hProximityMargin hh hdir
    refine ⟨?_⟩
    change CircuitPresentation _ _ _ (PCP.BGHSV04.compositionInnerLang Vstructured)
    unfold PCP.BGHSV04.compositionInnerLang
    rw [hstructuredQuery]
    exact P

/-- Pointwise gluing preserves an exact decision presentation.  At explicit input and random tape
`(x, R)`, use the circuit presenting the fixed verifier `V x` at `((), R)`; the local predicate of
`PCPPVerifier.ofPointwise V` is definitionally the same predicate. -/
theorem circuitPresentation_ofPointwise
    {X Rand : Type} [Fintype Rand]
    {K proofLen queryCount gates : ℕ}
    {L : PairLanguage X K 1} {delta soundness : ℝ}
    (V : ∀ x : X, PCPPVerifier Unit K proofLen 1 queryCount Rand
      (fun _ y => L x y) delta soundness)
    (hpresented : ∀ x : X, Nonempty (CircuitPresentation
      (Unit × Rand) queryCount gates (PCP.BGHSV04.compositionInnerLang (V x)))) :
    Nonempty (CircuitPresentation
      (X × Rand) queryCount gates
      (PCP.BGHSV04.compositionInnerLang (PCPPVerifier.ofPointwise V))) := by
  classical
  let P : ∀ x : X, CircuitPresentation
      (Unit × Rand) queryCount gates (PCP.BGHSV04.compositionInnerLang (V x)) :=
    fun x => Classical.choice (hpresented x)
  refine ⟨{
    circuit := fun xR => (P xR.1).circuit ((), xR.2)
    numVars_eq := by
      intro xR
      exact (P xR.1).numVars_eq ((), xR.2)
    decides := by
      intro xR y
      exact (P xR.1).decides ((), xR.2) y
  }⟩

/-- The gate bound `structuredPhysicalFullBinaryLocalCircuitCost` of the binary decision circuit,
evaluated at the general-`m` tiled parameters (field `blockExpField m inputN fieldExp`, `5 *
blockedRouteDimension m inputN` layers).  It is defined as `0` when `fieldExp < 14`, where these
parameters are not defined; only the case `14 ≤ fieldExp` is used. -/
noncomputable def generalBaseTiledStructuredDecisionGateCost
    (m inputN fieldExp w L : ℕ) : ℕ :=
  if he14 : 14 ≤ fieldExp then
    let basis := blockExpFieldBasis (by omega : 0 < fieldExp) m inputN
    let hh4 := four_le_blockExp_fieldBits (by omega : 4 ≤ fieldExp) m inputN
    let hGateCard :=
      constantGateType_card_le_blockExpField_card (by omega : 7 ≤ fieldExp) m inputN
    let psi1 : MvPolynomial (Fin 4) (blockExpField m inputN fieldExp) :=
      gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
        (fun v : Fin 4 → ZMod 2 =>
          structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
        (constantGateRule (F := blockExpField m inputN fieldExp))
    structuredPhysicalFullBinaryLocalCircuitCost w L
      (l := 5 * blockedRouteDimension m inputN) (n := m - 1)
      (h := Fintype.card (Fin (blockHeight m inputN) → ZMod 2))
      basis hh4 psi1
  else 0

/-- For `0 < m`, `14 ≤ fieldExp` and `0 < L`, the maximum of the packaged query count `K` and the
decision-circuit size `3 + 7 * generalBaseTiledStructuredDecisionGateCost …` is at most
`decisionBudget (3 + 7 * physicalDecisionCostCoefficient) K`.  The proof bounds the field-bit
width by `logFactor K`, since the query positions include the whole binary field. -/
theorem generalBaseTiledStructuredDecisionGateCost_le_decisionBudget
    {m inputN fieldExp w L : ℕ}
    (hm : 0 < m) (he14 : 14 ≤ fieldExp) (hL : 0 < L) :
    let bundleBits := blockExpBundleBits m inputN fieldExp
    let width := L * (bundleBits + eccBlockLength bundleBits)
    let K := generalBaseTiledPackagedQueryCount m inputN fieldExp w width
    max K (3 + 7 *
      generalBaseTiledStructuredDecisionGateCost m inputN fieldExp w L) ≤
      decisionBudget (3 + 7 * physicalDecisionCostCoefficient) K := by
  let f := blockHeight m inputN + fieldExp
  let bundleBits := blockExpBundleBits m inputN fieldExp
  let width := L * (bundleBits + eccBlockLength bundleBits)
  let K := generalBaseTiledPackagedQueryCount m inputN fieldExp w width
  have he : 0 < fieldExp := by omega
  have hh4 : 4 ≤ f := by
    dsimp [f]
    exact four_le_blockExp_fieldBits (by omega) m inputN
  have hroute : 0 < blockedRouteDimension m inputN := by
    unfold blockedRouteDimension
    exact Nat.mul_pos hm (blockHeight_pos hm inputN)
  have hl : 0 < 5 * blockedRouteDimension m inputN :=
    Nat.mul_pos (by norm_num) hroute
  have hbundlePos : 0 < bundleBits := by
    dsimp [bundleBits]
    exact blockExpBundleBits_pos hm he inputN
  have hwidthPos : 0 < width := by
    dsimp [width]
    exact Nat.mul_pos hL (Nat.add_pos_left hbundlePos _)
  have hKpos : 0 < K := by
    dsimp [K]
    exact generalBaseTiledPackagedQueryCount_pos hwidthPos
  have hfieldK : 2 ^ f ≤ K := by
    have hcarrier :
        2 ^ f ≤ generalWindowTiledCarrier m inputN fieldExp + w := by
      dsimp [f]
      unfold generalWindowTiledCarrier
      calc
        2 ^ (blockHeight m inputN + fieldExp) ≤
            7 * 2 ^ (blockHeight m inputN + fieldExp) :=
          Nat.le_mul_of_pos_left _ (by norm_num)
        _ ≤ 7 * 2 ^ (blockHeight m inputN + fieldExp) +
              2 ^ blockHeight m inputN :=
          Nat.le_add_right _ _
        _ ≤ 7 * 2 ^ (blockHeight m inputN + fieldExp) +
              2 ^ blockHeight m inputN + w :=
          Nat.le_add_right _ _
    dsimp [K]
    unfold generalBaseTiledPackagedQueryCount
    exact hcarrier.trans
      (Nat.le_mul_of_pos_right
        (generalWindowTiledCarrier m inputN fieldExp + w) hwidthPos)
  have hflog : f ≤ logFactor K := by
    unfold logFactor
    have hpow : 2 ^ f ≤ K + 1 := hfieldK.trans (Nat.le_succ K)
    have hlog := Nat.le_log_of_pow_le (by omega : 1 < 2) hpow
    omega
  let basis := blockExpFieldBasis he m inputN
  let psi1 : MvPolynomial (Fin 4) (blockExpField m inputN fieldExp) :=
    gateRuleInterpolate
      (canonicalConstantGateNodesOf
        (constantGateType_card_le_blockExpField_card (by omega) m inputN))
      (fun v : Fin 4 → ZMod 2 =>
        structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
      (constantGateRule (F := blockExpField m inputN fieldExp))
  have hcard : Fintype.card (blockExpField m inputN fieldExp) = 2 ^ f := by
    dsimp [f]
    exact blockExpField_card he m inputN
  have hh :
      Fintype.card (Fin (blockHeight m inputN) → ZMod 2) ≤ 2 ^ f := by
    rw [card_binaryNameBlock]
    dsimp [f]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpsi : psi1.totalDegree ≤ generalWindowPsiDegree := by
    dsimp [psi1]
    exact totalDegree_constantGateRuleInterpolate_le basis hh4
      (constantGateType_card_le_blockExpField_card (by omega) m inputN)
  have hcost0 := structuredPhysicalFullBinaryLocalCircuitCost_le
    (w := w) (L := L) (f := f)
    (l := 5 * blockedRouteDimension m inputN) (n := m - 1)
    (h := Fintype.card (Fin (blockHeight m inputN) → ZMod 2))
    basis hh4 hl hL psi1 hpsi hcard hh
  have hbundle :
      Fintype.card
          (proofOracleSlot (5 * blockedRouteDimension m inputN) m) * f =
        bundleBits := by
    dsimp [f, bundleBits, blockExpBundleBits]
    exact proofOracleSlot_basisBits_eq_generalWindowBundleBits
      (blockHeight m inputN + fieldExp) (blockedRouteDimension m inputN) m
  have hquery :
      binaryQueryCount
          (Fintype.card
            (proofOracleSlot (5 * blockedRouteDimension m inputN) m) * f)
          (balancedQueryCount
            (bundledPhysicalGeneralFullQueryCountTiled w
              (blockExpField m inputN fieldExp)
              (Fintype.card (Fin (blockHeight m inputN) → ZMod 2))) L) = K := by
    rw [hbundle]
    dsimp [K, width, bundleBits]
    exact generalBaseTiledPackagedQueryCount_eq_balancedBinary
      m inputN fieldExp w L (blockExpBundleBits m inputN fieldExp)
      (blockExpField m inputN fieldExp) (blockExpField_card he m inputN)
  have hcostEq :
      generalBaseTiledStructuredDecisionGateCost m inputN fieldExp w L =
        structuredPhysicalFullBinaryLocalCircuitCost w L
          (l := 5 * blockedRouteDimension m inputN) (n := m - 1)
          (h := Fintype.card (Fin (blockHeight m inputN) → ZMod 2))
          basis hh4 psi1 := by
    rw [generalBaseTiledStructuredDecisionGateCost, dite_eq_left he14]
  have hcost :
      generalBaseTiledStructuredDecisionGateCost m inputN fieldExp w L ≤
        physicalDecisionCostCoefficient * K * logFactor K ^ 4 := by
    rw [hcostEq]
    rw [show m - 1 + 1 = m by omega] at hcost0
    rw [hquery] at hcost0
    exact hcost0.trans
      (Nat.mul_le_mul_left (physicalDecisionCostCoefficient * K)
        (Nat.pow_le_pow_left hflog 4))
  let A := K * logFactor K ^ 4
  have hApos : 0 < A := by
    dsimp [A]
    exact Nat.mul_pos hKpos (pow_pos (logFactor_pos K) 4)
  have hcostA :
      generalBaseTiledStructuredDecisionGateCost m inputN fieldExp w L ≤
        physicalDecisionCostCoefficient * A := by
    simpa [A, Nat.mul_assoc] using hcost
  have hK_A : K ≤ A := by
    dsimp [A]
    exact Nat.le_mul_of_pos_right K (pow_pos (logFactor_pos K) 4)
  have hA_budget :
      A ≤ (3 + 7 * physicalDecisionCostCoefficient) * A :=
    Nat.le_mul_of_pos_left A (by omega)
  have hgate :
      3 + 7 * generalBaseTiledStructuredDecisionGateCost m inputN fieldExp w L ≤
        (3 + 7 * physicalDecisionCostCoefficient) * A := by
    have h7 := Nat.mul_le_mul_left 7 hcostA
    have h3 : 3 ≤ 3 * A := Nat.le_mul_of_pos_right 3 hApos
    calc
      _ ≤ 3 * A + 7 * (physicalDecisionCostCoefficient * A) :=
        Nat.add_le_add h3 h7
      _ = (3 + 7 * physicalDecisionCostCoefficient) * A := by ring
  change max K
      (3 + 7 * generalBaseTiledStructuredDecisionGateCost
        m inputN fieldExp w L) ≤
    decisionBudget (3 + 7 * physicalDecisionCostCoefficient) K
  unfold decisionBudget
  rw [show
    (3 + 7 * physicalDecisionCostCoefficient) * K * logFactor K ^ 4 =
      (3 + 7 * physicalDecisionCostCoefficient) * A by
    dsimp [A]
    ring]
  exact max_le (hK_A.trans hA_budget) hgate

set_option linter.unusedVariables false in
/-- The general-window balanced tiled verifier with a decision circuit for its local predicate.
There is `α > 0` such that, for all parameters satisfying the stated field-size, bias and sampling
conditions, there is a robust PCPP verifier for the Circuit Value instance `X` with robust
soundness `spielmanRobustFactorLowerBound * rho`, accepting answers at every random tape, and a
decision circuit with at most `max queryCount (3 + 7 * gateCost)` gates.  The proof applies
`binaryPCPPVerifier_reencodedProofSymbols_structuredPhysicalPresentedTiled` to the verifier of
`exists_padGeneralBaseTiledBalanced_binaryPCPPVerifierAlphaUniformL`. -/
theorem exists_blockPaddedGeneralBaseTiledBalancedStructuredVerifierAlphaUniformL :
    ∃ α : ℝ, 0 < α ∧
      ∀ (L : ℕ), 0 < L →
      ∀ (w : ℕ), 0 < w →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n B bundleBits : ℕ)
        (lambda ε samplingDelta inputFarDelta rho loss : ℝ)
        (basis : Module.Basis (Fin f) (ZMod 2) F)
        (hh4 : 4 ≤ f) (hhf : blockHeight (n + 1) inputN ≤ f)
        (X : CircuitValueInput inputN)
        (hBeq : RouteDimension (blockPaddedTranslatedCircuit (n + 1) X.2.1 X.1.2) = B)
        (hwidth : bundleBits =
          Fintype.card (proofOracleSlot (5 * B) (n + 1)) * f)
        (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
        (direction : Y → (Fin (n + 1) → F))
        (hdirY : ∀ y : Y, direction y ≠ 0)
        (hcard : Fintype.card (bundledProofAlphabet F (5 * B) (n + 1)) ≤
          2 ^ bundleBits)
        (hcardEq : Fintype.card (bundledProofAlphabet F (5 * B) (n + 1)) =
          2 ^ bundleBits)
        (hn : 0 < inputN)
        (hdim : ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F)
        (hlambda : 0 ≤ lambda)
        (hsmall : finiteFieldSmallBias (F := F) direction lambda)
        (hlambdaBound : lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F))
        (hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1))
        (hεpos : 0 < ε) (hε100 : ε ≤ 1 / 100) (hεα : ε / 2 ^ 28 ≤ α)
        (hFsize : ((generalWindowRootNumerator
          (n + 1) (blockHeight (n + 1) inputN) : ℕ) : ℝ) ≤
            ε * (Fintype.card F : ℝ))
        (hbits : 2 ≤ 2 ^ bundleBits)
        (hA : 0 < bundleBits)
        (hsampling0 : 0 < samplingDelta) (hsampling1 : samplingDelta ≤ 1)
        (hinput_lt : samplingDelta < inputFarDelta) (hinput_le_one : inputFarDelta ≤ 1)
        (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
          (samplingDelta ^ 2 *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12)
        (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
          (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
        (hslotw : generalSamplingSlotUpper inputN n F samplingDelta ≤ w)
        (hlossbound :
          ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) / (w : ℝ) ≤ loss)
        (hτ : 0 ≤ inputFarDelta - samplingDelta / 324 - loss)
        (hrho : 0 ≤ rho)
        (hthreshold : rho ≤ bundledPhysicalGeneralBaseTiledBalancedRobustThreshold w
          (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2)) bundleBits L F ε
          samplingDelta inputFarDelta loss),
        let l := 5 * B
        let h := blockHeight (n + 1) inputN
        let nodeCount := Fintype.card (Fin h → ZMod 2)
        let pivot := nonzeroDirectionPivot (F := F) direction hdirY
        let queryCount := binaryQueryCount bundleBits
          (balancedQueryCount
            (bundledPhysicalGeneralFullQueryCountTiled w F nodeCount) L)
        let gateCost := structuredPhysicalFullBinaryLocalCircuitCost w L
          (l := l) (n := n) (h := nodeCount) basis hh4
          (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
            (constantGateRule (F := F)))
        ∃ V : PCPPVerifier Unit inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            queryCount (GeneralTestRandom F Y l n nodeCount pivot)
            (fun _ W => circuitValueLanguage inputN X W) inputFarDelta (1 - rho),
          V.RobustSoundness (spielmanRobustFactorLowerBound * rho) ∧
            (∀ (x : Unit) (R : GeneralTestRandom F Y l n nodeCount pivot), Set.Nonempty
              {answers : Fin queryCount → Fin (2 ^ 1) |
                V.toQueryVerifier.acceptLocal x R answers}) ∧
            Nonempty (CircuitPresentation
              (Unit × GeneralTestRandom F Y l n nodeCount pivot) queryCount
              (max queryCount (3 + 7 * gateCost))
              (PCP.BGHSV04.compositionInnerLang V)) := by
  classical
  obtain ⟨α, hα, hrawAll⟩ :=
    exists_padGeneralBaseTiledBalanced_binaryPCPPVerifierAlphaUniformL
  refine ⟨α, hα, ?_⟩
  intro L hL w hw
  have hraw := hrawAll L hL w hw
  intro F _ _ _ _ Y _ _ inputN f n B bundleBits
    lambda ε samplingDelta inputFarDelta rho loss basis hh4 hhf X hBeq hwidth
    hGateCard direction hdirY hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY
    hεpos hε100 hεα hFsize hbits hA hsampling0 hsampling1 hinput_lt hinput_le_one
    hparam hproof_param hslotw hlossbound hτ hrho hthreshold
  subst B
  subst bundleBits
  dsimp only
  let h := blockHeight (n + 1) inputN
  have hhh : 0 < h := blockHeight_pos (Nat.succ_pos n) inputN
  let l := 5 * RouteDimension (blockPaddedTranslatedCircuit (n + 1) X.2.1 X.1.2)
  have hl : 0 < l := padTranslatedCircuitOf_layerPos X
    (blockRoutePadCount (n + 1) X.2.1 X.1.2)
  let nodeCount := Fintype.card (Fin h → ZMod 2)
  let pivot := nonzeroDirectionPivot (F := F) direction hdirY
  let nodes : Fin nodeCount → F := structuredHNodes basis hhf
  let nextLayer : Fin l → Fin l := wrappedDeBruijnLayerSuccessor hl
  let edgeFlag : Fin l → Fin 2 := bundledPhysicalEdgeLineFlag h nextLayer
  let edgeNudge : Fin l → F := bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh
  let psi1 : MvPolynomial (Fin 4) F :=
    gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
      (fun v : Fin 4 → ZMod 2 =>
        structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
      (constantGateRule (F := F))
  let gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F :=
    structuredGateInterpolants basis hhf (canonicalConstantGateNodesOf hGateCard)
      (canonicalConstantGateTableBlocked
        (blockPaddedTranslatedCircuit (n + 1) X.2.1 X.1.2)
        (blockPaddedTranslatedCircuit_hmh n X)
        (padTranslatedCircuitOf_routeDimension_ge_five X
          (blockRoutePadCount (n + 1) X.2.1 X.1.2)))
  let inputPoint := padGeneralRawInputPoint basis hhf X
    (blockPaddedTranslatedCircuit_hmh n X)
  let a := Fintype.card (proofOracleSlot l (n + 1)) * f
  have hA' : 0 < a := hA
  have hbits' : 2 ≤ 2 ^ a := hbits
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hcardLarge : 100 * generalWindowRootNumerator (n + 1) h ≤
      Fintype.card F :=
    generalWindow_card_ge hε100 hFsize
  obtain ⟨hAssignmentMargin, hConstraintMargin, hProximityMargin, hNodes⟩ :=
    generalWindow_physicalMargins_of_card_ge (Nat.succ_pos n) hcardLarge
  have hnodeCard : nodeCount ≤ Fintype.card F := by
    simpa [nodeCount] using hNodes
  have hdir : ∀ R : GeneralTestRandom F Y l n nodeCount pivot,
      direction R.1.lowLine.fst (pivot R.1.lowLine.fst) ≠ 0 := by
    intro R
    exact nonzeroDirectionPivot_spec direction hdirY R.1.lowLine.fst
  have hresult := hraw F Y inputN f n h
    (generalWindowAssignmentDegree (n + 1) h)
    (generalWindowConstraintDegree (n + 1) h)
    (generalWindowGateDegree (n + 1) h) generalWindowPsiDegree
    (generalWindowDegreeBound (n + 1) h) a
    lambda ε samplingDelta inputFarDelta rho loss basis hh4 hhf hhh X
    (blockPaddedTranslatedCircuit_hmh n X) hGateCard direction hdirY
    (fun _ _ => 0) (fun _ _ _ _ => 0) hcard hcardEq hn
    (le_trans (generalWindowAssignmentDegree_le (n + 1) h) hcardLarge)
    (le_trans (generalWindowConstraintDegree_le (Nat.succ_pos n) h) hcardLarge)
    hdim hlambda hsmall hlambdaBound hcardY hεpos hεα
    (fun j => generalWindow_hgate basis hhf _ _ j)
    (totalDegree_constantGateRuleInterpolate_le basis hh4 hGateCard)
    (generalWindow_hresDegree₀ (n + 1) h) (generalWindow_hresDegree₁ (n + 1) h)
    (generalWindow_hrootZero hFpos hFsize)
    (generalWindow_hrootEdge hFpos hFsize)
    hbits' hA' hsampling0 hsampling1 hinput_lt hinput_le_one (by linarith)
    (generalWindow_hdegreeParam hFpos (by linarith) hFsize)
    ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 100)).trans hProximityMargin)
    hparam hproof_param hslotw hlossbound hτ
    (generalWindow_hassignment (n + 1) h)
    (fun _i j b => generalWindow_hconstraint (n + 1) h (by omega) b)
    (generalWindow_hdegree (n + 1) h) hthreshold
  obtain ⟨Vraw, hrobust, hlocal, hidentity⟩ := hresult
  let rawLanguage : PairLanguage Unit inputN 1 :=
    fun _ W => circuitValueLanguage inputN X W
  let boolLanguage : BinaryPairLanguage Unit inputN :=
    fun _ b => circuitValueLanguage inputN X (fun i => eccBoolToFinTwo (b i))
  let normalizedLanguage : PairLanguage Unit inputN 1 :=
    fun x y => boolLanguage x (fun i => eccFinTwoToBool (y i))
  have hlanguage :
      normalizedLanguage = rawLanguage := by
    funext x y
    apply propext
    change circuitValueLanguage inputN X
      (fun i => eccBoolToFinTwo (eccFinTwoToBool (y i))) ↔
        circuitValueLanguage inputN X y
    rw [show (fun i => eccBoolToFinTwo (eccFinTwoToBool (y i))) = y by
      funext i
      generalize hz : y i = z
      fin_cases z <;> rfl]
  have hnormalized :
      ∃ Vnormalized : PCPPVerifier Unit inputN
          (binaryProofLength a (bundledProofLength F (n + 1))) 1
          (binaryQueryCount a
            (balancedQueryCount
              (bundledPhysicalGeneralFullQueryCountTiled w F nodeCount) L))
          (GeneralTestRandom F Y l n nodeCount pivot)
          normalizedLanguage inputFarDelta (1 - rho),
        Vnormalized.toQueryVerifier =
            binaryProofQueryVerifier
              (symbolQueryLift
                (bundledPhysicalGeneralFullBalancedQueryVerifierTiled w L
                  (assignmentDegree := generalWindowAssignmentDegree (n + 1) h)
                  (constraintDegree := generalWindowConstraintDegree (n + 1) h)
                  (degreeBound := generalWindowDegreeBound (n + 1) h)
                  basis hh4 hl hn inputPoint
                  (bundleBasisSymbol_card (proofOracleSlot l (n + 1)) basis).le
                  hbits' h nodes direction pivot nextLayer edgeFlag edgeNudge
                  (structuredEdgeRule₀ basis hh4)
                  (structuredEdgeRule₁ psi1 gatePolynomial)
                  (fun _ _ => 0) (fun _ _ _ _ => 0))
                hbits')
              hA' ∧
          Vnormalized.RobustSoundness rho ∧
          ∀ (x : Unit) (R : GeneralTestRandom F Y l n nodeCount pivot), Set.Nonempty
            {answers : Fin (binaryQueryCount a
                (balancedQueryCount
                  (bundledPhysicalGeneralFullQueryCountTiled w F nodeCount) L)) →
                Fin (2 ^ 1) |
              Vnormalized.toQueryVerifier.acceptLocal x R answers} := by
    rw [hlanguage]
    exact ⟨Vraw, hidentity, hrobust, hlocal⟩
  obtain ⟨Vnormalized, hnormalizedQuery, hnormalizedRobust, hnormalizedLocal⟩ :=
    hnormalized
  obtain ⟨hstructuredRobust, hstructuredLocal, ⟨Pstructured⟩⟩ :=
    binaryPCPPVerifier_reencodedProofSymbols_structuredPhysicalPresentedTiled
      w L basis hh4 hl hn hL inputPoint hbits' hA' h nodes direction pivot
      nextLayer edgeFlag edgeNudge psi1 gatePolynomial
      (fun _ _ => 0) (fun _ _ _ _ => 0)
      hAssignmentMargin hConstraintMargin hProximityMargin hnodeCard hdir
      Vnormalized hnormalizedQuery hnormalizedLocal hrho hnormalizedRobust
  let symbolVerifier :=
    bundledPhysicalGeneralFullBalancedQueryVerifierTiled w L
      (assignmentDegree := generalWindowAssignmentDegree (n + 1) h)
      (constraintDegree := generalWindowConstraintDegree (n + 1) h)
      (degreeBound := generalWindowDegreeBound (n + 1) h)
      basis hh4 hl hn inputPoint
      (bundleBasisSymbol_card (proofOracleSlot l (n + 1)) basis).le hbits' h
      nodes direction pivot nextLayer edgeFlag edgeNudge
      (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
      (fun _ _ => 0) (fun _ _ _ _ => 0)
  let mixedVerifier := symbolQueryLift symbolVerifier hbits'
  let relabel := structuredToLegacyBundleEquiv (proofOracleSlot l (n + 1)) basis
  let Vstructured :=
    binaryPCPPVerifier_reencodedProofSymbols
      mixedVerifier hA' Vnormalized hnormalizedQuery relabel
  have hstructuredOutput :
      ∃ V : PCPPVerifier Unit inputN
          (binaryProofLength a (bundledProofLength F (n + 1))) 1
          (binaryQueryCount a
            (balancedQueryCount
              (bundledPhysicalGeneralFullQueryCountTiled w F nodeCount) L))
          (GeneralTestRandom F Y l n nodeCount pivot)
          normalizedLanguage inputFarDelta (1 - rho),
        V.RobustSoundness (spielmanRobustFactorLowerBound * rho) ∧
          (∀ (x : Unit) (R : GeneralTestRandom F Y l n nodeCount pivot), Set.Nonempty
            {answers : Fin (binaryQueryCount a
                (balancedQueryCount
                  (bundledPhysicalGeneralFullQueryCountTiled w F nodeCount) L)) →
                Fin (2 ^ 1) |
              V.toQueryVerifier.acceptLocal x R answers}) ∧
          Nonempty (CircuitPresentation
            (Unit × GeneralTestRandom F Y l n nodeCount pivot)
            (binaryQueryCount a
              (balancedQueryCount
                (bundledPhysicalGeneralFullQueryCountTiled w F nodeCount) L))
            (max
              (binaryQueryCount a
                (balancedQueryCount
                  (bundledPhysicalGeneralFullQueryCountTiled w F nodeCount) L))
              (3 + 7 * structuredPhysicalFullBinaryLocalCircuitCost w L
                (l := l) (n := n) (h := nodeCount) basis hh4 psi1))
            (PCP.BGHSV04.compositionInnerLang V)) := by
    exact ⟨Vstructured, hstructuredRobust, hstructuredLocal, ⟨Pstructured⟩⟩
  rw [hlanguage] at hstructuredOutput
  exact hstructuredOutput

set_option maxHeartbeats 4000000 in
/-- **The Main Construct with a polylogarithmic decision circuit.**  There are constants
`c, cIn > 0` such that for `0 < n`, `2 ≤ m`, `0 < δ, γ < 1/2` with `δ ≤ γ / c` and
`n ^ (1/m) ≥ m ^ (c m) / (γ δ)⁴`, there is a robust PCPP verifier for the Circuit Value language
with proximity parameter `δ` and soundness error `1 - (1 - γ/3)² δ`, whose proof length,
randomness and query count obey the stated bounds, with robust soundness
`spielmanRobustFactorLowerBound * ((1 - γ/3)² δ)`, accepting answers at every random tape, and
local predicate decided by a circuit of size at most `decisionBudget cIn` of the query count. -/
theorem exists_generalBaseTiledMainConstructExpectedRobust_structuredPresented_selection :
    ∃ c cIn : ℕ, 0 < c ∧ 0 < cIn ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (delta gamma : ℝ), 0 < delta → delta < 1 / 2 →
          0 < gamma → gamma < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (gamma * delta) ^ 4 →
          delta ≤ gamma / (c : ℝ) →
          ∃ (proofLen fieldExp w width : ℕ) (Rand : Type) (randFintype : Fintype Rand)
              (_ : Nonempty Rand) (soundness : ℝ),
            0 < width ∧ 0 ≤ soundness ∧ soundness < 1 ∧
            soundness = 1 - (1 - gamma / 3) ^ 2 * delta ∧
            proofLen ≤ generalMainConstructFixedQueryConstant c m n gamma delta ^ m *
                (2 ^ m * (5 * (3 * n + 19))) ∧
            @Fintype.card Rand randFintype ≤
                10 * m * blockedRouteDimension m n *
                  (generalMainConstructFixedQueryConstant c m n gamma delta ^ m *
                    (2 ^ m * (5 * (3 * n + 19)))) ^ 6 ∧
            generalBaseTiledPackagedQueryCount m n fieldExp w
                (width * goldreichWalkLengthBound soundness gamma
                  (gamma * ((1 - gamma / 3) ^ 2 * delta) / 3)) ≤
              generalMainConstructFixedQueryConstant c m n gamma delta * 2 ^ blockHeight m n ∧
            ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1
                (generalBaseTiledPackagedQueryCount m n fieldExp w width) Rand
                (circuitValueLanguage n) delta soundness,
              V.RobustSoundness
                  (spielmanRobustFactorLowerBound * ((1 - gamma / 3) ^ 2 * delta)) ∧
                (∀ (x : CircuitValueInput n) (R : Rand), Set.Nonempty
                  {q : Fin (generalBaseTiledPackagedQueryCount m n fieldExp w width) →
                      Fin (2 ^ 1) | V.toQueryVerifier.acceptLocal x R q}) ∧
                CircuitPresentedWithin (decisionBudget cIn)
                  (CircuitValueInput n × Rand)
                  (generalBaseTiledPackagedQueryCount m n fieldExp w width)
                  (PCP.BGHSV04.compositionInnerLang V) := by
  classical
  obtain ⟨alpha, halpha, hVall⟩ :=
    exists_blockPaddedGeneralBaseTiledBalancedStructuredVerifierAlphaUniformL
  have hepsilon0 : 0 < bsvwEpsilon alpha := bsvwEpsilon_pos halpha
  have hepsilon100 : bsvwEpsilon alpha ≤ 1 / 100 := bsvwEpsilon_le_hundredth alpha
  have hepsilonAlpha : bsvwEpsilon alpha / 2 ^ 28 ≤ alpha := by
    have h := bsvwEpsilon_le_alpha_scaled alpha
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 28)]
    linarith
  obtain ⟨c₀, hc₀pos, hc₀⟩ :=
    exists_generalBaseTiled_universalConstant (bsvwEpsilon alpha) hepsilon0 hepsilon100
  refine ⟨baseTiledMainConstructConstant (bsvwEpsilon alpha) alpha c₀,
    3 + 7 * physicalDecisionCostCoefficient,
    baseTiledMainConstructConstant_pos _ _ _, by omega, ?_⟩
  intro n m hn hm delta gamma hdelta0 hdelta1 hgamma0 hgamma1 hsize4 hdeltaGamma
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  have hd1 : 1 ≤ d := by omega
  have hsize := size_hypothesis_of_fourth hgamma0 hgamma1 hdelta0 hdelta1 hsize4
  have hgammaHalf0 : (0 : ℝ) < gamma / 2 := by linarith
  have hgammaHalf1 : gamma / 2 < 1 / 2 := by linarith
  have he : 0 < baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma :=
    baseTiledFieldExponent_pos _ _ _
  have he14 : 14 ≤ baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma := by
    have h1 := fourteen_le_blockWindowFieldExponent (d + 1) (bsvwEpsilon alpha)
    have h2 := blockWindowFieldExponent_le_baseTiledFieldExponent
      (d + 1) (bsvwEpsilon alpha) gamma
    omega
  have hu0 : 0 < generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta :=
    generalWindowSamplingParam_pos hepsilon0 hgammaHalf0 hdelta0
  have hu : generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta ≤
      gamma / 2 * delta := generalWindowSamplingParam_le_mul _ _ _
  have hu1 : generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta ≤ 1 := by
    nlinarith
  have huA : (gamma * delta) ^ 3 ≤
      ((8 * generalWindowSamplingScale (bsvwEpsilon alpha) : ℕ) : ℝ) *
        generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta ^ 3 := by
    have hscale := generalWindowSamplingParam_scale
      (ε := bsvwEpsilon alpha) hepsilon0 hgammaHalf0 hgammaHalf1 hdelta0 hdelta1
    push_cast
    nlinarith [hscale]
  have hsizeB := baseTiledSize_of_hypothesis (n := n) (m := d + 1)
    (A := 8 * generalWindowSamplingScale (bsvwEpsilon alpha))
    (ε := bsvwEpsilon alpha)
    (u := generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta) hm
    (Nat.mul_pos (by norm_num) (generalWindowSamplingScale_pos _))
    (by unfold baseTiledMainConstructConstant; omega)
    hgamma0 hgamma1 hdelta0 hdelta1 huA hsize4
  have hheight : blockBsvwHeightThreshold (d + 1) alpha ≤
      blockHeight (d + 1) n +
        baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma :=
    blockBsvwHeight_of_hypothesis hm
      (by unfold baseTiledMainConstructConstant; omega)
      hgamma0 hgamma1 hdelta0 hdelta1 hsize
  have hfits := baseTiledSeedFits (n := n) (d := d)
    (ε := bsvwEpsilon alpha) (α := alpha) hd1 hepsilon0 halpha
    hgamma0 hgamma1 hdelta0 hdelta1
    (by unfold baseTiledMainConstructConstant; omega) hsize4
  obtain ⟨Y, hYfin, hYne, direction, pivot, hdirY, _hpivot, hsmall, hcardY0⟩ :=
    exists_blockExpBsvw_canonicalLineSampler (k := d) (n := n)
      (e := baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma)
      (α := alpha)
      (u := generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta)
      he halpha hu0 hfits
  have hcardY := blockExpBsvw_cardY_le hcardY0 hfits
  have hbb : 0 < blockExpBundleBits (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma) :=
    blockExpBundleBits_pos (Nat.succ_pos d) he n
  have hline := blockExpField_lineDensity_of_size (d := d) (N := n)
    (e := baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma) he hn hsizeB
  have hmu1 : 1 ≤ (n : ℝ) /
      (Fintype.card (blockExpField (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma)) : ℝ) ^ d :=
    lineDensity_ge_one_of_sampling (by positivity)
      (by
        linarith [generalWindowSamplingParam_le_one
          (ε := bsvwEpsilon alpha) hgammaHalf0 hgammaHalf1 hdelta1])
      (by positivity) hline
  have hFcard : Fintype.card (blockExpField (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma)) =
      2 ^ (blockHeight (d + 1) n +
        baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma) :=
    blockExpField_card he (d + 1) n
  have hsampling0 : (0 : ℝ) <
      generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta / 2 := by
    positivity
  have hsampling1 :
      generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta / 2 ≤ 1 :=
    generalWindowSamplingParam_le_one hgammaHalf0 hgammaHalf1 hdelta1
  have hslotle := slotUpper_le_tiledCarrier (n := d) (inputN := n)
    (fieldExp := baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma)
    (blockExpField (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
    hn hFcard hsampling0 hsampling1 hmu1
  have hcarrier0 : 0 < generalWindowTiledCarrier (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma) := by
    have := Nat.two_pow_pos (blockHeight (d + 1) n)
    simp only [generalWindowTiledCarrier]
    omega
  have hcarrierEq := baseTiledCarrier_eq (m := d + 1) (n := n)
    (fieldExp := baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma) _ hFcard
  have hwpos : 0 < generalWindowTiledWidth
      (generalWindowTiledCarrier (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
      (generalSamplingSlotUpper n d
        (blockExpField (d + 1) n
          (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
        (generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta / 2))
      (gamma / 2 / 4) delta := by
    have hin : 0 < generalWindowInputWidth
        (generalWindowTiledCarrier (d + 1) n
          (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
        (gamma / 2 / 4) := generalWindowInputWidth_pos hcarrier0 (by linarith)
    unfold generalWindowTiledWidth
    omega
  have hfactor : 0 < spielmanRobustFactor (blockExpBundleBits (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma)) :=
    lt_of_lt_of_le spielmanRobustFactorLowerBound_pos
      (spielmanRobustFactorLowerBound_le hbb)
  have hexpDensity : baseTiledDensityExponent (bsvwEpsilon alpha) gamma ≤
      baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma * (d + 1) :=
    baseTiledDensityExponent_le_mul (Nat.succ_pos d) _ _
  have hdA := baseTiled_hdensityAlg (n := d) (inputN := n)
    (blockExpField (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
    hn hbb hFcard hsampling0 hsampling1 hmu1 hepsilon0 hgamma0 hexpDensity
  have hdB := baseTiled_hdensityArm (n := d) (inputN := n)
    (blockExpField (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
    hn hbb hFcard hsampling0 hsampling1 hmu1 hepsilon0 hepsilon100 hgamma0 hexpDensity
  have hc₀le : delta ≤ gamma / 2 / (c₀ : ℝ) := by
    have hnat : 2 * c₀ ≤ baseTiledMainConstructConstant (bsvwEpsilon alpha) alpha c₀ := by
      unfold baseTiledMainConstructConstant
      omega
    have hcast : ((2 * c₀ : ℕ) : ℝ) ≤
        ((baseTiledMainConstructConstant (bsvwEpsilon alpha) alpha c₀ : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have h2c₀ : (0 : ℝ) < ((2 * c₀ : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * c₀ by omega)
    have hmono : gamma /
          ((baseTiledMainConstructConstant (bsvwEpsilon alpha) alpha c₀ : ℕ) : ℝ) ≤
        gamma / ((2 * c₀ : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hgamma0.le h2c₀ hcast
    have hrw : gamma / ((2 * c₀ : ℕ) : ℝ) = gamma / 2 / (c₀ : ℝ) := by
      push_cast
      ring
    linarith [hrw ▸ hmono]
  obtain ⟨cc, hcc0, hccAlg, hccArm, hccDelta⟩ :=
    hc₀ (blockExpBundleBits (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
      delta (gamma / 2) hbb hc₀le
  have hh : Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2) ≤
      Fintype.card (blockExpField (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma)) := by
    rw [card_binaryNameBlock, hFcard]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hthreshold := bundledPhysicalGeneralBaseTiledRobustThreshold_ge_expectedRobustness
    (generalSamplingSlotUpper n d
      (blockExpField (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
      (generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta / 2))
    (Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2))
    (blockExpBundleBits (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
    (blockExpField (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
    (ε := bsvwEpsilon alpha) (c := cc)
    hh hgammaHalf0 hgammaHalf1 hdelta0 (by linarith) hepsilon0 hepsilon100
    hsampling0 (by linarith) hfactor hcc0 hccAlg hccArm hccDelta
    (by rw [card_binaryNameBlock]; exact hdA)
    (by rw [card_binaryNameBlock]; exact hdB)
  rw [hcarrierEq] at hthreshold
  have hL : 0 < ⌈4 / (gamma * delta)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hthresholdBalanced := generalBaseTiledBalancedThreshold_ge_of_halved
    (generalWindowTiledWidth
      (generalWindowTiledCarrier (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
      (generalSamplingSlotUpper n d
        (blockExpField (d + 1) n
          (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
        (generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta / 2))
      (gamma / 2 / 4) delta)
    (Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2))
    (blockExpBundleBits (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
    ⌈4 / (gamma * delta)⌉₊
    (blockExpField (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
    hgamma0 hgamma1 hdelta0 le_rfl hthreshold
  have hrhoPos : (0 : ℝ) < (1 - gamma / 3) ^ 2 * delta :=
    expectedRobustness_pos hgamma1 hdelta0
  have hrhoOne : (1 - gamma / 3) ^ 2 * delta ≤ (1 : ℝ) :=
    expectedRobustness_le_one hgamma0 hgamma1 hdelta1
  have hrho0 : (0 : ℝ) ≤ (1 - gamma / 3) ^ 2 * delta := hrhoPos.le
  have hwidth :
      blockExpBundleBits (d + 1) n
          (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma) =
        Fintype.card (proofOracleSlot (5 * blockedRouteDimension (d + 1) n) (d + 1)) *
          (blockHeight (d + 1) n +
            baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma) := by
    symm
    exact proofOracleSlot_basisBits_eq_generalWindowBundleBits
      (blockHeight (d + 1) n +
        baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma)
      (blockedRouteDimension (d + 1) n) (d + 1)
  have hall := fun X : CircuitValueInput n =>
    hVall ⌈4 / (gamma * delta)⌉₊ hL
      (generalWindowTiledWidth
        (generalWindowTiledCarrier (d + 1) n
          (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
        (generalSamplingSlotUpper n d
          (blockExpField (d + 1) n
            (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
          (generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta / 2))
        (gamma / 2 / 4) delta) hwpos
      (blockExpField (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
      Y n
      (blockHeight (d + 1) n +
        baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma)
      d (blockedRouteDimension (d + 1) n)
      (blockExpBundleBits (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
      (blockExpBsvwBias (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma) alpha
        (generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta))
      (bsvwEpsilon alpha)
      (generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta / 2)
      delta ((1 - gamma / 3) ^ 2 * delta) (gamma / 2 * delta / 48)
      (blockExpFieldBasis he (d + 1) n)
      (four_le_blockExp_fieldBits (by omega) (d + 1) n)
      (blockHeight_le_blockExp_fieldBits (d + 1) n _) X
      (blockPaddedTranslatedCircuit_routeDimension_eq (d + 1) (Nat.succ_pos d) X)
      hwidth
      (constantGateType_card_le_blockExpField_card (by omega) (d + 1) n)
      direction hdirY
      (le_of_eq (blockExp_generalWindow_hcardEq he (d + 1) n))
      (blockExp_generalWindow_hcardEq he (d + 1) n) hn
      (by
        have h := blockExpBsvw_dimension_of_height (m := d + 1) (n := n)
          he halpha hheight
        push_cast at h
        exact h)
      (blockExpBsvwBias_nonneg (Nat.succ_pos d) he halpha hu0) hsmall
      (by
        have h := blockExpBsvwBias_le_claim81 (m := d + 1) (n := n) he alpha
          (generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta)
        push_cast at h
        exact h)
      hcardY hepsilon0 hepsilon100 hepsilonAlpha
      (blockExpField_hFsize (Nat.succ_pos d) hepsilon0 he
        (blockWindowFieldExponent_le_baseTiledFieldExponent
          (d + 1) (bsvwEpsilon alpha) gamma))
      (two_le_two_pow_of_pos hbb) hbb hsampling0 hsampling1
      (generalWindowSamplingParam_lt_delta hgammaHalf1 hdelta0) (by linarith)
      (blockExpField_samplingParam_atBsvw (Nat.succ_pos d) he hn hu0 hsizeB)
      (blockExpField_proofParam_atBsvw (Nat.succ_pos d) he hu0 hu1 hsizeB)
      (baseTiled_hslotw hgamma0 hgamma1 hdelta0 hdelta1)
      (baseTiled_hlossbound hgamma0 hdelta0 hcarrier0)
      (baseTiled_hτ hgamma1 hdelta0 (by linarith))
      hrho0 hthresholdBalanced
  choose V hVsound hVlocal hVpresented using hall
  let Vglobal := PCPPVerifier.ofPointwise V
  have hglobalSound : Vglobal.RobustSoundness
      (spielmanRobustFactorLowerBound * ((1 - gamma / 3) ^ 2 * delta)) :=
    PCPPVerifier.ofPointwise_robustSoundness V hVsound
  have hglobalLocal : ∀ (x : CircuitValueInput n)
      (R : GeneralTestRandom
        (blockExpField (d + 1) n
          (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
        Y (5 * blockedRouteDimension (d + 1) n) d
        (Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2))
        (nonzeroDirectionPivot direction hdirY)), Set.Nonempty
      {q : Fin (binaryQueryCount
          (blockExpBundleBits (d + 1) n
            (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
          (balancedQueryCount
            (bundledPhysicalGeneralFullQueryCountTiled
              (generalWindowTiledWidth
                (generalWindowTiledCarrier (d + 1) n
                  (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
                (generalSamplingSlotUpper n d
                  (blockExpField (d + 1) n
                    (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
                  (generalWindowSamplingParam
                    (bsvwEpsilon alpha) (gamma / 2) delta / 2))
                (gamma / 2 / 4) delta)
              (blockExpField (d + 1) n
                (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
              (Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2)))
            ⌈4 / (gamma * delta)⌉₊)) → Fin (2 ^ 1) |
        Vglobal.toQueryVerifier.acceptLocal x R q} := by
    intro x R
    exact hVlocal x () R
  have hglobalPresented := circuitPresentation_ofPointwise V hVpresented
  have hqueryEq := generalBaseTiledPackagedQueryCount_eq_balancedBinary
    (d + 1) n (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma)
    (generalWindowTiledWidth
      (generalWindowTiledCarrier (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
      (generalSamplingSlotUpper n d
        (blockExpField (d + 1) n
          (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
        (generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta / 2))
      (gamma / 2 / 4) delta)
    ⌈4 / (gamma * delta)⌉₊
    (blockExpBundleBits (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
    (blockExpField (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma)) hFcard
  have hcostEq : generalBaseTiledStructuredDecisionGateCost
      (d + 1) n (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma)
      (generalWindowTiledWidth
        (generalWindowTiledCarrier (d + 1) n
          (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
        (generalSamplingSlotUpper n d
          (blockExpField (d + 1) n
            (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
          (generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta / 2))
        (gamma / 2 / 4) delta)
      ⌈4 / (gamma * delta)⌉₊ =
      structuredPhysicalFullBinaryLocalCircuitCost
        (generalWindowTiledWidth
          (generalWindowTiledCarrier (d + 1) n
            (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
          (generalSamplingSlotUpper n d
            (blockExpField (d + 1) n
              (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
            (generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta / 2))
          (gamma / 2 / 4) delta)
        ⌈4 / (gamma * delta)⌉₊
        (l := 5 * blockedRouteDimension (d + 1) n) (n := d)
        (h := Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2))
        (blockExpFieldBasis he (d + 1) n)
        (four_le_blockExp_fieldBits (by omega) (d + 1) n)
        (gateRuleInterpolate
          (canonicalConstantGateNodesOf
            (constantGateType_card_le_blockExpField_card (by omega) (d + 1) n))
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding
              (blockExpFieldBasis he (d + 1) n)
              (four_le_blockExp_fieldBits (by omega) (d + 1) n) (m := 1) v 0)
          (constantGateRule (F := blockExpField (d + 1) n
            (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma)))) := by
    rw [generalBaseTiledStructuredDecisionGateCost, dite_eq_left he14]
  have houtput :
      ∃ V' : PCPPVerifier (CircuitValueInput n) n
          (binaryProofLength
            (blockExpBundleBits (d + 1) n
              (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
            (bundledProofLength
              (blockExpField (d + 1) n
                (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma)) (d + 1))) 1
          (binaryQueryCount
            (blockExpBundleBits (d + 1) n
              (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
            (balancedQueryCount
              (bundledPhysicalGeneralFullQueryCountTiled
                (generalWindowTiledWidth
                  (generalWindowTiledCarrier (d + 1) n
                    (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
                  (generalSamplingSlotUpper n d
                    (blockExpField (d + 1) n
                      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
                    (generalWindowSamplingParam
                      (bsvwEpsilon alpha) (gamma / 2) delta / 2))
                  (gamma / 2 / 4) delta)
                (blockExpField (d + 1) n
                  (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
                (Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2)))
              ⌈4 / (gamma * delta)⌉₊))
          (GeneralTestRandom
            (blockExpField (d + 1) n
              (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
            Y (5 * blockedRouteDimension (d + 1) n) d
            (Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2))
            (nonzeroDirectionPivot direction hdirY))
          (circuitValueLanguage n) delta (1 - (1 - gamma / 3) ^ 2 * delta),
        V'.RobustSoundness
            (spielmanRobustFactorLowerBound * ((1 - gamma / 3) ^ 2 * delta)) ∧
          (∀ (x : CircuitValueInput n)
            (R : GeneralTestRandom
              (blockExpField (d + 1) n
                (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
              Y (5 * blockedRouteDimension (d + 1) n) d
              (Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2))
              (nonzeroDirectionPivot direction hdirY)), Set.Nonempty
            {q | V'.toQueryVerifier.acceptLocal x R q}) ∧
          Nonempty (CircuitPresentation
            (CircuitValueInput n × GeneralTestRandom
              (blockExpField (d + 1) n
                (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
              Y (5 * blockedRouteDimension (d + 1) n) d
              (Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2))
              (nonzeroDirectionPivot direction hdirY))
            (binaryQueryCount
              (blockExpBundleBits (d + 1) n
                (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
              (balancedQueryCount
                (bundledPhysicalGeneralFullQueryCountTiled
                  (generalWindowTiledWidth
                    (generalWindowTiledCarrier (d + 1) n
                      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
                    (generalSamplingSlotUpper n d
                      (blockExpField (d + 1) n
                        (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
                      (generalWindowSamplingParam
                        (bsvwEpsilon alpha) (gamma / 2) delta / 2))
                    (gamma / 2 / 4) delta)
                  (blockExpField (d + 1) n
                    (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
                  (Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2)))
                ⌈4 / (gamma * delta)⌉₊))
            (max
              (binaryQueryCount
                (blockExpBundleBits (d + 1) n
                  (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
                (balancedQueryCount
                  (bundledPhysicalGeneralFullQueryCountTiled
                    (generalWindowTiledWidth
                      (generalWindowTiledCarrier (d + 1) n
                        (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
                      (generalSamplingSlotUpper n d
                        (blockExpField (d + 1) n
                          (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
                        (generalWindowSamplingParam
                          (bsvwEpsilon alpha) (gamma / 2) delta / 2))
                      (gamma / 2 / 4) delta)
                    (blockExpField (d + 1) n
                      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
                    (Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2)))
                  ⌈4 / (gamma * delta)⌉₊))
              (3 + 7 * structuredPhysicalFullBinaryLocalCircuitCost
                (generalWindowTiledWidth
                  (generalWindowTiledCarrier (d + 1) n
                    (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
                  (generalSamplingSlotUpper n d
                    (blockExpField (d + 1) n
                      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
                    (generalWindowSamplingParam
                      (bsvwEpsilon alpha) (gamma / 2) delta / 2))
                  (gamma / 2 / 4) delta)
                ⌈4 / (gamma * delta)⌉₊
                (l := 5 * blockedRouteDimension (d + 1) n) (n := d)
                (h := Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2))
                (blockExpFieldBasis he (d + 1) n)
                (four_le_blockExp_fieldBits (by omega) (d + 1) n)
                (gateRuleInterpolate
                  (canonicalConstantGateNodesOf
                    (constantGateType_card_le_blockExpField_card
                      (by omega) (d + 1) n))
                  (fun v : Fin 4 → ZMod 2 => structuredBinaryBlockEmbedding
                    (blockExpFieldBasis he (d + 1) n)
                    (four_le_blockExp_fieldBits (by omega) (d + 1) n) (m := 1) v 0)
                  (constantGateRule (F := blockExpField (d + 1) n
                    (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))))))
            (PCP.BGHSV04.compositionInnerLang V')) := by
    exact ⟨Vglobal, hglobalSound, hglobalLocal, hglobalPresented⟩
  rw [hqueryEq, ← hcostEq] at houtput
  obtain ⟨Voutput, houtputRobust, houtputLocal, houtputPresented⟩ := houtput
  have hbudget := generalBaseTiledStructuredDecisionGateCost_le_decisionBudget
    (m := d + 1) (inputN := n)
    (fieldExp := baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma)
    (w := generalWindowTiledWidth
      (generalWindowTiledCarrier (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
      (generalSamplingSlotUpper n d
        (blockExpField (d + 1) n
          (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
        (generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta / 2))
      (gamma / 2 / 4) delta)
    (L := ⌈4 / (gamma * delta)⌉₊) (Nat.succ_pos d) he14 hL
  have houtputWithin : CircuitPresentedWithin
      (decisionBudget (3 + 7 * physicalDecisionCostCoefficient)) _ _ _ :=
    ⟨_, Nat.le_max_left _ _, hbudget, houtputPresented⟩
  -- The proof-length and randomness bounds, proved as in
  -- `exists_generalBaseTiledMainConstructExpectedRobust_selection` at the same witnesses
  -- (see `PCP.BGHSV04.General.TiledDummyFree.SizeClauses`).
  have hk₀ : ⌈1 / bsvwEpsilon alpha⌉₊ + 2 ≤ 4 ^ (⌈1 / bsvwEpsilon alpha⌉₊ + 2) :=
    (Nat.lt_pow_self (by norm_num)).le
  have hEpow : 1 + _root_.Codes.Spielman.spielmanECCFamily.expansion ≤
      4 ^ (1 + _root_.Codes.Spielman.spielmanECCFamily.expansion) := (Nat.lt_pow_self (by norm_num)).le
  have hfepow := pow_baseTiledFieldExponent_le_pow_base (m := d + 1)
    (k := ⌈1 / bsvwEpsilon alpha⌉₊ + 2) hm (by omega) n hepsilon0 hgamma0 delta hk₀
  have hwidthpow := baseTiledWidth_le_pow_base (m := d + 1) (n := n)
    (e := baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma) hm hn (by omega)
    hgamma0 hgamma1 hdelta0 hdelta1 hEpow hfepow
  have hbbpow := le_trans (Nat.le_mul_of_pos_left _ hL) hwidthpow
  have hYnat : Fintype.card Y ≤
      Fintype.card (blockExpField (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma)) ^ (d + 1) := by
    exact_mod_cast hcardY
  have hexpsum := exponent_sum_le (m := d + 1) (Nat.succ_pos d)
    (c := baseTiledMainConstructConstant (bsvwEpsilon alpha) alpha c₀)
    (k := 20 * (⌈1 / bsvwEpsilon alpha⌉₊ + 2 + 1) +
      (baseTiledDensityBits (bsvwEpsilon alpha) + 1 + 1))
    (kE := 1 + _root_.Codes.Spielman.spielmanECCFamily.expansion)
    (by unfold baseTiledMainConstructConstant; omega)
  have hexpmul : (20 * (⌈1 / bsvwEpsilon alpha⌉₊ + 2 + 1) +
        (baseTiledDensityBits (bsvwEpsilon alpha) + 1 + 1)) * (d + 1) ≤
      baseTiledMainConstructConstant (bsvwEpsilon alpha) alpha c₀ * (d + 1) :=
    Nat.mul_le_mul_right _ (by unfold baseTiledMainConstructConstant; omega)
  have hproofLen := baseTiled_proofLen_le (m := d + 1) (n := n)
    (e := baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma)
    (c := baseTiledMainConstructConstant (bsvwEpsilon alpha) alpha c₀)
    (bundleBits := blockExpBundleBits (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
    (Nat.succ_pos d) _ hFcard hfepow hbbpow hexpsum
  have hrandcard := baseTiled_randCard_le (d := d) (n := n)
    (e := baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma)
    (c := baseTiledMainConstructConstant (bsvwEpsilon alpha) alpha c₀)
    (nonzeroDirectionPivot direction hdirY) hFcard hYnat hfepow hexpmul
    (Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2))
  refine ⟨binaryProofLength
      (blockExpBundleBits (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
      (bundledProofLength
        (blockExpField (d + 1) n
          (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma)) (d + 1)),
    baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma,
    generalWindowTiledWidth
      (generalWindowTiledCarrier (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
      (generalSamplingSlotUpper n d
        (blockExpField (d + 1) n
          (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
        (generalWindowSamplingParam (bsvwEpsilon alpha) (gamma / 2) delta / 2))
      (gamma / 2 / 4) delta,
    ⌈4 / (gamma * delta)⌉₊ *
      (blockExpBundleBits (d + 1) n
          (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma) +
        eccBlockLength (blockExpBundleBits (d + 1) n
          (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))),
    GeneralTestRandom
      (blockExpField (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon alpha) gamma))
      Y (5 * blockedRouteDimension (d + 1) n) d
      (Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2))
      (nonzeroDirectionPivot direction hdirY), inferInstance,
    nonempty_generalTestRandom _ (by
      have h1 := blockHeight_pos (Nat.succ_pos d) n
      have : 0 < blockedRouteDimension (d + 1) n := Nat.mul_pos (Nat.succ_pos d) h1
      omega),
    1 - (1 - gamma / 3) ^ 2 * delta,
    Nat.mul_pos hL (by omega), by linarith [hrhoOne], by linarith [hrhoPos], rfl,
    hproofLen, hrandcard, ?_,
    ⟨Voutput, houtputRobust, houtputLocal, houtputWithin⟩⟩
  exact baseTiled_queryClause hm hn hepsilon0 hgamma0 hgamma1 hdelta0 hdelta1 hslotle
    (by unfold baseTiledMainConstructConstant; omega)

end

end

end PCP.BGHSV05
