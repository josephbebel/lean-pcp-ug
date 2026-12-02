import PCP.BGHSV04.Bundle.PCPP.CommonEndpoint
import PCP.BGHSV04.Common.Binary.WeightedPCPP

/-!
# Completeness of the bundled §8.2–8.3 verifier

This file proves completeness of the bundled verifier of §8.2–8.3 of Ben-Sasson, Goldreich,
Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*: for a
satisfying assignment of the underlying circuit, the canonical bundled proof makes the local view
accept at every random string. The soundness bound, with the robustness threshold
`bundledPhysicalShortWeightedRobustThresholdValid` (independent of the number of layers `l`), is
in `PCP.BGHSV04.Bundle.PCPP.CommonEndpoint`. The file ends by combining the two into a PCP of
proximity verifier at a fixed circuit (`exists_bundledPhysicalShort_weightedBinaryPCPPVerifier`).

The three ingredients of completeness are

* `structuredCanonical_algebraicTestFieldAccepts_of_legal`, which proves the four algebraic tests
  for the canonical Structured-CktSAT tables at every random string `r`;
* `bundledPhysicalAlgebraicFieldView_n0_eq_algebraicTestFieldView_of_decoded`, which identifies
  the field view of the canonical bundled proof with the unbundled field view at ambient
  dimension one; and
* the same statement for all `r`, instantiated at the re-sampled zero-propagation index
  `r' = ⟨j, i, b, base⟩`, which gives the conjunct of
  `bundledPhysicalAlgebraicZeroPropagationAccepts` over all `(i, b)`: the bundled zero-propagation
  query points depend only on the layer `j` and the base, not on the sampled component or bit.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### Equation (5) at ambient dimension one -/

/-- At ambient dimension one every cyclic shift of Equation (5) is the identity. -/
theorem rightCyclicShiftIterate_ambient_one
    {F : Type*} (k : ℕ) (x : Fin 1 → F) :
    rightCyclicShiftIterate k x = x := by
  have hright : rightCyclicShift (F := F) (m := 1) = id := by
    funext y j
    fin_cases j
    rfl
  change (rightCyclicShift (F := F))^[k] x = x
  rw [hright]
  simp

/-- Consequently the shifted bundle of Equation (5) is the plain bundle at ambient dimension one. -/
theorem bundledPhysicalFieldOracle_ambient_one
    {F : Type*} {l : ℕ} (shiftHeight : ℕ)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (x : Fin 1 → F) :
    bundledPhysicalFieldOracle shiftHeight assignment constraint x =
      bundledFieldOracle assignment constraint x := by
  funext s
  cases s with
  | inl i =>
      simp [bundledPhysicalFieldOracle, bundledFieldOracle,
        rightCyclicShiftIterate_ambient_one]
  | inr q =>
      rcases q with ⟨i, j, b⟩
      simp [bundledPhysicalFieldOracle, bundledFieldOracle,
        rightCyclicShiftIterate_ambient_one]

/-! ### The all-component Robust Zero Propagation Test -/

/-- The paper's Robust Zero Propagation Test checks every component `i` and bit `b` on one random
line. For a canonical bundled oracle this follows from the single-component test applied at the
re-sampled random string `⟨j, i, b, base⟩`: the bundled query points depend only on the layer `j`
and the base, so the same bundle symbols are read. -/
theorem bundledPhysicalAlgebraicZeroPropagation_canonical_of_forall
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l h assignmentDegree constraintDegree : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hfield : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r
        (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge) r))
    (r : AlgebraicTestRandom F Y l 0 h pivot) :
    bundledPhysicalAlgebraicZeroPropagationAccepts pivot constraintDegree nodes r
      (fun q => bundledPhysicalFieldOracle 1 assignment constraint
        (bundledPhysicalAlgebraicPoint direction pivot nodes r
          (Sum.inr (Sum.inr (Sum.inl q))))) := by
  intro i b
  have h4 := (hfield
    { r with zeroLine := ⟨r.zeroLine.1, i, b, r.zeroLine.2.2.2⟩ }).2.2.2.1
  simpa [algebraicTestFieldView, zeroPropagationFieldViewOfRandom,
    zeroPropagationFieldView, bundledPhysicalAlgebraicPoint,
    bundledPhysicalFieldOracle_ambient_one, bundledFieldOracle] using h4

/-! ### The bundled local predicate at a canonical proof -/

/-- The canonical bundled answers satisfy the decoded bundled local predicate whenever the
unbundled field view satisfies the four algebraic tests at every random string. -/
theorem bundledPhysicalAlgebraicBinaryAccepts_canonical_ambient_one
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l h bundleBits assignmentDegree constraintDegree : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hfield : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r
        (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge) r))
    (r : AlgebraicTestRandom F Y l 0 h pivot) :
    bundledPhysicalAlgebraicBinaryAccepts pivot assignmentDegree constraintDegree nodes
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
      (fun q => fieldSymbolEncode hcard
        (bundledPhysicalFieldOracle 1 assignment constraint
          (bundledPhysicalAlgebraicPoint direction pivot nodes r q))) := by
  have hview :
      bundledPhysicalAlgebraicCanonicalFieldView direction pivot nodes nextLayer
          edgeFlag edgeNudge assignment constraint r =
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge) r := by
    funext q
    exact bundledPhysicalAlgebraicFieldView_n0_eq_algebraicTestFieldView_of_decoded
      assignment constraint 1 direction pivot nodes nextLayer edgeFlag edgeNudge r
      (bundledPhysicalFieldOracle 1 assignment constraint) (fun _ => rfl) q
  refine bundledPhysicalAlgebraicBinaryAccepts_canonical hcard direction pivot
    assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge assignment constraint
    edgeRule₀ edgeRule₁ r ?_ ?_
  · rw [hview]
    exact hfield r
  · exact bundledPhysicalAlgebraicZeroPropagation_canonical_of_forall direction pivot nodes
      nextLayer edgeNudge edgeRule₀ edgeRule₁ assignment constraint hfield r

/-! ### The Proximity branch at a canonical bundled proof -/

/-- The bundled Proximity test differs from the unbundled one (`structuredProximityAccepts`) only
in that a line answer must decode to a whole bundle symbol whose layer-zero assignment coordinate
is the claimed low-degree value. For a canonical bundled oracle that coordinate is the layer-zero
assignment, so the same univariate restriction `p` and the same input readback work. -/
theorem bundledPhysicalProximityAccepts_canonical
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ bundleBits))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (p : Polynomial F)
    (hp : p.natDegree ≤ degreeBound)
    (hvalue : ∀ t : F,
      assignment ⟨0, hl⟩ (canonicalLinePoint direction pivot r.lowLine t) = p.eval t)
    (hinput : ∀ (i : proximityInputSlot direction pivot r.lowLine assignmentPoint) (t : F),
      assignmentPoint i.1 = canonicalLinePoint direction pivot r.lowLine t →
        ∃ b : Fin 2,
          structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) = binaryFieldValue b ∧
            input i.1 = binarySymbolEncode hbits b) :
    bundledPhysicalProximityAccepts basis hh4 hl assignmentPoint hbits degreeBound
      direction pivot r.lowLine
      (fun q => bundledPhysicalShortCanonicalView hcard nodes direction pivot assignment
        constraint assignmentPoint input r (Sum.inr q)) := by
  refine ⟨p, hp, ?_, ?_⟩
  · intro t
    refine ⟨bundledPhysicalFieldOracle 1 assignment constraint
      (canonicalLinePoint direction pivot r.lowLine t), fieldSymbolDecode_encode hcard _, ?_⟩
    rw [bundledPhysicalFieldOracle_ambient_one]
    simpa using hvalue t
  · intro i t hpoint
    exact hinput i t hpoint

/-! ### The full bundled local view at a canonical proof -/

/-- The canonical bundled local view satisfies the complete §8.3 local predicate. -/
theorem bundledPhysicalShortAccepts_canonical
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ bundleBits))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hfield : ∀ r' : AlgebraicTestRandom F Y l 0 h pivot,
      algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r'
        (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge) r'))
    (hprox : bundledPhysicalProximityAccepts basis hh4 hl assignmentPoint hbits degreeBound
      direction pivot r.lowLine
      (fun q => bundledPhysicalShortCanonicalView hcard nodes direction pivot assignment
        constraint assignmentPoint input r (Sum.inr q))) :
    bundledPhysicalShortAccepts basis hh4 hl assignmentPoint hbits assignmentDegree
      constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r
      (bundledPhysicalShortCanonicalView hcard nodes direction pivot assignment
        constraint assignmentPoint input r) :=
  ⟨bundledPhysicalAlgebraicBinaryAccepts_canonical_ambient_one hcard direction pivot
      nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint hfield r,
    hprox⟩

/-! ### Completeness of the mixed-alphabet bundled verifier -/

/-- The canonical bundled proof, each symbol written as its `bundleBits` bits (`symbolBits` of
`bundledPhysicalBinaryProof`). -/
def bundledPhysicalShortCanonicalBits
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {l bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F) :
    Fin (bundledProofLength F 1) → Fin bundleBits → Bool :=
  fun q => symbolBits (bundledPhysicalBinaryProof hcard 1 assignment constraint q)

/-- **Perfect completeness of the bundled §8.2–8.3 verifier.**

The canonical bundled proof makes the mixed-alphabet bundled verifier accept at every random
string, given the four algebraic tests at every random string and the Proximity test at every
low-degree line. -/
theorem bundledPhysicalShortSymbolQueryVerifier_accepts_canonical
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (y : Fin K → Bool)
    (hfield : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r
        (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge) r))
    (hprox : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      bundledPhysicalProximityAccepts basis hh4 hl assignmentPoint hbits degreeBound
        direction pivot r.lowLine
        (fun q => bundledPhysicalShortCanonicalView hcard nodes direction pivot assignment
          constraint assignmentPoint (fun i => boolSymbol hbits (y i)) r (Sum.inr q)))
    (r : AlgebraicTestRandom F Y l 0 h pivot) :
    (bundledPhysicalShortSymbolQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint).accepts () y
      (bundledPhysicalShortCanonicalBits hcard assignment constraint) r := by
  classical
  rw [bundledPhysicalShortSymbolQueryVerifier, symbolQueryLift_accepts_iff]
  have hcombine :
      Fin.append (fun i => boolSymbol hbits (y i))
          (fun q => Fin.ofBits
            (bundledPhysicalShortCanonicalBits hcard assignment constraint q)) =
        Fin.append (fun i => boolSymbol hbits (y i))
          (bundledPhysicalBinaryProof hcard 1 assignment constraint) := by
    funext q
    induction q using Fin.addCases with
    | left i => simp
    | right j => simp [bundledPhysicalShortCanonicalBits, ofBits_symbolBits]
  rw [hcombine]
  exact bundledPhysicalShortQueryVerifier_accepts_canonical basis hh4 hl assignmentPoint hinj
    hcard hbits nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
    assignment constraint (fun i => boolSymbol hbits (y i)) r
    (bundledPhysicalShortAccepts_canonical basis hh4 hl assignmentPoint hbits hcard nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
      (fun i => boolSymbol hbits (y i)) r hfield (hprox r))

/-! ### The Structured-CktSAT tables at `m = 1`

The two definitions below are the canonical §6.2 tables of the Structured-CktSAT instance obtained
from a satisfying assignment `σ`; they are the `assignment`/`constraint` pair the bundled oracle
stores. -/

/-- The canonical layer-assignment table (`Ã_i` evaluated at ambient points). -/
noncomputable def bundledCanonicalAssignment
    {nNodes nVars : ℕ} (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (σ : Fin nVars → Bool) (hN : 5 ≤ RouteDimension C) :
    Fin (5 * RouteDimension C) → (Fin 1 → F) → F :=
  fun j x => MvPolynomial.aeval x
    (structuredAssignmentInterpolants basis hh4 hh
      (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)) j)

/-- The canonical propagated constraint table (`P_{i,j,b}`). -/
noncomputable def bundledCanonicalConstraint
    {nNodes nVars : ℕ} (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (σ : Fin nVars → Bool) (hN : 5 ≤ RouteDimension C) :
    Fin (5 * RouteDimension C) → Fin 2 → Fin 2 → (Fin 1 → F) → F :=
  fun j' k b x => structuredConstraintFamily (structuredHNodes basis hh)
    (structuredCanonicalConstraint₀ basis hh4 hh (by omega) (by omega)
      (canonicalConstantGateNodesOf hGateCard) (constantGateRule (F := F))
      (canonicalConstantGateTable C hN)
      (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)))
    (structuredCanonicalConstraint₁ basis hh4 hh (by omega) (by omega)
      (canonicalConstantGateNodesOf hGateCard) (constantGateRule (F := F))
      (canonicalConstantGateTable C hN)
      (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN))) j' k b x

/-- The canonical tables pass the four algebraic tests at every random string.

This is `structuredCanonical_algebraicTestFieldAccepts_of_legal` transported to the neighbour maps
`Γ̃_{i,0} = edgeIdentityNeighbor`, `Γ̃_{i,1} = edgeNudgeNeighbor (bundledPhysicalEdgeBasisNudge …)`
of the bundled Edge test (`structuredNeighborOneAt_eq_edgeNudgeNeighbor`). -/
theorem bundledCanonical_algebraicTestFieldAccepts
    {nNodes nVars : ℕ} (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f assignmentDegree constraintDegree : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (hN : 5 ≤ RouteDimension C)
    (σ : Fin nVars → Bool)
    (houtput : (fanoutCircuit C).eval σ (fanoutCircuit C).output = true)
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hassignment : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ assignmentDegree)
    (hconstraint : ∀ (_i : Fin (5 * RouteDimension C)) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            (1 * Fintype.card (Fin (RouteDimension C) → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card (Fin (RouteDimension C) → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin (RouteDimension C) → ZMod 2) - 1) ≤ constraintDegree)
    (r : AlgebraicTestRandom F Y (5 * RouteDimension C) 0
      (Fintype.card (Fin (RouteDimension C) → ZMod 2)) pivot) :
    algebraicTestFieldAccepts pivot assignmentDegree constraintDegree
      (structuredHNodes basis hh)
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F)))
        (structuredGateInterpolants basis hh (canonicalConstantGateNodesOf hGateCard)
          (canonicalConstantGateTable C hN)))
      r
      (algebraicTestFieldView
        (bundledCanonicalAssignment C basis hh4 hh σ hN)
        (bundledCanonicalConstraint C basis hh4 hh hGateCard σ hN)
        direction pivot (structuredHNodes basis hh)
        (fun j => wrappedDeBruijnLayerSuccessor (by omega) j)
        edgeIdentityNeighbor
        (edgeNudgeNeighbor
          (bundledPhysicalEdgeBasisNudge (l := 5 * RouteDimension C) basis hh (by omega)))
        r) := by
  have hlegal := canonicalFullGateTable_constantGateLegal (F := F) C hN σ houtput
  have hnudge :
      (fun (j : Fin (5 * RouteDimension C)) (x : Fin 1 → F) =>
          structuredNeighborOneAt basis hh (Nat.succ_pos 0) (by omega) j.1 x) =
        edgeNudgeNeighbor
          (bundledPhysicalEdgeBasisNudge (l := 5 * RouteDimension C) basis hh (by omega)) := by
    funext j
    exact structuredNeighborOneAt_eq_edgeNudgeNeighbor basis hh (by omega) j
  have hmain := structuredCanonical_algebraicTestFieldAccepts_of_legal
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    basis hh4 hh (by omega) (by omega)
    (canonicalConstantGateNodesOf hGateCard)
    (canonicalConstantGateNodesOf_injective hGateCard)
    (constantGateRule (F := F)) (canonicalConstantGateTable C hN)
    (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)) hlegal direction pivot r
    (by simpa using hassignment) (by simpa using hconstraint)
  rw [hnudge] at hmain
  exact hmain

/-- The canonical bundled proof passes the bundled Proximity test on every low-degree line.

The witness univariate polynomial is the same line restriction of the layer-zero assignment
interpolant that `twoIndex_structuredProximityAccepts` uses; the difference is that the line
answer is a whole bundle symbol, whose layer-zero assignment coordinate carries that value. -/
theorem bundledCanonical_proximityAccepts
    {nNodes nVars : ℕ} (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f bundleBits degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (hNF : OneInputNodePerVar C)
    (hN : 5 ≤ RouteDimension C)
    (σ : Fin nVars → Bool)
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (hcard : Fintype.card (bundledProofAlphabet F (5 * RouteDimension C) 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdegree : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ degreeBound)
    (r : AlgebraicTestRandom F Y (5 * RouteDimension C) 0
      (Fintype.card (Fin (RouteDimension C) → ZMod 2)) pivot) :
    bundledPhysicalProximityAccepts basis hh4 (show 0 < 5 * RouteDimension C by omega)
      (twoIndexInputLocation C basis hh hNF) hbits degreeBound direction pivot r.lowLine
      (fun q => bundledPhysicalShortCanonicalView hcard (structuredHNodes basis hh)
        direction pivot
        (bundledCanonicalAssignment C basis hh4 hh σ hN)
        (bundledCanonicalConstraint C basis hh4 hh hGateCard σ hN)
        (twoIndexInputLocation C basis hh hNF)
        (fun i => boolSymbol hbits (σ i)) r (Sum.inr q)) := by
  classical
  rcases canonicalFullRoute_spec C hN with ⟨hdisj, hsource, hzero, _⟩
  let assignmentPolynomial : MvPolynomial (Fin 1) F :=
    structuredAssignmentInterpolants basis hh4 hh
      (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)) ⟨0, by omega⟩
  let p : Polynomial F :=
    canonicalLineRestriction r.lowLine.2.1 (direction r.lowLine.1) assignmentPolynomial
  have hpoly : assignmentPolynomial.totalDegree ≤
      1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) := by
    simpa [assignmentPolynomial, structuredAssignmentInterpolants] using
      (totalDegree_structuredInterpolation_le_card basis hh (fun w =>
        structuredBinaryBlockEmbedding basis hh4 (m := 1)
          ((fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)) ⟨0, by omega⟩
            (structuredBlockFlatten w)) 0))
  have hpdegree : p.natDegree ≤ degreeBound :=
    (canonicalLineRestriction_natDegree_le r.lowLine.2.1 (direction r.lowLine.1)
      assignmentPolynomial).trans (hpoly.trans hdegree)
  refine bundledPhysicalProximityAccepts_canonical basis hh4
    (show 0 < 5 * RouteDimension C by omega) (twoIndexInputLocation C basis hh hNF) hbits hcard
    (structuredHNodes basis hh) direction pivot _ _ _ r p hpdegree ?_ ?_
  · intro t
    exact (canonicalLineRestriction_canonicalLinePoint_eval direction pivot r.lowLine
      assignmentPolynomial t).symm
  · intro i t hpoint
    exact twoIndexInput_proximityInputAgreement C basis hh4 hh hNF σ hN
      (canonicalFullEdge C hN) hdisj hsource hzero hbits
      (fun i => boolSymbol hbits (σ i)) (fun _ => rfl) direction pivot r.lowLine
      (fun q => bundledPhysicalShortCanonicalView hcard (structuredHNodes basis hh)
        direction pivot
        (bundledCanonicalAssignment C basis hh4 hh σ hN)
        (bundledCanonicalConstraint C basis hh4 hh hGateCard σ hN)
        (twoIndexInputLocation C basis hh hNF)
        (fun i => boolSymbol hbits (σ i)) r (Sum.inr q))
      (fun _ => rfl) i t hpoint

/-- **Perfect completeness of the bundled verifier at a satisfying assignment.**

For a circuit `C` satisfied by `σ`, the canonical bundled proof makes the mixed-alphabet bundled
§8.3 verifier accept at every random string. The tables `assignment`/`constraint` that are
parameters of the verifier do not affect acceptance (they only fix its `validProof` relation), so
they are arbitrary here, as in the soundness bound, which quantifies over all decoded tables. -/
theorem bundledPhysicalShort_canonical_completeness
    {nNodes nVars : ℕ} (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (hNF : OneInputNodePerVar C)
    (hN : 5 ≤ RouteDimension C)
    (σ : Fin nVars → Bool)
    (houtput : (fanoutCircuit C).eval σ (fanoutCircuit C).output = true)
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (hcard : Fintype.card (bundledProofAlphabet F (5 * RouteDimension C) 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hassignment : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ assignmentDegree)
    (hdegree : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ degreeBound)
    (hconstraint : ∀ (_i : Fin (5 * RouteDimension C)) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            (1 * Fintype.card (Fin (RouteDimension C) → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card (Fin (RouteDimension C) → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin (RouteDimension C) → ZMod 2) - 1) ≤ constraintDegree)
    (assignment : Fin (5 * RouteDimension C) → (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension C) → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (r : AlgebraicTestRandom F Y (5 * RouteDimension C) 0
      (Fintype.card (Fin (RouteDimension C) → ZMod 2)) pivot) :
    (bundledPhysicalShortSymbolQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 (show 0 < 5 * RouteDimension C by omega)
      (twoIndexInputLocation C basis hh hNF)
      (twoIndexInputLocation_injective C basis hh hNF) hcard hbits
      (structuredHNodes basis hh) direction pivot
      (fun j => wrappedDeBruijnLayerSuccessor (show 0 < 5 * RouteDimension C by omega) j)
      (bundledPhysicalEdgeLineFlag (RouteDimension C)
        (fun j => wrappedDeBruijnLayerSuccessor (show 0 < 5 * RouteDimension C by omega) j))
      (bundledPhysicalEdgeBasisNudge (l := 5 * RouteDimension C) basis hh (by omega))
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F)))
        (structuredGateInterpolants basis hh (canonicalConstantGateNodesOf hGateCard)
          (canonicalConstantGateTable C hN)))
      assignment constraint).accepts () σ
      (bundledPhysicalShortCanonicalBits hcard
        (bundledCanonicalAssignment C basis hh4 hh σ hN)
        (bundledCanonicalConstraint C basis hh4 hh hGateCard σ hN)) r :=
  bundledPhysicalShortSymbolQueryVerifier_accepts_canonical basis hh4
    (show 0 < 5 * RouteDimension C by omega)
    (twoIndexInputLocation C basis hh hNF)
    (twoIndexInputLocation_injective C basis hh hNF) hcard hbits
    (structuredHNodes basis hh) direction pivot
    (fun j => wrappedDeBruijnLayerSuccessor (show 0 < 5 * RouteDimension C by omega) j)
    (bundledPhysicalEdgeLineFlag (RouteDimension C)
      (fun j => wrappedDeBruijnLayerSuccessor (show 0 < 5 * RouteDimension C by omega) j))
    (bundledPhysicalEdgeBasisNudge (l := 5 * RouteDimension C) basis hh (by omega))
    (structuredEdgeRule₀ basis hh4)
    (structuredEdgeRule₁
      (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
        (fun v : Fin 4 → ZMod 2 =>
          structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
        (constantGateRule (F := F)))
      (structuredGateInterpolants basis hh (canonicalConstantGateNodesOf hGateCard)
        (canonicalConstantGateTable C hN)))
    (bundledCanonicalAssignment C basis hh4 hh σ hN)
    (bundledCanonicalConstraint C basis hh4 hh hGateCard σ hN) σ
    (fun r' => bundledCanonical_algebraicTestFieldAccepts C basis hh4 hh hN σ houtput hGateCard
      direction pivot hassignment hconstraint r')
    (fun r' => bundledCanonical_proximityAccepts C basis hh4 hh hNF hN σ hGateCard hcard hbits
      direction pivot hdegree r')
    r

/-! ### The five-way form of the soundness bound

`bundledPhysicalShort_weightedBinaryDistance_avg_ge_of_common` uses the six-way threshold, whose
extra branch `badThreshold = factor * beta` only certifies that one of the queried positions must
change and is therefore `O(1/|F|)`. When the bundle alphabet has exactly `2 ^ bundleBits` elements
no queried proof block is malformed, and the robustness bound is the five-way minimum
`bundledPhysicalShortWeightedRobustThresholdValid`, of order `min(ε, δ)` and independent of `l`.
The proof is the same, with `bundledPhysicalShort_weightedBinaryDistance_avg_ge_of_fiveWay` in place
of `bundledPhysicalShort_weightedBinaryDistance_avg_ge_of_sixWay`. -/

set_option maxHeartbeats 60000000 in
/-- **The five-way soundness bound in the Common case.** For a binary proof `z` whose input part
`W` is `inputFarDelta`-far from the language, under the Common-case hypotheses and `hcardEq`, the
threshold `bundledPhysicalShortWeightedRobustThresholdValid` is at most the expected binary local
distance to acceptance of the weighted bundled verifier at the circuit `X`. -/
theorem bundledPhysicalShort_validWeightedBinaryDistance_avg_ge_of_common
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
    -- Hypotheses of `bundledPhysicalShort_weightedBinaryDistance_avg_ge_of_fiveWay` not implied by
    -- the Common-case hypotheses above: the decoded tables of the verifier (arbitrary), the size
    -- of the bundle alphabet, positive repeat counts and `bundleBits`, and the bound
    -- `constraintDegree / |F| ≤ ε`.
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
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hcardEq : Fintype.card
        (bundledProofAlphabet F (5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) = 2 ^ bundleBits) :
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
    bundledPhysicalShortWeightedRobustThresholdValid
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
  exact bundledPhysicalShort_weightedBinaryDistance_avg_ge_of_fiveWay
    basis hh4 hlX (commonTwoIndexInputPoint basis hBf hB X)
    (commonTwoIndexInputPoint_injective basis hBf hB X) hcard hcardEq hbits hn hInput hProof hA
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

/-! ### The bundled `PCPPVerifier`

Combining completeness (`bundledPhysicalShort_canonical_completeness`) with the soundness bound
`bundledPhysicalShort_validWeightedBinaryDistance_avg_ge_of_common` gives a PCP of proximity for
Circuit Value at a fixed circuit `X`, with proximity parameter `inputFarDelta`, soundness error
`1 - rho` and robust soundness `rho`.

The explicit input is `Unit` because the bundled verifier's query pattern is built from data that
depends on `X` (the layer count `5 · RouteDimension D`, the interpolation nodes, the gate
interpolants). The single verifier `PCPPVerifier (CircuitValueInput n) …` for all circuits is built
in `PCP.BGHSV04.Bundle.PCPP.Uniform`. -/
set_option maxHeartbeats 60000000 in
/-- **The bundled PCPP verifier at a fixed circuit.** If `rho` is at most
`bundledPhysicalShortWeightedRobustThresholdValid`, there is a PCP of proximity verifier for the
circuit `X` (explicit input `Unit`), with proximity parameter `inputFarDelta`, soundness error
`1 - rho` and robust soundness `rho`, at the factorial query count. -/
theorem exists_bundledPhysicalShort_weightedBinaryPCPPVerifier
    {n B f bundleBits assignmentDegree constraintDegree repairDegree inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta lambda rho : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (X : CircuitValueInput n)
    (hn : 0 < n)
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
    (assignment : Fin (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hcard : Fintype.card
        (bundledProofAlphabet F (5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) ≤ 2 ^ bundleBits)
    (hcardEq : Fintype.card
        (bundledProofAlphabet F (5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) = 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hassignmentDegree : 1 * Fintype.card
      (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        assignmentDegree)
    (hrepairDegree : 1 * Fintype.card
      (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        repairDegree)
    (hconstraintDegree : ∀ (_i : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2))) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            (1 * Fintype.card
              (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card
              (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))) +
        (j : ℕ) * (Fintype.card
          (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) - 1) ≤
        constraintDegree)
    (hthreshold : rho ≤ bundledPhysicalShortWeightedRobustThresholdValid
      (F := F)
      (K := n)
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (h := Fintype.card
        (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
      (bundleBits := bundleBits) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)) :
    ∃ V : PCPPVerifier Unit n
        (binaryProofLength bundleBits (bundledProofLength F 1)) 1
        (binaryQueryCount bundleBits
          (weightedQueryCount
            (factorialQueryCount (bundledPhysicalShortQueryCount F

              (Fintype.card
                (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))))
            inputRepeat proofRepeat))
        (AlgebraicTestRandom F Y
          (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 0
          (Fintype.card
            (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2)) pivot)
        (fun _ W => circuitValueLanguage n X W) inputFarDelta (1 - rho),
      V.RobustSoundness rho := by
  classical
  set D := inputPaddedTranslatedCircuit X.2.1 X.1.2 with hD
  set hX := RouteDimension D with hXdef
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  have hXf : hX ≤ f := hXle.trans hBf
  have hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  have hN : 5 ≤ hX := commonTwoIndexRouteDimension_ge_five X
  have hNF : OneInputNodePerVar D := commonTwoIndexOneInputNodePerVar X
  have hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F :=
    (constantGateType_card_le_common (n := n)).trans hGateCardCommon
  have hbits : 2 ≤ 2 ^ bundleBits := by
    have h1 : (2 : ℕ) ^ 1 ≤ 2 ^ bundleBits := Nat.pow_le_pow_right (by norm_num) hA
    simpa using h1
  have hProofLen : 0 < bundledProofLength F 1 := by
    rw [bundledProofLength_eq]
    simpa using (Fintype.card_pos : 0 < Fintype.card F)
  have : Nonempty (AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot) :=
    algebraicTestRandom_zero_nonempty pivot hlX
  let MV := bundledPhysicalShortSymbolQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := repairDegree) basis hh4 hlX (commonTwoIndexInputPoint basis hBf hB X)
    (commonTwoIndexInputPoint_injective basis hBf hB X) hcard hbits
    (structuredHNodes basis hXf) direction pivot
    (fun j => wrappedDeBruijnLayerSuccessor hlX j)
    (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
    (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
    (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
    (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint
  let WV := exactWeightedMixedQueryVerifier MV hn hProofLen hInput hProof
  let Q := bundledPhysicalShortWeightedBinaryQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := repairDegree) basis hh4 hlX (commonTwoIndexInputPoint basis hBf hB X)
    (commonTwoIndexInputPoint_injective basis hBf hB X) hcard hbits hA hn hProofLen
    hInput hProof (structuredHNodes basis hXf) direction pivot
    (fun j => wrappedDeBruijnLayerSuccessor hlX j)
    (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
    (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
    (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
    (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint
  -- The expected-robustness bound, used for both `soundness` and `RobustSoundness`.
  have hdist : ∀ (W : ImplicitInput n 1),
      IsFarFromLanguage (circuitValueLanguage n) X W inputFarDelta →
      ∀ π : Fin (binaryProofLength bundleBits (bundledProofLength F 1)) → Fin (2 ^ 1),
      rho ≤ Probability.avg (fun r : AlgebraicTestRandom F Y (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2)) pivot =>
        binaryLocalDistToAccept WV hA () (combineProof W π) r) := by
    intro W hfar π
    have hinputZ : ∀ i : Fin n,
        eccBoolToFinTwo (binaryExtractInput (combineProof W π) i) = W i := by
      intro i
      unfold binaryExtractInput combineProof
      rw [Fin.append_left]
      simp
    have hbound := bundledPhysicalShort_validWeightedBinaryDistance_avg_ge_of_common
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (lambda := lambda) (repairDegree := repairDegree)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hBf hB hGateCardCommon X W hfar hn (combineProof W π) hinputZ direction pivot
      hdir hsmall hlambda hsamplingDelta hε hinput_lt hinput_le_one hdegree_param hcardRepair
      hassignRepair hparam hproof_param hresDegree₀ hresDegree₁ assignment constraint hcard hA
      hInput hProof hroot hcardEq
    exact le_trans hthreshold (by simpa [MV, WV] using hbound)
  refine ⟨{
    toQueryVerifier := Q
    completeness := ?_
    soundness := ?_ }, ?_⟩
  · intro _ W hW
    have hσ : ∀ i : Fin n, eccBoolToFinTwo (eccFinTwoToBool (W i)) = W i := by
      intro i
      simp
    have hdec : ∀ j : Fin (2 ^ 1), eccFinTwoToBool j = decide (j = 1) := by decide
    have hsat : X.2.1.satByInput
        (fun i => (fun j => eccFinTwoToBool (W j)) (Fin.castLE X.1.2 i)) := by
      refine cast (congrArg _ ?_) hW
      funext i
      exact (hdec (W (Fin.castLE X.1.2 i))).symm
    have hDval : D.eval (fun j => eccFinTwoToBool (W j)) D.output = true := by
      calc
        D.eval (fun j => eccFinTwoToBool (W j)) D.output =
            X.2.1.value
              (fun i => (fun j => eccFinTwoToBool (W j)) (Fin.castLE X.1.2 i)) X.2.1.output := by
          simpa [hD] using
            (inputPaddedTranslatedCircuit_eval_of_input X.2.1 X.1.2
              (fun j => eccFinTwoToBool (W j)))
        _ = true := by
          simpa [PCP.Circuit.satByInput] using hsat
    have houtput : (fanoutCircuit D).eval (fun j => eccFinTwoToBool (W j))
        (fanoutCircuit D).output = true := by
      rw [fanoutCircuit_preserves_function]
      exact hDval
    refine ⟨augmentedBinaryProof bundleBits (bundledProofLength F 1)
      (bundledPhysicalShortCanonicalBits hcard
        (bundledCanonicalAssignment D basis hh4 hXf (fun j => eccFinTwoToBool (W j)) hN)
        (bundledCanonicalConstraint D basis hh4 hXf hGateCard
          (fun j => eccFinTwoToBool (W j)) hN)), ?_⟩
    intro R
    have hsymbol := bundledPhysicalShort_canonical_completeness D basis hh4 hXf hNF hN
      (fun j => eccFinTwoToBool (W j)) houtput hGateCard hcard hbits direction pivot
      hassignmentDegree hrepairDegree hconstraintDegree assignment constraint R
    have hacc :=
      (bundledPhysicalShortWeightedBinaryQueryVerifier_accepts_augmented_iff
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := repairDegree) basis hh4 hlX (commonTwoIndexInputPoint basis hBf hB X)
        (commonTwoIndexInputPoint_injective basis hBf hB X) hcard hbits hA hn hProofLen
        hInput hProof (structuredHNodes basis hXf) direction pivot
        (fun j => wrappedDeBruijnLayerSuccessor hlX j)
        (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
        (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
        (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
        (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint
        (fun j => eccFinTwoToBool (W j))
        (bundledPhysicalShortCanonicalBits hcard
          (bundledCanonicalAssignment D basis hh4 hXf (fun j => eccFinTwoToBool (W j)) hN)
          (bundledCanonicalConstraint D basis hh4 hXf hGateCard
            (fun j => eccFinTwoToBool (W j)) hN)) R).2 hsymbol
    have horacle : binaryAugmentedOracle (fun j => eccFinTwoToBool (W j))
          (bundledPhysicalShortCanonicalBits hcard
            (bundledCanonicalAssignment D basis hh4 hXf (fun j => eccFinTwoToBool (W j)) hN)
            (bundledCanonicalConstraint D basis hh4 hXf hGateCard
              (fun j => eccFinTwoToBool (W j)) hN)) =
        combineProof W (augmentedBinaryProof bundleBits (bundledProofLength F 1)
          (bundledPhysicalShortCanonicalBits hcard
            (bundledCanonicalAssignment D basis hh4 hXf (fun j => eccFinTwoToBool (W j)) hN)
            (bundledCanonicalConstraint D basis hh4 hXf hGateCard
              (fun j => eccFinTwoToBool (W j)) hN))) := by
      funext q
      induction q using Fin.addCases with
      | left i => simp [binaryAugmentedOracle, combineProof]
      | right j => simp [binaryAugmentedOracle, combineProof]
    rw [horacle] at hacc
    exact hacc
  · rintro ⟨⟩ W hfar π
    exact binaryProofQueryVerifier_acceptanceProb_le_one_sub_of_avg_localDist
      (V := WV) hA () (combineProof W π) (hdist W hfar π)
  · rintro ⟨⟩ W hfar π
    exact hdist W hfar π

end

end
end PCP.BGHSV04
