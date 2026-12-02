import PCP.BGHSV04.Fanout.ProximityReadback
import PCP.BGHSV04.Verifier.CarrierAssembly

/-!
# Completeness of the short query verifier for the two-index instance

For the `m = 1` Structured-CktSAT table of a two-index circuit, this file writes down the honest
local view of the short query verifier and proves that it is accepted.  The four algebraic tests
read the canonical interpolants and propagated constraints, while the proximity test reads the
same layer-zero interpolant together with the locations of the input nodes.  The main result,
`exists_twoIndex_shortQueryTestVerifier_completeness`, says that a satisfiable circuit has a proof
accepted on every random string.
-/

namespace PCP.BGHSV04.TwoIndex
namespace FanoutCircuit

open Classical
open PCP.MRLowDegree
open PCP.BGHSV04
open FanoutPadding
open FanoutRoute

noncomputable section

variable {nNodes nVars : ℕ}
variable (C : Circuit nNodes nVars)

/-- The honest local view of the short query verifier on randomness `r`: algebraic-test queries
read the encoded field values of the canonical assignment interpolants and constraint polynomials,
and proximity queries read `twoIndexProximityView`. -/
def twoIndexShortQueryView
    {F : Type} {Y Gate : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (hhh : 0 < RouteDimension C) (hl : 0 < 5 * RouteDimension C)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin (5 * RouteDimension C) →
      (Fin (1 * RouteDimension C) → ZMod 2) → Gate)
    (assignmentTable : Fin (5 * RouteDimension C) →
      (Fin (1 * RouteDimension C) → ZMod 2) → (Fin 4 → ZMod 2))
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (r : AlgebraicTestRandom F Y (5 * RouteDimension C) 0
      (Fintype.card (Fin (RouteDimension C) → ZMod 2)) pivot)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hNF : OneInputNodePerVar C)
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (input : Fin nVars → Fin (2 ^ answerBits))
    (q : shortQuerySlotOfRandom (twoIndexInputLocation C basis hh hNF)
      direction pivot r) : Fin (2 ^ answerBits) :=
  match q with
  | Sum.inl q =>
      fieldSymbolEncode hcard
        (algebraicTestFieldView
          (fun j x => MvPolynomial.aeval x
            (structuredAssignmentInterpolants basis hh4 hh assignmentTable j))
          (fun j' k b x => structuredConstraintFamily (structuredHNodes basis hh)
            (structuredCanonicalConstraint₀ basis hh4 hh hhh hl gateNodes rule
              gateTable assignmentTable)
            (structuredCanonicalConstraint₁ basis hh4 hh hhh hl gateNodes rule
              gateTable assignmentTable) j' k b x)
          direction pivot (structuredHNodes basis hh)
          (fun j => wrappedDeBruijnLayerSuccessor hl j)
          (fun _ x => x)
          (fun j x => structuredNeighborOneAt basis hh (Nat.succ_pos 0) hhh j.1 x)
          r q)
  | Sum.inr q =>
      twoIndexProximityView C basis hh4 hh σ hN edge hcard hNF direction pivot r.lowLine input q

/-- The honest proof oracle: the input symbols followed by the binary encoding of the canonical
assignment interpolants and constraint polynomials. -/
def twoIndexShortProof
    {F : Type} {Gate : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {f answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (hhh : 0 < RouteDimension C) (hl : 0 < 5 * RouteDimension C)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin (5 * RouteDimension C) →
      (Fin (1 * RouteDimension C) → ZMod 2) → Gate)
    (assignmentTable : Fin (5 * RouteDimension C) →
      (Fin (1 * RouteDimension C) → ZMod 2) → (Fin 4 → ZMod 2))
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (input : Fin nVars → Fin (2 ^ answerBits)) :
    Fin (nVars + proofOracleLength F (5 * RouteDimension C) 1) →
      Fin (2 ^ answerBits) :=
  combineProof input
    (bundledBinaryProof hcard
      (fun j x => MvPolynomial.aeval x
        (structuredAssignmentInterpolants basis hh4 hh assignmentTable j))
      (fun j' k b x => structuredConstraintFamily (structuredHNodes basis hh)
        (structuredCanonicalConstraint₀ basis hh4 hh hhh hl gateNodes rule
          gateTable assignmentTable)
        (structuredCanonicalConstraint₁ basis hh4 hh hhh hl gateNodes rule
          gateTable assignmentTable) j' k b x))

set_option maxHeartbeats 600000 in
/-- The honest local view `twoIndexShortQueryView` of a legal Structured-CktSAT table, with input
symbols encoding `σ`, satisfies `shortQueryAccepts`, provided the degree parameters are large
enough. -/
theorem twoIndex_shortQueryAccepts
    {F : Type} {Y Gate : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (hhh : 0 < RouteDimension C) (hl : 0 < 5 * RouteDimension C)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (hgate : Set.InjOn gateNodes (Set.univ : Set Gate))
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin (5 * RouteDimension C) →
      (Fin (1 * RouteDimension C) → ZMod 2) → Gate)
    (assignmentTable : Fin (5 * RouteDimension C) →
      (Fin (1 * RouteDimension C) → ZMod 2) → (Fin 4 → ZMod 2))
    (hlegal : structuredCktSatLegal (m := 1) (by decide) hhh hl rule gateTable assignmentTable)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (r : AlgebraicTestRandom F Y (5 * RouteDimension C) 0
      (Fintype.card (Fin (RouteDimension C) → ZMod 2)) pivot)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hassignment : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ assignmentDegree)
    (hdegree : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ degreeBound)
    (hconstraint : ∀ (_i : Fin (5 * RouteDimension C)) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            (1 * Fintype.card (Fin (RouteDimension C) → ZMod 2))
        else
          ((Fintype.card Gate - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card (Fin (RouteDimension C) → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin (RouteDimension C) → ZMod 2) - 1) ≤ constraintDegree)
    (hNF : OneInputNodePerVar C)
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (hbits : 2 ≤ 2 ^ answerBits)
    (input : Fin nVars → Fin (2 ^ answerBits))
    (hinput : ∀ i, input i = binarySymbolEncode hbits (if σ i then 1 else 0)) :
    shortQueryAccepts basis hh4 (twoIndexInputLocation C basis hh hNF) hbits
      assignmentDegree constraintDegree degreeBound (structuredHNodes basis hh) direction pivot
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate gateNodes
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
        (structuredGateInterpolants basis hh gateNodes gateTable)) r
      (twoIndexShortQueryView C basis hh4 hh hhh hl gateNodes rule gateTable assignmentTable
        direction pivot r hcard hNF σ hN edge input) := by
  unfold shortQueryAccepts
  constructor
  · simpa [twoIndexShortQueryView] using
      (structuredCanonical_algebraicTestBinaryAccepts_of_legal basis hh4 hh hhh hl
        gateNodes hgate rule gateTable assignmentTable hlegal direction pivot r hcard hassignment
        hconstraint)
  · simpa [twoIndexShortQueryView] using
      (twoIndex_structuredProximityAccepts C basis hh4 hh hNF σ hN edge hdisj hsource hzeroSource
        hbits hcard input hinput direction pivot r.lowLine
        hdegree)

theorem twoIndex_shortQueryCanonicalReadback
    {F : Type} {Y Gate : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (hhh : 0 < RouteDimension C) (hl : 0 < 5 * RouteDimension C)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin (5 * RouteDimension C) →
      (Fin (1 * RouteDimension C) → ZMod 2) → Gate)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (r : AlgebraicTestRandom F Y (5 * RouteDimension C) 0
      (Fintype.card (Fin (RouteDimension C) → ZMod 2)) pivot)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hNF : OneInputNodePerVar C)
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (input : Fin nVars → Fin (2 ^ answerBits))
    (q : shortQuerySlotOfRandom (twoIndexInputLocation C basis hh hNF)
      direction pivot r) :
    twoIndexShortProof (C := C) (F := F) (Gate := Gate) basis hh4 hh hhh hl
      gateNodes rule gateTable (fullAssignmentTableBlock C σ hN edge) hcard input
      (shortQueryPositionOfRandom hl (twoIndexInputLocation C basis hh hNF) direction pivot
        (structuredHNodes basis hh)
        (fun j => wrappedDeBruijnLayerSuccessor hl j)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hh (Nat.succ_pos 0) hhh j.1 x)
        r q) =
      twoIndexShortQueryView C basis hh4 hh hhh hl gateNodes rule gateTable
        (fullAssignmentTableBlock C σ hN edge)
        direction pivot r hcard hNF σ hN edge input q := by
  let assignment : Fin (5 * RouteDimension C) → (Fin 1 → F) → F :=
    fun j x => MvPolynomial.aeval x
      (structuredAssignmentInterpolants basis hh4 hh
        (fullAssignmentTableBlock C σ hN edge) j)
  let constraint : Fin (5 * RouteDimension C) → Fin 2 → Fin 2 → (Fin 1 → F) → F :=
    fun j' k b x => structuredConstraintFamily (structuredHNodes basis hh)
      (structuredCanonicalConstraint₀ basis hh4 hh hhh hl gateNodes rule
        gateTable (fullAssignmentTableBlock C σ hN edge))
      (structuredCanonicalConstraint₁ basis hh4 hh hhh hl gateNodes rule
        gateTable (fullAssignmentTableBlock C σ hN edge)) j' k b x
  cases q with
  | inl q =>
      simpa [twoIndexShortProof, twoIndexShortQueryView, assignment, constraint] using
        (shortQueryCanonicalReadback_algebraic hcard hl
          (twoIndexInputLocation C basis hh hNF) direction pivot (structuredHNodes basis hh)
          (fun j => wrappedDeBruijnLayerSuccessor hl j)
          (fun _ x => x)
          (fun j x => structuredNeighborOneAt basis hh (Nat.succ_pos 0) hhh j.1 x)
          assignment constraint input r q)
  | inr q =>
      convert (shortQueryCanonicalReadback_proximity hcard hl
        (twoIndexInputLocation C basis hh hNF) direction pivot (structuredHNodes basis hh)
        (fun j => wrappedDeBruijnLayerSuccessor hl j)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hh (Nat.succ_pos 0) hhh j.1 x)
        assignment constraint input r q) using 1 <;>
        (cases q <;>
          simp [twoIndexShortProof, twoIndexShortQueryView, twoIndexProximityView,
            assignment, constraint])

set_option maxHeartbeats 600000 in
theorem twoIndex_shortQueryRepeatedAccepts
    {F : Type} {Y Gate : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f answerBits assignmentDegree constraintDegree degreeBound t : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (hhh : 0 < RouteDimension C) (hl : 0 < 5 * RouteDimension C)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (hgate : Set.InjOn gateNodes (Set.univ : Set Gate))
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin (5 * RouteDimension C) →
      (Fin (1 * RouteDimension C) → ZMod 2) → Gate)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (r : AlgebraicTestRandom F Y (5 * RouteDimension C) 0
      (Fintype.card (Fin (RouteDimension C) → ZMod 2)) pivot)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hassignment : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ assignmentDegree)
    (hdegree : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ degreeBound)
    (hconstraint : ∀ (_i : Fin (5 * RouteDimension C)) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            (1 * Fintype.card (Fin (RouteDimension C) → ZMod 2))
        else
          ((Fintype.card Gate - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card (Fin (RouteDimension C) → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin (RouteDimension C) → ZMod 2) - 1) ≤ constraintDegree)
    (hNF : OneInputNodePerVar C)
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hlegal : structuredCktSatLegal (m := 1) (by decide) hhh hl rule gateTable
      (fullAssignmentTableBlock C σ hN edge))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (hbits : 2 ≤ 2 ^ answerBits)
    (input : Fin nVars → Fin (2 ^ answerBits))
    (hinput : ∀ i, input i = binarySymbolEncode hbits (if σ i then 1 else 0))
    (hRepeat :
      Nat.card (shortQuerySlotOfRandom (twoIndexInputLocation C basis hh hNF)
        direction pivot r) * t =
        factorialQueryCount
          (Fintype.card (algebraicQuerySlot F (5 * RouteDimension C) 0
            (Fintype.card (Fin (RouteDimension C) → ZMod 2))) + 2 * Fintype.card F)) :
    shortQueryRepeatedAccepts basis hh4 (twoIndexInputLocation C basis hh hNF)
      (twoIndexInputLocation_injective C basis hh hNF) hbits assignmentDegree constraintDegree
      degreeBound (structuredHNodes basis hh) direction pivot
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate gateNodes
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
        (structuredGateInterpolants basis hh gateNodes gateTable)) r hRepeat
      (fun q =>
        twoIndexShortProof C basis hh4 hh hhh hl gateNodes rule gateTable
          (fullAssignmentTableBlock C σ hN edge) hcard input
          (shortQueryRepeatedPositionOfRandom hl (twoIndexInputLocation C basis hh hNF)
            (twoIndexInputLocation_injective C basis hh hNF) direction pivot
            (structuredHNodes basis hh)
            (fun j => wrappedDeBruijnLayerSuccessor hl j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hh (Nat.succ_pos 0) hhh j.1 x)
            r hRepeat q)) := by
  let hinj : Function.Injective (twoIndexInputLocation C basis hh hNF) :=
    twoIndexInputLocation_injective C basis hh hNF
  let localView :=
    twoIndexShortQueryView C basis hh4 hh hhh hl gateNodes rule gateTable
      (fullAssignmentTableBlock C σ hN edge) direction pivot r hcard hNF σ hN edge input
  have hacc : shortQueryAccepts basis hh4 (twoIndexInputLocation C basis hh hNF) hbits
      assignmentDegree constraintDegree degreeBound (structuredHNodes basis hh) direction pivot
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate gateNodes
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
        (structuredGateInterpolants basis hh gateNodes gateTable)) r localView := by
    dsimp [localView]
    exact twoIndex_shortQueryAccepts C basis hh4 hh hhh hl gateNodes hgate rule gateTable
      (fullAssignmentTableBlock C σ hN edge) hlegal direction pivot r hcard hassignment hdegree
      hconstraint hNF σ hN edge hdisj hsource hzeroSource hbits input hinput
  refine ⟨localView, hacc, ?_⟩
  intro q
  let proof : Fin (nVars + proofOracleLength F (5 * RouteDimension C) 1) →
      Fin (2 ^ answerBits) :=
    twoIndexShortProof C basis hh4 hh hhh hl gateNodes rule gateTable
      (fullAssignmentTableBlock C σ hN edge) hcard input
  calc
    proof (shortQueryRepeatedPositionOfRandom hl (twoIndexInputLocation C basis hh hNF) hinj direction pivot
      (structuredHNodes basis hh)
      (fun j => wrappedDeBruijnLayerSuccessor hl j)
      (fun _ x => x)
      (fun j x => structuredNeighborOneAt basis hh (Nat.succ_pos 0) hhh j.1 x)
      r hRepeat q) =
        shortQueryRepeatedView (twoIndexInputLocation C basis hh hNF) hinj
          direction pivot r hRepeat
          (fun s => proof (shortQueryPositionOfRandom hl (twoIndexInputLocation C basis hh hNF) direction pivot
            (structuredHNodes basis hh)
            (fun j => wrappedDeBruijnLayerSuccessor hl j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hh (Nat.succ_pos 0) hhh j.1 x)
            r s)) q :=
      shortQueryRepeatedLocalView hl (twoIndexInputLocation C basis hh hNF) hinj
        direction pivot (structuredHNodes basis hh)
        (fun j => wrappedDeBruijnLayerSuccessor hl j)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hh (Nat.succ_pos 0) hhh j.1 x)
        r hRepeat proof q
    _ = shortQueryRepeatedView (twoIndexInputLocation C basis hh hNF) hinj
          direction pivot r hRepeat localView q := by
      apply congrArg (fun v => shortQueryRepeatedView (twoIndexInputLocation C basis hh hNF) hinj direction pivot r hRepeat v q)
      funext s
      exact twoIndex_shortQueryCanonicalReadback C basis hh4 hh hhh hl gateNodes rule gateTable
        direction pivot r hcard hNF σ hN edge input s

set_option maxHeartbeats 600000 in
theorem twoIndex_shortQueryTestVerifier_accepts
    {F : Type} {Y Gate : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (hhh : 0 < RouteDimension C) (hl : 0 < 5 * RouteDimension C)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (hgate : Set.InjOn gateNodes (Set.univ : Set Gate))
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin (5 * RouteDimension C) →
      (Fin (1 * RouteDimension C) → ZMod 2) → Gate)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (r : AlgebraicTestRandom F Y (5 * RouteDimension C) 0
      (Fintype.card (Fin (RouteDimension C) → ZMod 2)) pivot)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hassignment : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ assignmentDegree)
    (hdegree : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ degreeBound)
    (hconstraint : ∀ (_i : Fin (5 * RouteDimension C)) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            (1 * Fintype.card (Fin (RouteDimension C) → ZMod 2))
        else
          ((Fintype.card Gate - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card (Fin (RouteDimension C) → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin (RouteDimension C) → ZMod 2) - 1) ≤ constraintDegree)
    (hNF : OneInputNodePerVar C)
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hlegal : structuredCktSatLegal (m := 1) (by decide) hhh hl rule gateTable
      (fullAssignmentTableBlock C σ hN edge))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (hbits : 2 ≤ 2 ^ answerBits)
    (input : Fin nVars → Fin (2 ^ answerBits))
    (hinput : ∀ i, input i = binarySymbolEncode hbits (if σ i then 1 else 0)) :
    (shortQueryTestVerifier hl basis hh4 (twoIndexInputLocation C basis hh hNF)
      (twoIndexInputLocation_injective C basis hh hNF) hbits assignmentDegree constraintDegree
      degreeBound direction pivot (structuredHNodes basis hh)
      (fun j => wrappedDeBruijnLayerSuccessor hl j)
      (fun _ x => x)
      (fun j x => structuredNeighborOneAt basis hh (Nat.succ_pos 0) hhh j.1 x)
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate gateNodes
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
        (structuredGateInterpolants basis hh gateNodes gateTable))).accepts ()
      (twoIndexShortProof C basis hh4 hh hhh hl gateNodes rule gateTable
        (fullAssignmentTableBlock C σ hN edge) hcard input) r := by
  rw [shortQueryTestVerifier_accepts_iff]
  exact twoIndex_shortQueryRepeatedAccepts C basis hh4 hh hhh hl gateNodes hgate rule gateTable
    (direction := direction) (pivot := pivot) r hcard hassignment hdegree hconstraint hNF σ hN edge
    hlegal hdisj hsource hzeroSource hbits input hinput
    (shortQuerySlotOfRandom_repeat_spec (twoIndexInputLocation C basis hh hNF)
      (twoIndexInputLocation_injective C basis hh hNF) direction pivot r)

set_option maxHeartbeats 1200000 in
theorem twoIndex_shortQueryTestVerifier_completeness_of_assignment
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (hNF : OneInputNodePerVar C)
    (hN : 5 ≤ RouteDimension C)
    (σ : Fin nVars → Bool)
    (houtputC : C.eval σ C.output = true)
    (hGateCard : Fintype.card (PaddedGateOf C) ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hassignment : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ assignmentDegree)
    (hdegree : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ degreeBound)
    (hconstraint : ∀ (_i : Fin (5 * RouteDimension C)) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            (1 * Fintype.card (Fin (RouteDimension C) → ZMod 2))
        else
          ((Fintype.card (PaddedGateOf C) - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card (Fin (RouteDimension C) → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin (RouteDimension C) → ZMod 2) - 1) ≤ constraintDegree) :
    ∃ gateNodes : PaddedGateOf C → F,
      Set.InjOn gateNodes (Set.univ : Set (PaddedGateOf C)) ∧
      ∃ gateTable : Fin (5 * RouteDimension C) →
          (Fin (1 * RouteDimension C) → ZMod 2) → PaddedGateOf C,
        ∃ proof : Fin (nVars + proofOracleLength F (5 * RouteDimension C) 1) →
            Fin (2 ^ answerBits),
          (∀ i : Fin nVars,
            proof (Fin.castAdd (proofOracleLength F (5 * RouteDimension C) 1) i) =
              binarySymbolEncode hbits (if σ i then 1 else 0)) ∧
          (∀ r, (shortQueryTestVerifier (by omega) basis hh4
            (twoIndexInputLocation C basis hh hNF)
            (twoIndexInputLocation_injective C basis hh hNF) hbits assignmentDegree
            constraintDegree degreeBound direction pivot (structuredHNodes basis hh)
            (fun j => wrappedDeBruijnLayerSuccessor (by omega) j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hh (Nat.succ_pos 0) (by omega) j.1 x)
            (structuredEdgeRule₀ basis hh4)
            (structuredEdgeRule₁
              (gateRuleInterpolate gateNodes
                (fun v : Fin 4 → ZMod 2 =>
                  structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
                (paddedFourGateRule (F := F)))
            (structuredGateInterpolants basis hh gateNodes gateTable))).accepts () proof r) := by
  classical
  let gateNodes : PaddedGateOf C → F := fun t =>
    (Fintype.equivFin F).symm
      (Fin.castLE hGateCard ((Fintype.equivFin (PaddedGateOf C)) t))
  have hgate : Set.InjOn gateNodes (Set.univ : Set (PaddedGateOf C)) := by
    intro x hx y hy hxy
    apply (Fintype.equivFin (PaddedGateOf C)).injective
    apply Fin.castLE_injective hGateCard
    have hxy' := congrArg (Fintype.equivFin F) hxy
    simpa [gateNodes] using hxy'
  have houtput : (fanoutCircuit C).eval σ (fanoutCircuit C).output = true := by
    rw [fanoutCircuit_preserves_function]
    exact houtputC
  rcases exists_powerTwoFanoutSwitch_full C hN with ⟨p, hdata⟩
  rcases hdata with ⟨q, hdata⟩
  rcases hdata with ⟨slot, hdata⟩
  rcases hdata with ⟨hslot, hdata⟩
  rcases hdata with ⟨hslot_inj, hdata⟩
  rcases hdata with ⟨branch, hdata⟩
  rcases hdata with ⟨hpbranch, hdata⟩
  rcases hdata with ⟨hqbranch, hdata⟩
  rcases hdata with ⟨route, hdata⟩
  rcases hdata with ⟨switch, hdata⟩
  rcases hdata with ⟨hroute, hdata⟩
  rcases hdata with ⟨hdisj, hdata⟩
  rcases hdata with ⟨hstep, hdata⟩
  rcases hdata with ⟨hfinal, hdata⟩
  rcases hdata with ⟨hswitch_bij, htransition⟩
  let edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C) :=
    fun a b s => powerTwoFanoutFullEdge C hN route p q a b s
  have hdisjE : Function.Injective (fun z :
      ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2) := by
    simpa [edge, powerTwoFanoutFullEdge] using hdisj
  have hsourceE : ∀ (a : PowerWord C) (b : Bool)
      (s : Fin (5 * RouteDimension C)), (edge a b s).1.1 = s := by
    intro a b s
    simpa [edge] using powerTwoFanoutFullEdge_source_layer C hN route p q a b s
  have hzeroSourceE : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a := by
    intro a b
    simpa [edge] using fullEdge_zero_source_word C (by omega) hN route p q a b
  have hstepE : ∀ (a : PowerWord C) (b : Bool)
      (s : Fin (5 * RouteDimension C)) (hs : s.1 + 1 < 5 * RouteDimension C),
      wrappedDeBruijnEdgeTarget (by omega) (by omega) (edge a b s) =
        (edge a b ⟨s.1 + 1, by omega⟩).1 := by
    intro a b s hs
    simpa [edge, powerTwoFanoutFullEdge] using hstep a b s hs
  have hfinalE : ∀ (a : PowerWord C) (b : Bool),
      wrappedDeBruijnEdgeTarget (by omega) (by omega)
          (edge a b ⟨5 * RouteDimension C - 1, by omega⟩) =
        (⟨0, by omega⟩,
          boolWordToZMod2 (if b then q a else p a)) := by
    intro a b
    simpa [edge, powerTwoFanoutFullEdge] using hfinal a b
  have htransitionE : ∀ (a : PowerWord C) (b : Bool)
      (i : Fin (5 * RouteDimension C)) (hi : 0 < i.1),
      switch i (edge a b i).1.2
          (edge a b ⟨i.1 - 1, by omega⟩).2 = (edge a b i).2 := by
    intro a b i hi
    simpa [edge, powerTwoFanoutFullEdge] using htransition a b i hi
  have hlegal :=
    fullStructuredCktSat_forward C hN (by omega) p q slot hslot hslot_inj branch
      hpbranch hqbranch edge hdisjE hsourceE hzeroSourceE hstepE hfinalE switch
      htransitionE σ houtput
  let gateTable : Fin (5 * RouteDimension C) →
      (Fin (1 * RouteDimension C) → ZMod 2) → PaddedGateOf C :=
    fullGateTableBlock C (by omega)
      (fullNodeOrientation C hN edge hdisjE slot branch) switch
  let input : Fin nVars → Fin (2 ^ answerBits) := fun i =>
    binarySymbolEncode hbits (if σ i then 1 else 0)
  have hinput : ∀ i, input i = binarySymbolEncode hbits (if σ i then 1 else 0) := by
    intro i
    rfl
  have hlegalF : structuredCktSatLegal (m := 1) (by decide) (by omega) (by omega)
      (paddedFourGateRule (F := F)) gateTable
      (fullAssignmentTableBlock C σ hN edge) := by
    intro i v
    have hzero := hlegal i v
    by_cases hgood : paddedFourGateLegal
        (fullGateTableBlock C (by omega)
          (fullNodeOrientation C hN edge hdisjE slot branch) switch i v)
        (fullAssignmentTableBlock C σ hN edge i v)
        (fullAssignmentTableBlock C σ hN edge
          (wrappedDeBruijnLayerSuccessor (by omega) i) v)
        (fullAssignmentTableBlock C σ hN edge
          (wrappedDeBruijnLayerSuccessor (by omega) i)
          (wrappedDeBruijnNeighborOne (by omega) i.1 v))
    · have hgood' : paddedFourGateLegal (gateTable i v)
          (fullAssignmentTableBlock C σ hN edge i v)
          (fullAssignmentTableBlock C σ hN edge
            (wrappedDeBruijnLayerSuccessor (by omega) i) v)
          (fullAssignmentTableBlock C σ hN edge
            (wrappedDeBruijnLayerSuccessor (by omega) i)
            (wrappedDeBruijnNeighborOne (by omega) i.1 v)) := by
        simpa [gateTable] using hgood
      simp [paddedFourGateRule, hgood']
    · exfalso
      simp [paddedFourGateRule, hgood] at hzero
  refine ⟨gateNodes, hgate, gateTable,
    twoIndexShortProof C basis hh4 hh (by omega) (by omega) gateNodes
      (paddedFourGateRule (F := F)) gateTable
      (fullAssignmentTableBlock C σ hN edge) hcard input, ?_, ?_⟩
  · intro i
    simp [input, twoIndexShortProof, combineProof]
  · intro r
    exact twoIndex_shortQueryTestVerifier_accepts C basis hh4 hh (by omega) (by omega)
      gateNodes hgate (paddedFourGateRule (F := F)) gateTable direction pivot r hcard
      hassignment hdegree hconstraint hNF σ hN edge hlegalF hdisjE hsourceE hzeroSourceE hbits
      input hinput

set_option maxHeartbeats 1200000 in
/-- Completeness of the short query test verifier: if `C` is satisfiable, there are injective gate
nodes, a gate table and a proof accepted for every random string `r`. -/
theorem exists_twoIndex_shortQueryTestVerifier_completeness
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (hNF : OneInputNodePerVar C)
    (hN : 5 ≤ RouteDimension C)
    (hC : C.Satisfiable)
    (hGateCard : Fintype.card (PaddedGateOf C) ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hassignment : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ assignmentDegree)
    (hdegree : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ degreeBound)
    (hconstraint : ∀ (_i : Fin (5 * RouteDimension C)) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            (1 * Fintype.card (Fin (RouteDimension C) → ZMod 2))
        else
          ((Fintype.card (PaddedGateOf C) - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card (Fin (RouteDimension C) → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin (RouteDimension C) → ZMod 2) - 1) ≤ constraintDegree) :
    ∃ gateNodes : PaddedGateOf C → F,
      Set.InjOn gateNodes (Set.univ : Set (PaddedGateOf C)) ∧
      ∃ gateTable : Fin (5 * RouteDimension C) →
          (Fin (1 * RouteDimension C) → ZMod 2) → PaddedGateOf C,
        ∃ proof : Fin (nVars + proofOracleLength F (5 * RouteDimension C) 1) →
            Fin (2 ^ answerBits),
          (∀ r, (shortQueryTestVerifier (by omega) basis hh4
            (twoIndexInputLocation C basis hh hNF)
            (twoIndexInputLocation_injective C basis hh hNF) hbits assignmentDegree
            constraintDegree degreeBound direction pivot (structuredHNodes basis hh)
            (fun j => wrappedDeBruijnLayerSuccessor (by omega) j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hh (Nat.succ_pos 0) (by omega) j.1 x)
            (structuredEdgeRule₀ basis hh4)
            (structuredEdgeRule₁
              (gateRuleInterpolate gateNodes
                (fun v : Fin 4 → ZMod 2 =>
                  structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
                (paddedFourGateRule (F := F)))
            (structuredGateInterpolants basis hh gateNodes gateTable))).accepts () proof r) := by
  rcases hC with ⟨σ, houtputC⟩
  rcases twoIndex_shortQueryTestVerifier_completeness_of_assignment
      (C := C) basis hh4 hh hNF hN σ houtputC hGateCard hbits direction pivot hcard
      hassignment hdegree hconstraint with
    ⟨gateNodes, hgate, gateTable, proof, _, haccept⟩
  exact ⟨gateNodes, hgate, gateTable, proof, haccept⟩

end

end FanoutCircuit
end PCP.BGHSV04.TwoIndex
