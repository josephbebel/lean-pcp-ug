import PCP.BGHSV05.PhysicalCircuit.StructuredLine
import PCP.BGHSV04.General.Tiled.Verifier
import Codes.Spielman.Circuit.BooleanGates

/-!
# Low-degree circuit for the full bundled local predicate

The full bundled local predicate of the Main Construct (§8.2 of Ben-Sasson, Goldreich, Harsha,
Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*) checks
Reed–Solomon membership along whole lines: every assignment and constraint component on the
low-degree line, both lines of every zero-propagation check, and the assignment component on the
tiled proximity line. This file conjoins the FFT-based Reed–Solomon circuits of
`PCP.BGHSV05.PhysicalCircuit.StructuredLine` over all these lines. The main results are
`structuredPhysicalLowDegreeSharedCircuitTiled_eval_eq_true_iff` (it decides
`structuredPhysicalLowDegreeAcceptsTiled` when `100 (d + 1) ≤ |F|` for each degree bound `d`) and
the gate bound `structuredPhysicalLowDegreeSharedCircuitTiled_size_le`.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV04

noncomputable section

export Codes.Spielman (andDecisionFamilySharedCircuit andDecisionFamilySharedCircuit_eval_eq_true_iff
  andDecisionFamilySharedCircuit_size_le parallelDecisionAnd_eval_eq_true_iff)

/-- The index, among the full query slots, of point `t` of the low-degree line shared by the
assignment and constraint checks. -/
noncomputable def structuredFullLowDegreeLineSlotFin
    (w : ℕ) (F : Type) [Fintype F] (h : ℕ) :
    F → Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) := fun t =>
  Fintype.equivFin _ (Sum.inl (Sum.inl t))

/-- The index, among the full query slots, of point `t` of side `side` of the zero-propagation
line. -/
noncomputable def structuredFullZeroLineSlotFin
    (w : ℕ) (F : Type) [Fintype F] (h : ℕ) (side : Fin 2) :
    F → Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) := fun t =>
  Fintype.equivFin _
    (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (side, t))))))

/-- The index, among the full query slots, of point `t` of the tiled proximity line. -/
noncomputable def structuredFullProximityLineSlotFin
    (w : ℕ) (F : Type) [Fintype F] (h : ℕ) :
    F → Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) := fun t =>
  Fintype.equivFin _ (Sum.inr (Sum.inl t))

/-- The whole-line low-degree clauses of the full bundled predicate: every assignment and
constraint component on the low-degree line, every constraint component at its zero-propagation
stage on both zero-propagation lines, and assignment component `0` on the proximity line are
Reed–Solomon codewords of the respective degree bounds. -/
def structuredPhysicalLowDegreeAcceptsTiled
    (w : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hl : 0 < l)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) : Prop :=
  (∀ i : Fin l,
    lowDegreeLineAccepts assignmentDegree (fun t : F =>
      (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
        (view (structuredFullLowDegreeLineSlotFin w F h t)) (assignmentSlot i))) ∧
  (∀ i : Fin l, ∀ j : Fin (n + 2), ∀ b : Fin 2,
    lowDegreeLineAccepts constraintDegree (fun t : F =>
      (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
        (view (structuredFullLowDegreeLineSlotFin w F h t)) (constraintSlot i j b))) ∧
  (∀ i : Fin l, ∀ c : Fin (n + 1), ∀ b : Fin 2, ∀ side : Fin 2,
    lowDegreeLineAccepts constraintDegree (fun t : F =>
      (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
        (view (structuredFullZeroLineSlotFin w F h side t))
        (constraintSlot i (bundledPhysicalZeroStage side c) b))) ∧
  lowDegreeLineAccepts degreeBound (fun t : F =>
    (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
      (view (structuredFullProximityLineSlotFin w F h t))
      (assignmentSlot ⟨0, hl⟩))

/-- The conjunction over all components `i` of the Reed–Solomon check of the assignment
component on the low-degree line. -/
noncomputable def structuredAssignmentLowDegreeSharedCircuitTiled
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (assignmentDegree : ℕ) :
    SharedBinaryEncoderCircuit
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
  andDecisionFamilySharedCircuit (fun i : Fin l =>
    structuredLineSharedDecisionCircuit (proofOracleSlot l (n + 1)) F basis
      (structuredFullLowDegreeLineSlotFin w F h) (assignmentSlot i) assignmentDegree)

/-- The conjunction over all components `(i, j, b)` of the Reed–Solomon check of the constraint
component on the low-degree line. -/
noncomputable def structuredConstraintLowDegreeSharedCircuitTiled
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (constraintDegree : ℕ) :
    SharedBinaryEncoderCircuit
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
  andDecisionFamilySharedCircuit (fun i : Fin l =>
    andDecisionFamilySharedCircuit (fun j : Fin (n + 2) =>
      andDecisionFamilySharedCircuit (fun b : Fin 2 =>
        structuredLineSharedDecisionCircuit (proofOracleSlot l (n + 1)) F basis
          (structuredFullLowDegreeLineSlotFin w F h) (constraintSlot i j b)
          constraintDegree)))

/-- The conjunction over all `(i, c, b)` and both sides of the Reed–Solomon check on the
zero-propagation lines. -/
noncomputable def structuredZeroLowDegreeSharedCircuitTiled
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (constraintDegree : ℕ) :
    SharedBinaryEncoderCircuit
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
  andDecisionFamilySharedCircuit (fun i : Fin l =>
    andDecisionFamilySharedCircuit (fun c : Fin (n + 1) =>
      andDecisionFamilySharedCircuit (fun b : Fin 2 =>
        andDecisionFamilySharedCircuit (fun side : Fin 2 =>
          structuredLineSharedDecisionCircuit (proofOracleSlot l (n + 1)) F basis
            (structuredFullZeroLineSlotFin w F h side)
            (constraintSlot i (bundledPhysicalZeroStage side c) b) constraintDegree))))

/-- The Reed–Solomon check of assignment component `0` on the tiled proximity line. -/
noncomputable def structuredProximityLowDegreeSharedCircuitTiled
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hl : 0 < l)
    (degreeBound : ℕ) :
    SharedBinaryEncoderCircuit
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
  structuredLineSharedDecisionCircuit (proofOracleSlot l (n + 1)) F basis
    (structuredFullProximityLineSlotFin w F h) (assignmentSlot ⟨0, hl⟩) degreeBound

/-- The conjunction of all whole-line low-degree checks of the full bundled predicate. -/
noncomputable def structuredPhysicalLowDegreeSharedCircuitTiled
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hl : 0 < l)
    (assignmentDegree constraintDegree degreeBound : ℕ) :
    SharedBinaryEncoderCircuit
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
  compose
    (parallel (structuredAssignmentLowDegreeSharedCircuitTiled w F basis assignmentDegree)
      (compose
        (parallel (structuredConstraintLowDegreeSharedCircuitTiled w F basis constraintDegree)
          (compose
            (parallel (structuredZeroLowDegreeSharedCircuitTiled w F basis constraintDegree)
              (structuredProximityLowDegreeSharedCircuitTiled w F basis hl degreeBound))
            andGateSharedCircuit))
        andGateSharedCircuit))
    andGateSharedCircuit

/-- Gate bound for all whole-line low-degree checks, as a function of the field width `f`, the
number of components `l` and the dimension parameter `n`. -/
def structuredPhysicalLowDegreeCircuitCost (f l n : ℕ) : ℕ :=
  let lineCost := f * 2 ^ f * ((f + f) * (f + f)) + 2 * (2 ^ f * f) + 1
  let assignmentCost := l * lineCost + l + 1
  let constraintBitCost := 2 * lineCost + 2 + 1
  let constraintCoordinateCost := (n + 2) * constraintBitCost + (n + 2) + 1
  let constraintCost := l * constraintCoordinateCost + l + 1
  let zeroSideCost := 2 * lineCost + 2 + 1
  let zeroBitCost := 2 * zeroSideCost + 2 + 1
  let zeroCoordinateCost := (n + 1) * zeroBitCost + (n + 1) + 1
  let zeroCost := l * zeroCoordinateCost + l + 1
  assignmentCost + constraintCost + zeroCost + lineCost + 3

/-- The whole-line low-degree circuit has at most `structuredPhysicalLowDegreeCircuitCost f l n`
gates. -/
theorem structuredPhysicalLowDegreeSharedCircuitTiled_size_le
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hl : 0 < l) (assignmentDegree constraintDegree degreeBound : ℕ) :
    (structuredPhysicalLowDegreeSharedCircuitTiled w F (n := n) (h := h) basis hl
      assignmentDegree constraintDegree degreeBound).size ≤
      structuredPhysicalLowDegreeCircuitCost f l n := by
  let lineCost := f * 2 ^ f * ((f + f) * (f + f)) + 2 * (2 ^ f * f) + 1
  have hline (pointSlot : F →
      Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)))
      (bundleSlot : proofOracleSlot l (n + 1)) (degree : ℕ) :
      (structuredLineSharedDecisionCircuit (proofOracleSlot l (n + 1)) F basis
        pointSlot bundleSlot degree).size ≤ lineCost := by
    exact structuredLineSharedDecisionCircuit_size_le _ _ basis pointSlot bundleSlot degree
  have hAssignment :
      (structuredAssignmentLowDegreeSharedCircuitTiled w F (l := l) (n := n) (h := h)
        basis assignmentDegree).size ≤
        l * lineCost + l + 1 := by
    apply andDecisionFamilySharedCircuit_size_le
    intro i
    exact hline _ (assignmentSlot i) assignmentDegree
  have hConstraintBit (i : Fin l) (j : Fin (n + 2)) :
      (andDecisionFamilySharedCircuit (fun b : Fin 2 =>
        structuredLineSharedDecisionCircuit (proofOracleSlot l (n + 1)) F basis
          (structuredFullLowDegreeLineSlotFin w F h) (constraintSlot i j b)
          constraintDegree)).size ≤ 2 * lineCost + 2 + 1 := by
    apply andDecisionFamilySharedCircuit_size_le
    intro b
    exact hline _ (constraintSlot i j b) constraintDegree
  have hConstraintCoordinate (i : Fin l) :
      (andDecisionFamilySharedCircuit (fun j : Fin (n + 2) =>
        andDecisionFamilySharedCircuit (fun b : Fin 2 =>
          structuredLineSharedDecisionCircuit (proofOracleSlot l (n + 1)) F basis
            (structuredFullLowDegreeLineSlotFin w F h) (constraintSlot i j b)
            constraintDegree))).size ≤
        (n + 2) * (2 * lineCost + 2 + 1) + (n + 2) + 1 := by
    apply andDecisionFamilySharedCircuit_size_le
    intro j
    exact hConstraintBit i j
  have hConstraint :
      (structuredConstraintLowDegreeSharedCircuitTiled w F (l := l) (n := n) (h := h)
        basis constraintDegree).size ≤
        l * ((n + 2) * (2 * lineCost + 2 + 1) + (n + 2) + 1) + l + 1 := by
    apply andDecisionFamilySharedCircuit_size_le
    intro i
    exact hConstraintCoordinate i
  have hZeroSide (i : Fin l) (c : Fin (n + 1)) (b : Fin 2) :
      (andDecisionFamilySharedCircuit (fun side : Fin 2 =>
        structuredLineSharedDecisionCircuit (proofOracleSlot l (n + 1)) F basis
          (structuredFullZeroLineSlotFin w F h side)
          (constraintSlot i (bundledPhysicalZeroStage side c) b)
          constraintDegree)).size ≤ 2 * lineCost + 2 + 1 := by
    apply andDecisionFamilySharedCircuit_size_le
    intro side
    exact hline _ (constraintSlot i (bundledPhysicalZeroStage side c) b)
      constraintDegree
  have hZeroBit (i : Fin l) (c : Fin (n + 1)) :
      (andDecisionFamilySharedCircuit (fun b : Fin 2 =>
        andDecisionFamilySharedCircuit (fun side : Fin 2 =>
          structuredLineSharedDecisionCircuit (proofOracleSlot l (n + 1)) F basis
            (structuredFullZeroLineSlotFin w F h side)
            (constraintSlot i (bundledPhysicalZeroStage side c) b)
            constraintDegree))).size ≤
        2 * (2 * lineCost + 2 + 1) + 2 + 1 := by
    apply andDecisionFamilySharedCircuit_size_le
    intro b
    exact hZeroSide i c b
  have hZeroCoordinate (i : Fin l) :
      (andDecisionFamilySharedCircuit (fun c : Fin (n + 1) =>
        andDecisionFamilySharedCircuit (fun b : Fin 2 =>
          andDecisionFamilySharedCircuit (fun side : Fin 2 =>
            structuredLineSharedDecisionCircuit (proofOracleSlot l (n + 1)) F basis
              (structuredFullZeroLineSlotFin w F h side)
              (constraintSlot i (bundledPhysicalZeroStage side c) b)
              constraintDegree)))).size ≤
        (n + 1) * (2 * (2 * lineCost + 2 + 1) + 2 + 1) + (n + 1) + 1 := by
    apply andDecisionFamilySharedCircuit_size_le
    intro c
    exact hZeroBit i c
  have hZero :
      (structuredZeroLowDegreeSharedCircuitTiled w F (l := l) (n := n) (h := h)
        basis constraintDegree).size ≤
        l * ((n + 1) * (2 * (2 * lineCost + 2 + 1) + 2 + 1) +
          (n + 1) + 1) + l + 1 := by
    apply andDecisionFamilySharedCircuit_size_le
    intro i
    exact hZeroCoordinate i
  have hProximity :
      (structuredProximityLowDegreeSharedCircuitTiled w F (l := l) (n := n) (h := h)
        basis hl degreeBound).size ≤
        lineCost := hline _ (assignmentSlot ⟨0, hl⟩) degreeBound
  change
    (compose
      (parallel (structuredAssignmentLowDegreeSharedCircuitTiled w F (l := l) (n := n)
          (h := h) basis assignmentDegree)
        (compose
          (parallel (structuredConstraintLowDegreeSharedCircuitTiled w F (l := l) (n := n)
              (h := h) basis constraintDegree)
            (compose
              (parallel (structuredZeroLowDegreeSharedCircuitTiled w F (l := l) (n := n)
                  (h := h) basis constraintDegree)
                (structuredProximityLowDegreeSharedCircuitTiled w F (l := l) (n := n)
                  (h := h) basis hl degreeBound))
              andGateSharedCircuit))
          andGateSharedCircuit))
      andGateSharedCircuit).size ≤ _
  simp only [compose_size, parallel_size, andGateSharedCircuit_size,
    structuredPhysicalLowDegreeCircuitCost]
  dsimp only [lineCost] at hAssignment hConstraint hZero hProximity
  omega

theorem structuredAssignmentLowDegreeSharedCircuitTiled_eval_eq_true_iff
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (assignmentDegree : ℕ)
    (hmargin : 100 * (assignmentDegree + 1) ≤ Fintype.card F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    (structuredAssignmentLowDegreeSharedCircuitTiled w F basis assignmentDegree).evalOutputs
        (symbolWordBits view) 0 = true ↔
      ∀ i : Fin l,
        lowDegreeLineAccepts assignmentDegree (fun t : F =>
          (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
            (view (structuredFullLowDegreeLineSlotFin w F h t)) (assignmentSlot i)) := by
  rw [structuredAssignmentLowDegreeSharedCircuitTiled,
    andDecisionFamilySharedCircuit_eval_eq_true_iff]
  apply forall_congr'
  intro i
  exact structuredLineSharedDecisionCircuit_eval_eq_true_iff
    (proofOracleSlot l (n + 1)) F basis (structuredFullLowDegreeLineSlotFin w F h)
      (assignmentSlot i) assignmentDegree hmargin view

theorem structuredConstraintLowDegreeSharedCircuitTiled_eval_eq_true_iff
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (constraintDegree : ℕ)
    (hmargin : 100 * (constraintDegree + 1) ≤ Fintype.card F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    (structuredConstraintLowDegreeSharedCircuitTiled w F basis constraintDegree).evalOutputs
        (symbolWordBits view) 0 = true ↔
      ∀ i : Fin l, ∀ j : Fin (n + 2), ∀ b : Fin 2,
        lowDegreeLineAccepts constraintDegree (fun t : F =>
          (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
            (view (structuredFullLowDegreeLineSlotFin w F h t))
            (constraintSlot i j b)) := by
  rw [structuredConstraintLowDegreeSharedCircuitTiled,
    andDecisionFamilySharedCircuit_eval_eq_true_iff]
  apply forall_congr'
  intro i
  rw [andDecisionFamilySharedCircuit_eval_eq_true_iff]
  apply forall_congr'
  intro j
  rw [andDecisionFamilySharedCircuit_eval_eq_true_iff]
  apply forall_congr'
  intro b
  exact structuredLineSharedDecisionCircuit_eval_eq_true_iff
    (proofOracleSlot l (n + 1)) F basis (structuredFullLowDegreeLineSlotFin w F h)
      (constraintSlot i j b) constraintDegree hmargin view

theorem structuredZeroLowDegreeSharedCircuitTiled_eval_eq_true_iff
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (constraintDegree : ℕ)
    (hmargin : 100 * (constraintDegree + 1) ≤ Fintype.card F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    (structuredZeroLowDegreeSharedCircuitTiled w F basis constraintDegree).evalOutputs
        (symbolWordBits view) 0 = true ↔
      ∀ i : Fin l, ∀ c : Fin (n + 1), ∀ b : Fin 2, ∀ side : Fin 2,
        lowDegreeLineAccepts constraintDegree (fun t : F =>
          (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
            (view (structuredFullZeroLineSlotFin w F h side t))
            (constraintSlot i (bundledPhysicalZeroStage side c) b)) := by
  rw [structuredZeroLowDegreeSharedCircuitTiled,
    andDecisionFamilySharedCircuit_eval_eq_true_iff]
  apply forall_congr'
  intro i
  rw [andDecisionFamilySharedCircuit_eval_eq_true_iff]
  apply forall_congr'
  intro c
  rw [andDecisionFamilySharedCircuit_eval_eq_true_iff]
  apply forall_congr'
  intro b
  rw [andDecisionFamilySharedCircuit_eval_eq_true_iff]
  apply forall_congr'
  intro side
  exact structuredLineSharedDecisionCircuit_eval_eq_true_iff
    (proofOracleSlot l (n + 1)) F basis (structuredFullZeroLineSlotFin w F h side)
      (constraintSlot i (bundledPhysicalZeroStage side c) b) constraintDegree hmargin view

theorem structuredProximityLowDegreeSharedCircuitTiled_eval_eq_true_iff
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hl : 0 < l) (degreeBound : ℕ)
    (hmargin : 100 * (degreeBound + 1) ≤ Fintype.card F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    (structuredProximityLowDegreeSharedCircuitTiled w F basis hl degreeBound).evalOutputs
        (symbolWordBits view) 0 = true ↔
      lowDegreeLineAccepts degreeBound (fun t : F =>
        (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
          (view (structuredFullProximityLineSlotFin w F h t))
          (assignmentSlot ⟨0, hl⟩)) := by
  exact structuredLineSharedDecisionCircuit_eval_eq_true_iff
    (proofOracleSlot l (n + 1)) F basis (structuredFullProximityLineSlotFin w F h)
      (assignmentSlot ⟨0, hl⟩) degreeBound hmargin view

/-- The whole-line low-degree circuit accepts the encoded word iff it satisfies
`structuredPhysicalLowDegreeAcceptsTiled`, when `100 (d + 1) ≤ |F|` for each of the three degree
bounds. -/
theorem structuredPhysicalLowDegreeSharedCircuitTiled_eval_eq_true_iff
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hl : 0 < l) (assignmentDegree constraintDegree degreeBound : ℕ)
    (hAssignmentMargin : 100 * (assignmentDegree + 1) ≤ Fintype.card F)
    (hConstraintMargin : 100 * (constraintDegree + 1) ≤ Fintype.card F)
    (hProximityMargin : 100 * (degreeBound + 1) ≤ Fintype.card F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    (structuredPhysicalLowDegreeSharedCircuitTiled w F basis hl assignmentDegree
        constraintDegree degreeBound).evalOutputs (symbolWordBits view) 0 = true ↔
      structuredPhysicalLowDegreeAcceptsTiled w basis hl assignmentDegree constraintDegree
        degreeBound view := by
  rw [structuredPhysicalLowDegreeSharedCircuitTiled, parallelDecisionAnd_eval_eq_true_iff,
    structuredAssignmentLowDegreeSharedCircuitTiled_eval_eq_true_iff
      w F basis assignmentDegree hAssignmentMargin view]
  rw [parallelDecisionAnd_eval_eq_true_iff,
    structuredConstraintLowDegreeSharedCircuitTiled_eval_eq_true_iff
      w F basis constraintDegree hConstraintMargin view]
  rw [parallelDecisionAnd_eval_eq_true_iff,
    structuredZeroLowDegreeSharedCircuitTiled_eval_eq_true_iff
      w F basis constraintDegree hConstraintMargin view,
    structuredProximityLowDegreeSharedCircuitTiled_eval_eq_true_iff
      w F basis hl degreeBound hProximityMargin view]
  rfl

end

end
end PCP.BGHSV05
