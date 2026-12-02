import PCP.BGHSV05.PhysicalCircuit.LowDegree

/-!
# Equality circuits for the zero-propagation clauses

The full bundled local predicate of the Main Construct (§8.2 of Ben-Sasson, Goldreich, Harsha,
Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*) contains two
clauses that are linear in the `F₂`-basis bits of the queried symbols: the terminal-zero clause
(every constraint component at the last zero-propagation layer vanishes on the queried terminal
points) and the node-read clause (each queried zero-propagation node value equals the previous-line
value at the interpolation node). This file decides both with XOR and all-false gates only, and
conjoins them with the whole-line low-degree circuit
`structuredPhysicalLowDegreeSharedCircuitTiled`.

## Main results
* `structuredPhysicalLineAndEqualitySharedCircuitTiled_eval_eq_true_iff`: the combined circuit
  decides `structuredPhysicalLineAndEqualityAcceptsTiled`.
* `structuredPhysicalLineAndEqualitySharedCircuitTiled_size_le`: its gate bound.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV04

noncomputable section

/-- The circuit accepting iff every input bit selected by `index` is false. -/
def indexedAllFalseDecisionSharedCircuit {inputs outputs : ℕ}
    (index : Fin outputs → Fin inputs) : SharedBinaryEncoderCircuit inputs 1 :=
  compose (wireCircuit index) (allFalseMaskSharedCircuit (fun _ => true))

theorem indexedAllFalseDecisionSharedCircuit_eval_eq_true_iff
    {inputs outputs : ℕ} (index : Fin outputs → Fin inputs)
    (x : Fin inputs → Bool) :
    (indexedAllFalseDecisionSharedCircuit index).evalOutputs x 0 = true ↔
      ∀ j, x (index j) = false := by
  rw [indexedAllFalseDecisionSharedCircuit, compose_evalOutputs,
    allFalseMaskSharedCircuit_eval, allFalseMaskValue_eq_true_iff,
    wireCircuit_evalOutputs]
  simp

theorem indexedAllFalseDecisionSharedCircuit_size_le
    {inputs outputs : ℕ} (index : Fin outputs → Fin inputs) :
    (indexedAllFalseDecisionSharedCircuit index).size ≤ 2 * outputs + 1 := by
  rw [indexedAllFalseDecisionSharedCircuit, compose_size, wireCircuit_size, zero_add]
  exact allFalseMaskSharedCircuit_size_le _

/-- The circuit accepting iff input bits `left j` and `right j` agree for every `j`. -/
def indexedEqualityDecisionSharedCircuit {inputs outputs : ℕ}
    (left right : Fin outputs → Fin inputs) : SharedBinaryEncoderCircuit inputs 1 :=
  compose (indexedXorSharedCircuit left right)
    (allFalseMaskSharedCircuit (fun _ => true))

theorem indexedEqualityDecisionSharedCircuit_eval_eq_true_iff
    {inputs outputs : ℕ} (left right : Fin outputs → Fin inputs)
    (x : Fin inputs → Bool) :
    (indexedEqualityDecisionSharedCircuit left right).evalOutputs x 0 = true ↔
      ∀ j, x (left j) = x (right j) := by
  rw [indexedEqualityDecisionSharedCircuit, compose_evalOutputs,
    allFalseMaskSharedCircuit_eval, allFalseMaskValue_eq_true_iff,
    indexedXorSharedCircuit_eval]
  have hxor : ∀ u v : Bool, ((u ^^ v) = false ↔ u = v) := by decide
  constructor
  · intro h j
    exact hxor _ _ |>.mp (h j rfl)
  · intro h j _
    exact hxor _ _ |>.mpr (h j)

theorem indexedEqualityDecisionSharedCircuit_size_le
    {inputs outputs : ℕ} (left right : Fin outputs → Fin inputs) :
    (indexedEqualityDecisionSharedCircuit left right).size ≤ 3 * outputs + 1 := by
  rw [indexedEqualityDecisionSharedCircuit, compose_size]
  have hxor := indexedXorSharedCircuit_size left right
  have hall := allFalseMaskSharedCircuit_size_le (fun _ : Fin outputs => true)
  omega

/-- The position, in the full answer word, of basis bit `j` of the last-layer constraint
component `(i, n + 1, b)` at the terminal point `t`, for `(i, t, b, j)`. -/
noncomputable def structuredTerminalZeroBitIndex
    (w : ℕ) (F : Type) [Fintype F] {f l n h : ℕ} :
    Fin (Fintype.card (Fin l × (F × (Fin 2 × Fin f)))) →
      Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) := fun p =>
  let z := (Fintype.equivFin (Fin l × (F × (Fin 2 × Fin f)))).symm p
  finProdFinEquiv
    (Fintype.equivFin _
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr z.2.1)))),
    finProdFinEquiv
      (Fintype.equivFin _ (constraintSlot z.1 (Fin.last (n + 1)) z.2.2.1), z.2.2.2))

/-- The terminal-zero clause: for every component `i`, terminal point `t` and `b : Fin 2`, the
constraint component `(i, n + 1, b)` of the decoded symbol at `t` is zero. -/
def structuredPhysicalTerminalZeroAcceptsTiled
    (w : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) : Prop :=
  ∀ (i : Fin l) (t : F) (b : Fin 2),
    (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
      (view (Fintype.equivFin _
        (Sum.inl (Sum.inr (Sum.inr (Sum.inr t))))))
      (constraintSlot i (Fin.last (n + 1)) b) = 0

/-- The circuit deciding the terminal-zero clause: all the bits of `structuredTerminalZeroBitIndex`
are false. -/
noncomputable def structuredPhysicalTerminalZeroSharedCircuitTiled
    (w : ℕ) (F : Type) [Fintype F] {f l n h : ℕ} :
    SharedBinaryEncoderCircuit
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
  indexedAllFalseDecisionSharedCircuit (structuredTerminalZeroBitIndex w F)

/-- The terminal-zero circuit accepts the encoded word iff it satisfies
`structuredPhysicalTerminalZeroAcceptsTiled`. -/
theorem structuredPhysicalTerminalZeroSharedCircuitTiled_eval_eq_true_iff
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    (structuredPhysicalTerminalZeroSharedCircuitTiled w F).evalOutputs
        (symbolWordBits view) 0 = true ↔
      structuredPhysicalTerminalZeroAcceptsTiled w basis view := by
  rw [structuredPhysicalTerminalZeroSharedCircuitTiled,
    indexedAllFalseDecisionSharedCircuit_eval_eq_true_iff]
  constructor
  · intro hall i t b
    apply (fieldBasisBitsEquiv basis).injective
    funext j
    rw [fieldBasisBitsEquiv_zero basis j,
      bundleBasisSymbolEquiv_symm_coordinate]
    simpa [structuredTerminalZeroBitIndex, symbolWordBits] using
      hall (Fintype.equivFin _ (i, t, b, j))
  · intro hzero p
    let z := (Fintype.equivFin (Fin l × (F × (Fin 2 × Fin f)))).symm p
    have hz := hzero z.1 z.2.1 z.2.2.1
    have hcoordinate := congrFun (congrArg (fieldBasisBitsEquiv basis) hz) z.2.2.2
    rw [fieldBasisBitsEquiv_zero basis z.2.2.2,
      bundleBasisSymbolEquiv_symm_coordinate] at hcoordinate
    simpa [structuredTerminalZeroBitIndex, symbolWordBits, z] using hcoordinate

/-- The position, in the full answer word, of basis bit `j` of constraint component
`(i, c, b)` at the queried zero-propagation node `k`, for `(i, c, b, k, j)`. -/
noncomputable def structuredZeroNodeValueBitIndex
    (w : ℕ) (F : Type) [Fintype F] {f l n h : ℕ} :
    Fin (Fintype.card (Fin l × (Fin (n + 1) × (Fin 2 × (Fin h × Fin f))))) →
      Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) := fun p =>
  let z := (Fintype.equivFin
    (Fin l × (Fin (n + 1) × (Fin 2 × (Fin h × Fin f))))).symm p
  let q : bundledPhysicalGeneralFullQuerySlotTiled w F h :=
    Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr z.2.2.2.1))))
  finProdFinEquiv
    (Fintype.equivFin _ q,
    finProdFinEquiv
      (Fintype.equivFin _ (constraintSlot z.1 z.2.1.castSucc z.2.2.1), z.2.2.2.2))

/-- The position of the same bit of the same component, read instead from the previous-line query
at the interpolation node `nodes k`. -/
noncomputable def structuredZeroPreviousNodeBitIndex
    (w : ℕ) (F : Type) [Fintype F] {f l n h : ℕ} (nodes : Fin h → F) :
    Fin (Fintype.card (Fin l × (Fin (n + 1) × (Fin 2 × (Fin h × Fin f))))) →
      Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) := fun p =>
  let z := (Fintype.equivFin
    (Fin l × (Fin (n + 1) × (Fin 2 × (Fin h × Fin f))))).symm p
  let q : bundledPhysicalGeneralFullQuerySlotTiled w F h :=
    Sum.inl (Sum.inr (Sum.inr (Sum.inl
      (Sum.inl ((1 : Fin 2), nodes z.2.2.2.1)))))
  finProdFinEquiv
    (Fintype.equivFin _ q,
    finProdFinEquiv
      (Fintype.equivFin _ (constraintSlot z.1 z.2.1.castSucc z.2.2.1), z.2.2.2.2))

/-- The node-read clause of Equation (4): for every component `(i, c, b)` with `c` below the last
layer and every node `k`, the zero-propagation node symbol and the previous-line symbol at
`nodes k` agree in that component. -/
def structuredPhysicalZeroNodeReadAcceptsTiled
    (w : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (nodes : Fin h → F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) : Prop :=
  ∀ (i : Fin l) (c : Fin (n + 1)) (b : Fin 2) (k : Fin h),
    (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
        (view (Fintype.equivFin _
          (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr k)))))))
        (constraintSlot i c.castSucc b) =
      (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
        (view (Fintype.equivFin _
          (Sum.inl (Sum.inr (Sum.inr (Sum.inl
            (Sum.inl ((1 : Fin 2), nodes k))))))))
        (constraintSlot i c.castSucc b)

/-- The circuit deciding the node-read clause by bitwise equality. -/
noncomputable def structuredPhysicalZeroNodeReadSharedCircuitTiled
    (w : ℕ) (F : Type) [Fintype F] {f l n h : ℕ} (nodes : Fin h → F) :
    SharedBinaryEncoderCircuit
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
  indexedEqualityDecisionSharedCircuit (structuredZeroNodeValueBitIndex w F)
    (structuredZeroPreviousNodeBitIndex w F nodes)

/-- The node-read circuit accepts the encoded word iff it satisfies
`structuredPhysicalZeroNodeReadAcceptsTiled`. -/
theorem structuredPhysicalZeroNodeReadSharedCircuitTiled_eval_eq_true_iff
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (nodes : Fin h → F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    (structuredPhysicalZeroNodeReadSharedCircuitTiled w F nodes).evalOutputs
        (symbolWordBits view) 0 = true ↔
      structuredPhysicalZeroNodeReadAcceptsTiled w basis nodes view := by
  rw [structuredPhysicalZeroNodeReadSharedCircuitTiled,
    indexedEqualityDecisionSharedCircuit_eval_eq_true_iff]
  constructor
  · intro hall i c b k
    apply (fieldBasisBitsEquiv basis).injective
    funext j
    rw [bundleBasisSymbolEquiv_symm_coordinate,
      bundleBasisSymbolEquiv_symm_coordinate]
    simpa [structuredZeroNodeValueBitIndex, structuredZeroPreviousNodeBitIndex,
      symbolWordBits] using
      hall (Fintype.equivFin _ (i, c, b, k, j))
  · intro hread p
    let z := (Fintype.equivFin
      (Fin l × (Fin (n + 1) × (Fin 2 × (Fin h × Fin f))))).symm p
    have hz := hread z.1 z.2.1 z.2.2.1 z.2.2.2.1
    have hcoordinate := congrFun (congrArg (fieldBasisBitsEquiv basis) hz) z.2.2.2.2
    rw [bundleBasisSymbolEquiv_symm_coordinate,
      bundleBasisSymbolEquiv_symm_coordinate] at hcoordinate
    simpa [structuredZeroNodeValueBitIndex, structuredZeroPreviousNodeBitIndex,
      symbolWordBits, z] using hcoordinate

/-- The conjunction of the whole-line low-degree clause, the terminal-zero clause and the
node-read clause. -/
def structuredPhysicalLineAndEqualityAcceptsTiled
    (w : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hl : 0 < l) (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) : Prop :=
  structuredPhysicalLowDegreeAcceptsTiled w basis hl assignmentDegree constraintDegree
      degreeBound view ∧
    structuredPhysicalTerminalZeroAcceptsTiled w basis view ∧
    structuredPhysicalZeroNodeReadAcceptsTiled w basis nodes view

/-- The conjunction of the low-degree, terminal-zero and node-read circuits. -/
noncomputable def structuredPhysicalLineAndEqualitySharedCircuitTiled
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hl : 0 < l) (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F) :
    SharedBinaryEncoderCircuit
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
  compose
    (parallel
      (structuredPhysicalLowDegreeSharedCircuitTiled w F basis hl assignmentDegree
        constraintDegree degreeBound)
      (compose
        (parallel (structuredPhysicalTerminalZeroSharedCircuitTiled w F)
          (structuredPhysicalZeroNodeReadSharedCircuitTiled w F nodes))
        andGateSharedCircuit))
    andGateSharedCircuit

/-- The combined circuit costs at most the low-degree bound plus `2·|Fin l × F × Fin 2 × Fin f| + 1`
for the terminal-zero check, plus `3·|Fin l × Fin (n + 1) × Fin 2 × Fin h × Fin f| + 1` for the
node-read check, plus `2`. -/
theorem structuredPhysicalLineAndEqualitySharedCircuitTiled_size_le
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hl : 0 < l) (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F) :
    (structuredPhysicalLineAndEqualitySharedCircuitTiled w F (n := n) (h := h) basis hl
      assignmentDegree constraintDegree degreeBound nodes).size ≤
      structuredPhysicalLowDegreeCircuitCost f l n +
        (2 * Fintype.card (Fin l × (F × (Fin 2 × Fin f))) + 1) +
        (3 * Fintype.card
          (Fin l × (Fin (n + 1) × (Fin 2 × (Fin h × Fin f)))) + 1) + 2 := by
  have hLow := structuredPhysicalLowDegreeSharedCircuitTiled_size_le w F (n := n) (h := h)
    basis hl assignmentDegree constraintDegree degreeBound
  have hTerminal := indexedAllFalseDecisionSharedCircuit_size_le
    (structuredTerminalZeroBitIndex w F (f := f) (l := l) (n := n) (h := h))
  have hNode := indexedEqualityDecisionSharedCircuit_size_le
    (structuredZeroNodeValueBitIndex w F (f := f) (l := l) (n := n) (h := h))
    (structuredZeroPreviousNodeBitIndex w F (f := f) (l := l) (n := n) (h := h) nodes)
  change
    (compose
      (parallel
        (structuredPhysicalLowDegreeSharedCircuitTiled w F (n := n) (h := h) basis hl
          assignmentDegree constraintDegree degreeBound)
        (compose
          (parallel (structuredPhysicalTerminalZeroSharedCircuitTiled w F)
            (structuredPhysicalZeroNodeReadSharedCircuitTiled w F nodes))
          andGateSharedCircuit))
      andGateSharedCircuit).size ≤ _
  simp only [compose_size, parallel_size, andGateSharedCircuit_size]
  simp only [structuredPhysicalTerminalZeroSharedCircuitTiled,
    structuredPhysicalZeroNodeReadSharedCircuitTiled] at *
  omega

/-- The combined circuit accepts the encoded word iff it satisfies
`structuredPhysicalLineAndEqualityAcceptsTiled`, when `100 (d + 1) ≤ |F|` for the three degree
bounds. -/
theorem structuredPhysicalLineAndEqualitySharedCircuitTiled_eval_eq_true_iff
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hl : 0 < l) (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (hAssignmentMargin : 100 * (assignmentDegree + 1) ≤ Fintype.card F)
    (hConstraintMargin : 100 * (constraintDegree + 1) ≤ Fintype.card F)
    (hProximityMargin : 100 * (degreeBound + 1) ≤ Fintype.card F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    (structuredPhysicalLineAndEqualitySharedCircuitTiled w F basis hl assignmentDegree
        constraintDegree degreeBound nodes).evalOutputs (symbolWordBits view) 0 = true ↔
      structuredPhysicalLineAndEqualityAcceptsTiled w basis hl assignmentDegree
        constraintDegree degreeBound nodes view := by
  rw [structuredPhysicalLineAndEqualitySharedCircuitTiled,
    parallelDecisionAnd_eval_eq_true_iff,
    structuredPhysicalLowDegreeSharedCircuitTiled_eval_eq_true_iff w F basis hl
      assignmentDegree constraintDegree degreeBound hAssignmentMargin hConstraintMargin
      hProximityMargin view,
    parallelDecisionAnd_eval_eq_true_iff,
    structuredPhysicalTerminalZeroSharedCircuitTiled_eval_eq_true_iff w F basis view,
    structuredPhysicalZeroNodeReadSharedCircuitTiled_eval_eq_true_iff w F basis nodes view]
  rfl

end

end
end PCP.BGHSV05
