import PCP.BGHSV04.Verifier.ZeroQueries
import PCP.BGHSV04.Verifier.TestQueries

/-!
# Common finite query slots for the algebraic Short tests

The four algebraic tests of the verifier (Low-Degree, Edge Consistency, Zero Propagation and
Identity) have different random samples but fixed local-view arities.  This file defines their
query-slot types, their disjoint union `algebraicQuerySlot` with its cardinality, and the proof
position read by each query.  The Proximity Test's slots and the acceptance predicates are in
`PCP.BGHSV04.Verifier.ProximityView` and `PCP.BGHSV04.Verifier.TestPredicates`.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- Query slots of the Low-Degree test: at each line parameter `t`, every assignment value `i`
and every constraint component `(i, j, b)`. -/
abbrev lowDegreeQuerySlot (F : Type*) (l d : ℕ) :=
  (Fin l × F) ⊕ (Fin l × Fin (d + 1) × Fin 2 × F)

/-- Query slots of the Edge Consistency test: for each layer `i` and fiber point `t`, the five
symbols of `edgeConsistencyQueryPositions`. -/
abbrev edgeQuerySlot (F : Type*) (l : ℕ) :=
  Fin l × Fin 5 × F

/-- Query slots of the Identity test: for each layer `i` and fiber point `t`, the two components
of the last constraint oracle. -/
abbrev identityQuerySlot (F : Type*) (l : ℕ) :=
  Fin l × Fin 2 × F

/-- The disjoint union of the query slots of the four algebraic tests. -/
abbrev algebraicQuerySlot (F : Type*) (l n h : ℕ) :=
  lowDegreeQuerySlot F l (n + 1) ⊕ edgeQuerySlot F l ⊕
    zeroPropagationQueryIndex F h ⊕ identityQuerySlot F l

theorem lowDegreeQuerySlot_card
    {F : Type*} [Fintype F] (l d : ℕ) :
    Fintype.card (lowDegreeQuerySlot F l d) =
      l * Fintype.card F + l * (d + 1) * 2 * Fintype.card F := by
  simp [lowDegreeQuerySlot, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem edgeQuerySlot_card
    {F : Type*} [Fintype F] (l : ℕ) :
    Fintype.card (edgeQuerySlot F l) = l * 5 * Fintype.card F := by
  simp [edgeQuerySlot,  Nat.mul_left_comm, Nat.mul_comm]

theorem identityQuerySlot_card
    {F : Type*} [Fintype F] (l : ℕ) :
    Fintype.card (identityQuerySlot F l) = l * 2 * Fintype.card F := by
  simp [identityQuerySlot,  Nat.mul_left_comm, Nat.mul_comm]

theorem algebraicQuerySlot_card
    {F : Type*} [Fintype F] (l n h : ℕ) :
    Fintype.card (algebraicQuerySlot F l n h) =
      (l * Fintype.card F + l * ((n + 1) + 1) * 2 * Fintype.card F) +
        (l * 5 * Fintype.card F) + (2 * Fintype.card F + h) +
        (l * 2 * Fintype.card F) := by
  simp [algebraicQuerySlot, lowDegreeQuerySlot, edgeQuerySlot, identityQuerySlot,
    zeroPropagationQueryIndex,  Nat.mul_left_comm, Nat.mul_comm,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- The proof position read by a Low-Degree query on `line`. -/
def lowDegreeQueryPosition
    {F Line : Type*} [Fintype F] {l d : ℕ}
    (linePoint : Line → F → (Fin d → F)) (line : Line)
    (q : lowDegreeQuerySlot F l d) : Fin (proofOracleLength F l d) :=
  match q with
  | Sum.inl ⟨i, t⟩ =>
      proofOraclePosition (linePoint line t) (assignmentSlot i)
  | Sum.inr ⟨i, j, b, t⟩ =>
      proofOraclePosition (linePoint line t) (constraintSlot i j b)

/-- The point of `F^(m+1)` with first `m` coordinates `fiberIndex` and last coordinate `t`. -/
def lastCoordinateFiberPoint
    {F : Type*} {m : ℕ} (fiberIndex : Fin m → F) (t : F) : Fin (m + 1) → F :=
  Fin.lastCases t fiberIndex

/-- The proof position read by an Edge Consistency query `(i, r, t)`: symbol `r` of
`edgeConsistencyQueryPositions` at the fiber point with last coordinate `t`. -/
def edgeQueryPosition
    {F : Type*} [Fintype F] {l n : ℕ}
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (fiberIndex : Fin n → F) (q : edgeQuerySlot F l) :
    Fin (proofOracleLength F l (n + 1)) :=
  edgeConsistencyQueryPositions nextLayer gamma₀ gamma₁ q.1
    (lastCoordinateFiberPoint fiberIndex q.2.2) q.2.1

/-- The proof position read by an Identity query `(i, b, t)`: component `b` of `P_{i,m+1}` at the
fiber point with last coordinate `t`. -/
def identityQueryPosition
    {F : Type*} [Fintype F] {l m : ℕ}
    (fiberIndex : Fin m → F) (q : identityQuerySlot F l) :
    Fin (proofOracleLength F l (m + 1)) :=
  proofOraclePosition (lastCoordinateFiberPoint fiberIndex q.2.2)
    (constraintSlot q.1 (Fin.last (m + 1)) q.2.1)

/-- The proof position read by a Zero Propagation query; equal to
`zeroPropagationQueryPosition`. -/
def zeroPropagationBranchPosition
    {F : Type*} [Fintype F] [OfNat F 0] {l d h : ℕ}
    (nodes : Fin h → F) (i : Fin l) (j : Fin d)
    (base : axisLineBase F d j) (b : Fin 2)
    (q : zeroPropagationQueryIndex F h) : Fin (proofOracleLength F l d) :=
  zeroPropagationQueryPosition nodes i j base b q

end

end
end PCP.BGHSV04
