import PCP.BGHSV04.Verifier.ProofOracle

/-!
# Finite query positions for the Zero Propagation test

For a fixed component and coordinate, the paper's Equation (4) reads both adjacent oracle
restrictions on one axis-parallel line and the predecessor values at the `H` nodes used in the
interpolation sum.  This file records those positions without asserting the separate low-degree
line predicate.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- Base points of the axis-parallel lines in direction `j`: the points with coordinate `j` equal
to `0`. -/
abbrev axisLineBase (F : Type*) [OfNat F 0] (d : ℕ) (j : Fin d) :=
  {x : Fin d → F // x j = 0}

/-- The point of the axis-parallel line through `base` in direction `j` with coordinate `j` equal
to `t`. -/
def axisLinePoint {F : Type*} [OfNat F 0] {d : ℕ} (j : Fin d)
    (base : axisLineBase F d j) (t : F) : Fin d → F :=
  Function.update base.1 j t

/-- Query slots of the Zero Propagation test: the two line restrictions (indexed by a side in
`Fin 2`) at every `t : F`, and the `h` interpolation nodes. -/
abbrev zeroPropagationQueryIndex (F : Type*) (h : ℕ) :=
  (Fin 2 × F) ⊕ Fin h

theorem zeroPropagationQueryIndex_card
    {F : Type*} [Fintype F] (h : ℕ) :
    Fintype.card (zeroPropagationQueryIndex F h) = 2 * Fintype.card F + h := by
  simp [zeroPropagationQueryIndex, Nat.mul_comm]

/-- The proof position of a Zero Propagation query for layer `i`, coordinate `j` and component `b`:
side `0` reads `P_{i,j+1}` and side `1` reads `P_{i,j}` on the axis-parallel line, and node `k`
reads `P_{i,j}` at the point with coordinate `j` equal to `nodes k`. -/
def zeroPropagationQueryPosition
    {F : Type*} [Fintype F] [OfNat F 0] {l d h : ℕ}
    (nodes : Fin h → F) (i : Fin l) (j : Fin d)
    (base : axisLineBase F d j) (b : Fin 2)
    (q : zeroPropagationQueryIndex F h) : Fin (proofOracleLength F l d) :=
  match q with
  | Sum.inl ⟨side, t⟩ =>
      let stage : Fin (d + 1) :=
        if side = 0 then j.succ else j.castSucc
      proofOraclePosition (axisLinePoint j base t) (constraintSlot i stage b)
  | Sum.inr k =>
      proofOraclePosition (axisLinePoint j base (nodes k))
        (constraintSlot i j.castSucc b)

/-- The interpolation-node query is the same physical position as the previous-line query.

The query index type keeps the node answer separate so a corrupted answer remains visible, but the
oracle position is not duplicated: Equation (4) reads the previous restriction at this point. -/
theorem zeroPropagationQueryPosition_inr_eq_previous
    {F : Type*} [Fintype F] [OfNat F 0] {l d h : ℕ}
    (nodes : Fin h → F) (i : Fin l) (j : Fin d)
    (base : axisLineBase F d j) (b : Fin 2) (k : Fin h) :
    zeroPropagationQueryPosition nodes i j base b (Sum.inr k) =
      zeroPropagationQueryPosition nodes i j base b
        (Sum.inl ((1 : Fin 2), nodes k)) := by
  simp [zeroPropagationQueryPosition]

/-- The field values at the positions of `zeroPropagationQueryPosition`, read from a field-valued
table. -/
def zeroPropagationFieldView
    {F : Type*} [OfNat F 0] {l d h : ℕ}
    (table : (Fin d → F) → proofOracleSlot l d → F)
    (nodes : Fin h → F) (i : Fin l) (j : Fin d)
    (base : axisLineBase F d j) (b : Fin 2)
    (q : zeroPropagationQueryIndex F h) : F :=
  match q with
  | Sum.inl ⟨side, t⟩ =>
      let stage : Fin (d + 1) :=
        if side = 0 then j.succ else j.castSucc
      table (axisLinePoint j base t) (constraintSlot i stage b)
  | Sum.inr k =>
      table (axisLinePoint j base (nodes k)) (constraintSlot i j.castSucc b)

/-- The field-view form of `zeroPropagationQueryPosition_inr_eq_previous`: the value at node `k`
is the previous-line value at `nodes k`. -/
theorem zeroPropagationFieldView_inr_eq_previous
    {F : Type*} [OfNat F 0] {l d h : ℕ}
    (table : (Fin d → F) → proofOracleSlot l d → F)
    (nodes : Fin h → F) (i : Fin l) (j : Fin d)
    (base : axisLineBase F d j) (b : Fin 2) (k : Fin h) :
    zeroPropagationFieldView table nodes i j base b (Sum.inr k) =
      zeroPropagationFieldView table nodes i j base b
        (Sum.inl ((1 : Fin 2), nodes k)) := by
  simp [zeroPropagationFieldView]

end

end
end PCP.BGHSV04
