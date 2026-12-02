import PCP.BGHSV04.Verifier.ProofOracle
import PCP.BGHSV04.Bundle.Basic
import PCP.BGHSV04.Verifier.TestPredicates
import PCP.BGHSV04.Verifier.LocalAcceptingCode
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The physical bundled proof oracle from §8.2

The flattened `ProofOracle` layout stores `(point, component)` as a proof position.  The bundling
step of §8.2 of Ben-Sasson, Goldreich, Harsha, Sudan, Vadhan, *Robust PCPs of proximity, shorter
PCPs and applications to coding*, does the opposite: a proof position is an ambient point of `F^m`
and the component index is part of the answer alphabet.  This file defines that layout, the
bundled proof oracle of Equation (5) and its binary encoding, and the bundled low-degree code; the
verifier can then use the same field readback lemmas as in the flattened layout while keeping the
component coordinate inside one local symbol.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

/-- The §8.2 answer alphabet: all assignment and constraint components at one point. -/
abbrev bundledProofAlphabet (F : Type*) (l m : ℕ) := proofOracleSlot l m → F

/-- A bundled proof has one position for each ambient point of `F^m`. -/
abbrev bundledProofLength (F : Type*) [Fintype F] (m : ℕ) :=
  Fintype.card (Fin m → F)

/-- The proof position of the ambient point `x`, under the canonical numbering of `Fin m → F`. -/
def bundledProofPosition
    {F : Type*} [Fintype F] {m : ℕ} (x : Fin m → F) :
    Fin (bundledProofLength F m) :=
  Fintype.equivFin (Fin m → F) x

theorem bundledProofLength_eq
    {F : Type*} [Fintype F] (m : ℕ) :
    bundledProofLength F m = Fintype.card F ^ m := by
  simp [bundledProofLength]

theorem bundledProofAlphabet_card_eq
    {F : Type*} [Fintype F] (l m : ℕ) :
    Fintype.card (bundledProofAlphabet F l m) =
      Fintype.card F ^ (l + (l * m + l) * 2) := by
  simp [bundledProofAlphabet, proofOracleSlot, Nat.mul_add, Nat.add_mul,
    Nat.mul_assoc, Nat.add_comm]

/-- The right cyclic shift used by Equation (5). -/
def rightCyclicShift
    {F : Type*} {m : ℕ} (x : Fin m → F) : Fin m → F :=
  fun i => x ((finRotate m).symm i)

theorem rightCyclicShift_injective
    {F : Type*} {m : ℕ} :
    Function.Injective (@rightCyclicShift F m) := by
  intro x y hxy
  funext i
  have h := congrFun hxy ((finRotate m) i)
  change x ((finRotate m).symm ((finRotate m) i)) =
    y ((finRotate m).symm ((finRotate m) i)) at h
  simpa only [Equiv.symm_apply_apply] using h

/-- The `k`-fold iterate of `rightCyclicShift`. -/
def rightCyclicShiftIterate
    {F : Type*} {m : ℕ} (k : ℕ) (x : Fin m → F) : Fin m → F :=
  (rightCyclicShift (F := F) (m := m))^[k] x

/-- Equation (5), with the component coordinate retained in the bundled symbol: at the point `x`,
assignment component `i` reads `assignment i` at `x` shifted `i / shiftHeight` times, and
constraint component `(i, j, b)` reads `constraint i j b` at `x` shifted `j + i / shiftHeight`
times. -/
def bundledPhysicalFieldOracle
    {F : Type*} {l m : ℕ}
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F) :
    (Fin m → F) → bundledProofAlphabet F l m
  | x, Sum.inl i =>
      assignment i (rightCyclicShiftIterate (i.val / shiftHeight) x)
  | x, Sum.inr (i, j, b) =>
      constraint i j b (rightCyclicShiftIterate (j.val + i.val / shiftHeight) x)

/-- The binary proof table indexed by physical points, before the block ECC is attached. -/
def bundledPhysicalBinaryProof
    {F : Type*} [Fintype F] {l m bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l m) ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F) :
    PCP.QueryProof (bundledProofLength F m) bundleBits :=
  fun p =>
    let x := (Fintype.equivFin (Fin m → F)).symm p
    fieldSymbolEncode (F := bundledProofAlphabet F l m) hcard
      (bundledPhysicalFieldOracle shiftHeight assignment constraint x)

theorem bundledPhysicalBinaryProof_at
    {F : Type*} [Fintype F] {l m bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l m) ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (x : Fin m → F) :
    bundledPhysicalBinaryProof hcard shiftHeight assignment constraint
        (bundledProofPosition x) =
      fieldSymbolEncode (F := bundledProofAlphabet F l m) hcard
        (bundledPhysicalFieldOracle shiftHeight assignment constraint x) := by
  simp [bundledPhysicalBinaryProof, bundledProofPosition]

theorem bundledPhysicalBinaryProof_decode_at
    {F : Type*} [Fintype F] {l m bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l m) ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (x : Fin m → F) :
    fieldSymbolDecode
        (F := bundledProofAlphabet F l m)
        (bundledPhysicalBinaryProof hcard shiftHeight assignment constraint
          (bundledProofPosition x)) =
      some (bundledPhysicalFieldOracle shiftHeight assignment constraint x) := by
  rw [bundledPhysicalBinaryProof_at]
  exact fieldSymbolDecode_encode hcard _

/-- The low-degree line code for one bundle component: functions `F → F` accepted by
`lowDegreeLineAccepts` with degree bound `assignmentDegree` for an assignment component and
`constraintDegree` for a constraint component. -/
def bundledLowDegreeComponentCode
    {F : Type*} [Field F] {l m assignmentDegree constraintDegree : ℕ}
    (s : proofOracleSlot l m) : Set (F → F) :=
  match s with
  | Sum.inl _ => {v | lowDegreeLineAccepts assignmentDegree v}
  | Sum.inr _ => {v | lowDegreeLineAccepts constraintDegree v}

/-- The bundled low-degree code on a line: words `F → bundledProofAlphabet F l m` whose every
component lies in its `bundledLowDegreeComponentCode`. -/
def bundledLowDegreeCode
    {F : Type*} [Field F] {l m assignmentDegree constraintDegree : ℕ} :
    Set (F → bundledProofAlphabet F l m) :=
  bundledCode (bundledLowDegreeComponentCode (F := F)
    (l := l) (m := m) (assignmentDegree := assignmentDegree)
    (constraintDegree := constraintDegree))

theorem bundledLowDegreeComponentCode_nonempty
    {F : Type*} [Field F] [Fintype F] {l m assignmentDegree constraintDegree : ℕ}
    (s : proofOracleSlot l m) :
    (bundledLowDegreeComponentCode (F := F)
      (l := l) (m := m) (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) s).Nonempty := by
  cases s with
  | inl i =>
      exact ⟨fun _ => 0, lowDegreeLineAccepts_zero assignmentDegree⟩
  | inr q =>
      exact ⟨fun _ => 0, lowDegreeLineAccepts_zero constraintDegree⟩

theorem bundledLowDegreeCode_nonempty
    {F : Type*} [Field F] [Fintype F] {l m assignmentDegree constraintDegree : ℕ} :
    (bundledLowDegreeCode (F := F)
      (l := l) (m := m) (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree)).Nonempty := by
  apply bundledCode_nonempty
  intro s
  exact bundledLowDegreeComponentCode_nonempty s

/-- The §8.2 low-degree transfer keeps the physical line coordinate intact. -/
theorem distanceToCode_bundledLowDegree_ge_component
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l m assignmentDegree constraintDegree : ℕ}
    (w : F → bundledProofAlphabet F l m)
    (s : proofOracleSlot l m) :
    distanceToCode (bundledLowDegreeCode (F := F)
        (l := l) (m := m) (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree)) w ≥
      distanceToCode (bundledLowDegreeComponentCode (F := F)
        (l := l) (m := m) (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) s)
        (fun t => w t s) := by
  apply distanceToCode_bundled_ge_coordinate
  exact bundledLowDegreeComponentCode_nonempty

/-- Exact bundled alphabets have no malformed binary proof symbols. -/
theorem bundledProof_no_invalid_symbol_of_card_eq
    {F : Type*} [Fintype F] {l m bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l m) = 2 ^ bundleBits)
    (proof : PCP.QueryProof (bundledProofLength F m) bundleBits) :
    ¬ ∃ p,
      fieldSymbolDecode (F := bundledProofAlphabet F l m) (proof p) = none := by
  rintro ⟨p, hp⟩
  rcases fieldSymbolDecode_total_of_card_eq hcard (proof p) with ⟨x, hx⟩
  rw [hx] at hp
  cases hp

end

end
end PCP.BGHSV04
