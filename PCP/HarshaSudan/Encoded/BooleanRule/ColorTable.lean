import PCP.HarshaSudan.BitIndex
import Mathlib.Tactic

/-! The finite theorem and proof color tables of the Boolean rule. -/

namespace PCP.HarshaSudan

/-- Theorem colors are either a wildcard, a port-tagged ternary rule, or a
unary final-layer rule. -/
abbrev BooleanRuleTheoremColor :=
  Option (Bool × Bool × Bool × ((Fin 3 → Bool) → Bool))

/-- Proof colors carry the vertex's first word bit together with its circuit value. -/
abbrev BooleanRuleProofColor := Bool × Bool

/-- The local constraint of `booleanRuleColorProblem`, given the theorem color `t` of a vertex and
the proof colors `a, b, c` of the vertex and its two neighbors. The wildcard `none` accepts
everything. A color `some (unary, selfTag, falseTag, table)` requires the first bit of `a` to be
`selfTag`; if `unary` it then checks `table` on `a`'s value alone, and otherwise it requires
exactly one neighbor to carry the tag `falseTag` and checks `table` on the values of `a`, the
`falseTag` neighbor and the other neighbor, in that order. -/
def ruleColorAccepted (t : BooleanRuleTheoremColor)
    (a b c : BooleanRuleProofColor) : Prop :=
  match t with
  | none => True
  | some (unary, selfTag, falseTag, table) =>
      a.1 = selfTag ∧
        if unary then table ![a.2, false, false] = true
        else
          (b.1 = falseTag ∧ c.1 ≠ falseTag ∧ table ![a.2, b.2, c.2] = true) ∨
          (c.1 = falseTag ∧ b.1 ≠ falseTag ∧ table ![a.2, c.2, b.2] = true)

instance decidableRuleColorAccepted (t : BooleanRuleTheoremColor)
    (a b c : BooleanRuleProofColor) : Decidable (ruleColorAccepted t a b c) := by
  unfold ruleColorAccepted
  cases t with
  | none => infer_instance
  | some data =>
    rcases data with ⟨unary, selfTag, falseTag, table⟩
    infer_instance

/-- The numbering of truth tables `(Fin 3 → Bool) → Bool` by `Fin 256`, through the binary
indices of the three inputs and of the eight table entries. -/
def booleanRuleTableIndex : ((Fin 3 → Bool) → Bool) ≃ Fin 256 :=
  (Equiv.arrowCongr (boolFunIndex 3) (Equiv.refl Bool)).trans (boolFunIndex 8)

/-- Decodes a theorem-color rank: `0` is the wildcard, and a positive rank `j + 1` gives three tag
bits from `j % 8` and an eight-entry truth table from `j / 8`. -/
def theoremColorOfCode (i : Fin 2049) : BooleanRuleTheoremColor :=
  if h : i.val = 0 then none else
    let j := i.val - 1
    let tag : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
    let tbl : Fin 256 := ⟨j / 8, by have hi := i.isLt; omega⟩
    let bits := (boolFunIndex 3).symm tag
    some (bits 0, bits 1, bits 2, booleanRuleTableIndex.symm tbl)

/-- Decode the two-bit proof color from its numeric rank. -/
def proofColorOfCode (i : Fin 4) : BooleanRuleProofColor :=
  let bits := (boolFunIndex 2).symm i
  (bits 0, bits 1)

/-- The constant first factor of each interpolation summand: the word for `0` if the color tuple
`w` satisfies the local rule, and for `1` otherwise (the indicator that `φ` does not vanish). -/
def colorRuleIndicatorWord (w : BooleanRuleTheoremColor ×
    BooleanRuleProofColor × BooleanRuleProofColor × BooleanRuleProofColor) :
    List Bool :=
  if ruleColorAccepted w.1 w.2.1 w.2.2.1 w.2.2.2 then [false] else [true]

/-- All tuples of numeric color codes in `Fin 2049 × Fin 4 × Fin 4 × Fin 4`, as an explicit list. -/
def colorQuadCodes : List (Fin 2049 × Fin 4 × Fin 4 × Fin 4) :=
  (List.finRange 2049).product
    ((List.finRange 4).product
      ((List.finRange 4).product (List.finRange 4)))

end PCP.HarshaSudan
