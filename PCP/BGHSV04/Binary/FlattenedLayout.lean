import PCP.BGHSV04.Basic
import Codes.Spielman.Family

/-!
# Flattened layout of an ECC-augmented proof oracle

For a proof of `proofLen` positions, each carrying an `a`-bit original symbol together with a
block of `testBlockLength a` bits (the Spielman block length), `testFlattened` lays the blocks
out as one binary word of length `proofLen * (a + testBlockLength a)` (original bits first in
each block). `testFlattened_original` checks that position
`testOriginalPosition a proofLen i j` of the flattened word reads bit `j` of the original symbol
at position `i`.
-/

namespace PCP.BGHSV04
section

open PCP
open Codes.Spielman

noncomputable section

/-- The block length `b` of the Spielman code on `a`-bit messages. -/
def testBlockLength (a : ℕ) : ℕ := spielmanECCFamily.blockLength a

/-- The length `proofLen * (a + b)` of the flattened binary proof. -/
def testProofLength (a proofLen : ℕ) : ℕ := proofLen * (a + testBlockLength a)

/-- The position of bit `j` of the original symbol at proof position `i` in the flattened word:
bit `j` of block `i`. -/
def testOriginalPosition (a proofLen : ℕ) (i : Fin proofLen) (j : Fin a) :
    Fin (testProofLength a proofLen) :=
  ⟨i.val * (a + testBlockLength a) + j.val, by
    dsimp [testProofLength]
    have hj : j.val < a + testBlockLength a :=
      Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)
    have hstep : i.val * (a + testBlockLength a) + j.val <
        (i.val + 1) * (a + testBlockLength a) := by
      simpa [Nat.succ_mul] using Nat.add_lt_add_left hj (i.val * (a + testBlockLength a))
    have hblock : (i.val + 1) * (a + testBlockLength a) ≤
        proofLen * (a + testBlockLength a) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
    exact hstep.trans_le hblock⟩

/-- The flattened binary word whose `i`-th block is `π i` followed by `τ i`. -/
def testFlattened (a proofLen : ℕ) (π : Fin proofLen → Fin a → Bool)
    (τ : Fin proofLen → Fin (testBlockLength a) → Bool) :
    Fin (testProofLength a proofLen) → Bool :=
  fun p =>
    let ij : Fin proofLen × Fin (a + testBlockLength a) := finProdFinEquiv.symm p
    Fin.addCases (fun j => π ij.1 j) (fun j => τ ij.1 j) ij.2

/-- The flattened word reads bit `j` of the original symbol at position `i` at
`testOriginalPosition a proofLen i j`. -/
theorem testFlattened_original (a proofLen : ℕ)
    (π : Fin proofLen → Fin a → Bool)
    (τ : Fin proofLen → Fin (testBlockLength a) → Bool)
    (i : Fin proofLen) (j : Fin a) :
    testFlattened a proofLen π τ (testOriginalPosition a proofLen i j) = π i j := by
  have hpos : testOriginalPosition a proofLen i j =
      finProdFinEquiv (i, Fin.castAdd (testBlockLength a) j) := by
    apply Fin.ext
    simp [testOriginalPosition, testProofLength, finProdFinEquiv]
    ac_rfl
  rw [hpos]
  simp [testFlattened]

end
end
end PCP.BGHSV04
