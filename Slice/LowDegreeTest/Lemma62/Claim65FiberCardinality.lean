import Slice.LowDegreeTest.Lemma62.Claim65OverlapCounts

/-!
# Boolean-cube lifts of the Claim 6.5 overlap fibers

The overlap fibers in the proof of Claim 6.5 of TR26-152 are the products of the whole cube
`BooleanCube n₁` with the canonical overlap sets `claim65_starOverlapSet` and
`claim65_matchingOverlapSet`. The endpoint conditions constrain only the slice coordinates, so
the cube contributes an independent factor `2 ^ n₁` to each cardinality. These cardinalities are
the denominators in the polynomial distance argument on an overlap fiber.
-/

namespace Slice.LowDegreeTest

open Gaussian

/-- The star overlap fiber `BooleanCube n₁ × claim65_starOverlapSet hn b`. -/
def claim65_starOverlapFiber {n₁ n : ℕ} (hn : 2 ≤ n) (b : Fin 2) :
    Finset (BooleanCube n₁ × Slice (2 * n) n) :=
  (Finset.univ : Finset (BooleanCube n₁)).product
    (claim65_starOverlapSet hn b)

/-- The matching overlap fiber `BooleanCube n₁ × claim65_matchingOverlapSet hn b c`. -/
def claim65_matchingOverlapFiber {n₁ n : ℕ} (hn : 2 ≤ n) (b c : Fin 2) :
    Finset (BooleanCube n₁ × Slice (2 * n) n) :=
  (Finset.univ : Finset (BooleanCube n₁)).product
    (claim65_matchingOverlapSet hn b c)

lemma claim65_starOverlapFiber_card {n₁ n : ℕ} (hn : 2 ≤ n) (b : Fin 2) :
    (claim65_starOverlapFiber (n₁ := n₁) hn b).card =
      2 ^ n₁ * (2 * n - 3).choose (n - 1) := by
  change ((Finset.univ : Finset (BooleanCube n₁)).product
    (claim65_starOverlapSet hn b)).card = _
  calc
    _ = (Finset.univ : Finset (BooleanCube n₁)).card *
        (claim65_starOverlapSet hn b).card := Finset.card_product _ _
    _ = 2 ^ n₁ * (2 * n - 3).choose (n - 1) := by
      simp [BooleanCube, claim65_starOverlapSet_card hn b]

lemma claim65_matchingOverlapFiber_card {n₁ n : ℕ} (hn : 2 ≤ n)
    (b c : Fin 2) :
    (claim65_matchingOverlapFiber (n₁ := n₁) hn b c).card =
      2 ^ n₁ * (2 * n - 4).choose (n - 2) := by
  change ((Finset.univ : Finset (BooleanCube n₁)).product
    (claim65_matchingOverlapSet hn b c)).card = _
  calc
    _ = (Finset.univ : Finset (BooleanCube n₁)).card *
        (claim65_matchingOverlapSet hn b c).card := Finset.card_product _ _
    _ = 2 ^ n₁ * (2 * n - 4).choose (n - 2) := by
      simp [BooleanCube, claim65_matchingOverlapSet_card hn b c]

end Slice.LowDegreeTest
