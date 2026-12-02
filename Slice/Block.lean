import Mathlib.Data.Finset.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# The initial block `{0, ..., r-1}`

The initial segment `block n r hr = {0, 1, ..., r-1} ⊆ Fin n` and its cardinality.
-/

namespace Slice
/-- The initial segment block `{0, 1, ..., r-1} ⊆ Fin n`.

This is the canonical `r`-element block consisting of the first `r` elements,
constructed by embedding `Fin r` into `Fin n` via `Fin.castLE`. -/
def block (n : ℕ) (r : ℕ) (hr : r ≤ n) : Finset (Fin n) :=
  Finset.image (fun i : Fin r => Fin.castLE hr i) Finset.univ

@[simp]
lemma mem_block {n r : ℕ} (hr : r ≤ n) {x : Fin n} :
  x ∈ block n r hr ↔ ∃ i : Fin r, Fin.castLE hr i = x := by
  classical
  simp [block]

/-- The initial segment block has cardinality `r`. -/
lemma card_block (n r : ℕ) (hr : r ≤ n) :
  (block n r hr).card = r := by
  classical
  have hinj : Function.Injective (fun i : Fin r => Fin.castLE hr i) :=
    Fin.castLE_injective hr
  simpa [block, Finset.card_univ] using
    Finset.card_image_of_injective (Finset.univ : Finset (Fin r)) hinj
end Slice
