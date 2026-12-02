import Mathlib.Data.Finset.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Permutation actions on blocks

The image `permOnBlock σ A` of a finset `A ⊆ Fin n` under a permutation `σ`, and its cardinality.
-/

namespace Slice
/-- The image of a finset under a permutation `σ : Perm (Fin n)`. -/
def permOnBlock (σ : Equiv.Perm (Fin n))
  (A : Finset (Fin n)) : Finset (Fin n) := A.image σ

@[simp] lemma card_permOnBlock (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
  (permOnBlock σ A).card = A.card := by
  classical
  simp [permOnBlock, Finset.card_image_iff]
end Slice
