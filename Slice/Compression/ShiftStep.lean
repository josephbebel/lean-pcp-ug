import Slice.Compression.Step

/-!
# Shifted members of a compression step

Two membership criteria for `compressStep`: composing a shift with a disjoint shift, and a shift
with itself, lands in the compressed family.
-/

namespace Slice

/-- Composition of shifts with disjoint index pairs lands in `compressStep`.

Let `{i,j}` and `{i',j'}` be disjoint, and suppose both shifts fire on `U` (`j ∈ U`, `i ∉ U` and
`j' ∈ U`, `i' ∉ U`) and `Slice.shift i' j' U ∈ V`. Then the doubly shifted slice
`shift i' j' (shift i j U)` belongs to `compressStep i j V`: it is the `(i,j)`-shift of
`shift i' j' U`, since disjoint shifts commute (`Slice.shift_comm_of_disjoint`). -/
lemma shift_composition_in_compressStep_disjoint
    (i j i' j' : Fin n) (hij : i < j) (hi'j' : i' < j')
    (U : Slice n m) (V : Finset (Slice n m))
    (_hU : U ∈ V)
    (h_app : j ∈ U.val ∧ i ∉ U.val)
    (h_app' : j' ∈ U.val ∧ i' ∉ U.val)
    (h_disj : i ≠ i' ∧ i ≠ j' ∧ j ≠ i' ∧ j ≠ j')
    (hW_in_V : Slice.shift i' j' hi'j' U ∈ V) :
    Slice.shift i' j' hi'j' (Slice.shift i j hij U) ∈ compressStep i j hij V := by
  classical
  set W := Slice.shift i' j' hi'j' U
  set T := Slice.shift i j hij U
  set T' := Slice.shift i' j' hi'j' T
  -- `shift i' j' U` is a preimage in the image part of `compressStep`.
  rw [compressStep]
  apply Finset.mem_union_left
  apply Finset.mem_image.mpr
  use W, hW_in_V
  -- shift i j W = T' by commutativity
  exact Slice.shift_comm_of_disjoint i j i' j' hij hi'j' U h_app h_app' h_disj

/-- Self-composition of a shift lands in `compressStep` via idempotence.

Since `shift i j (shift i j U) = shift i j U` by `Slice.shift_idem`,
the result belongs to the image part of `compressStep i j V`. -/
lemma shift_composition_in_compressStep_idem
    (i j : Fin n) (hij : i < j)
    (U : Slice n m) (V : Finset (Slice n m))
    (hU : U ∈ V)
    (_h_app : j ∈ U.val ∧ i ∉ U.val) :
    Slice.shift i j hij (Slice.shift i j hij U) ∈ compressStep i j hij V := by
  classical
  -- By idempotence: shift i j (shift i j U) = shift i j U
  have h_idem : Slice.shift i j hij (Slice.shift i j hij U) = Slice.shift i j hij U :=
    Slice.shift_idem U
  rw [h_idem, compressStep]
  -- Show shift i j U ∈ image part (since U ∈ V)
  apply Finset.mem_union_left
  apply Finset.mem_image.mpr
  exact ⟨U, hU, rfl⟩

end Slice
