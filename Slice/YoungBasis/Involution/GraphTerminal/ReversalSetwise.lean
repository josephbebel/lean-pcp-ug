import Slice.YoungBasis.Involution.GraphTerminal.Invariance
import Slice.YoungBasis.Involution.GraphTerminal.Transform
open Finset

namespace Slice

open BigOperators

/-!
# Setwise invariance of `reverseOnSet`

If `I ⊆ S`, then `reverseOnSet I` maps `S` onto itself (`image_reverseOnSet_eq_of_subset`).
This is used with `componentFinset_transformEdgeSet_eq_image_componentFinset`, which describes a
component of the transformed graph as the image of a component under a permutation `π`: when
`π = reverseOnSet I` and the component contains `I`, the image is the component itself.
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-- If `I ⊆ S`, then `reverseOnSet I` maps `S` onto itself. -/
lemma image_reverseOnSet_eq_of_subset {I S : Finset (Fin n)} (hIS : I ⊆ S) :
    S.image (reverseOnSet (n := n) I) = S := by
  classical
  apply Finset.ext
  intro x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hyS, rfl⟩
    -- `reverseOnSet I` maps `S` into `S`: it preserves `I` and fixes everything outside `I`.
    by_cases hyI : y ∈ I
    · have : reverseOnSet (n := n) I y ∈ I :=
        (mem_iff_reverseOnSet_mem (n := n) (I := I) (x := y)).1 hyI
      exact hIS this
    · simpa [reverseOnSet_eq_of_not_mem (n := n) (I := I) (x := y) hyI] using hyS
  · intro hxS
    -- Every `x ∈ S` is the image of `reverseOnSet I x`, since `reverseOnSet I` is an involution.
    refine Finset.mem_image.mpr ?_
    refine ⟨reverseOnSet (n := n) I x, ?_, by
      have hinv : Function.Involutive (reverseOnSet (n := n) I) :=
        reverseOnSet_involutive (n := n) (I := I)
      simp [hinv x]⟩
    by_cases hxI : x ∈ I
    · have : reverseOnSet (n := n) I x ∈ I :=
        (mem_iff_reverseOnSet_mem (n := n) (I := I) (x := x)).1 hxI
      exact hIS this
    · simpa [reverseOnSet_eq_of_not_mem (n := n) (I := I) (x := x) hxI] using hxS

end

end GraphTerminal

end Slice

