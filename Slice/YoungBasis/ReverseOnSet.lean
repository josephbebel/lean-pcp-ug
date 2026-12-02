import Slice.YoungBasis.ReverseOnIcc
open Finset

namespace Slice
open Boolean

open BigOperators

/-!
# Invariance of `chiAB` under `reverseOnSet`

If the finite set `I` is disjoint from `A ∪ B`, then the order reversal `reverseOnSet I` fixes
every point of `A ∪ B`, so permuting the variables of the Young-basis product `chiAB A B`
(Filmus, *Orthogonal basis for functions over a slice of the Boolean hypercube*) by it leaves the
polynomial unchanged (`chiAB_permute_reverseOnSet_eq_self_of_disjoint`). This is the special case
`σ = reverseOnSet I` of `chiAB_permute_eq_self_of_perm_fix_union`.
-/

section ReverseOnSetInvariance

variable {n : ℕ} [DecidableEq (Fin n)]

/-- `reverseOnSet I` fixes every point of `A ∪ B` when `A ∪ B` and `I` are disjoint. -/
lemma reverseOnSet_eq_of_mem_union_of_disjoint
    {A B I : Finset (Fin n)} {x : Fin n}
    (hdisj : Disjoint (A ∪ B) I) (hx : x ∈ A ∪ B) :
    reverseOnSet (n := n) I x = x := by
  classical
  have hxI : x ∉ I := by
    exact (Finset.disjoint_left.mp hdisj) hx
  simpa using (reverseOnSet_eq_of_not_mem (n := n) (I := I) (x := x) hxI)

/-- If `A ∪ B` is disjoint from `I`, permuting the variables of `chiAB A B` by the order reversal
`reverseOnSet I` leaves it unchanged. -/
lemma chiAB_permute_reverseOnSet_eq_self_of_disjoint
    (A B I : Finset (Fin n)) (hcard : A.card = B.card)
    (hdisjI : Disjoint (A ∪ B) I) :
    MultilinearPoly.permute (reverseOnSet (n := n) I) (YoungBasis.chiAB (n := n) A B) =
      YoungBasis.chiAB (n := n) A B := by
  classical
  -- `reverseOnSet I` fixes all points outside `I`, hence fixes `A ∪ B` under disjointness.
  have hfix : ∀ x ∈ A ∪ B, reverseOnSet (n := n) I x = x := by
    intro x hx
    exact reverseOnSet_eq_of_mem_union_of_disjoint (n := n) (A := A) (B := B) (I := I) hdisjI hx
  exact chiAB_permute_eq_self_of_perm_fix_union (n := n) (A := A) (B := B) hcard
    (σ := reverseOnSet (n := n) I) hfix

end ReverseOnSetInvariance

end Slice
