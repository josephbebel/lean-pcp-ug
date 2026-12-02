import Slice.YoungBasis.SwapInvariance
open Finset

namespace Slice

open BigOperators

/-!
# Swap orthogonality for `chiAB`

If `|(A ∪ B) ∩ (A' ∪ B')| < |A|`, the restrictions of `χ_{A,B}` and `χ_{A',B'}` to the slice are
orthogonal (`sliceInner_restrictSlice_chiAB_orthogonal_of_union_card_inter_lt`). This restates
`sliceInner_chiAB_eq_zero_of_union_card_inter_lt` from `Slice.YoungBasis.SwapInvariance` for the
restricted polynomials.
-/

section ChiABOrthogonalSwap

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- If `|(A ∪ B) ∩ (A' ∪ B')| < |A|`, the restrictions of `χ_{A,B}` and `χ_{A',B'}` to the slice
are orthogonal. -/
lemma sliceInner_restrictSlice_chiAB_orthogonal_of_union_card_inter_lt
    (A B A' B' : Finset (Fin n)) (hcard : A.card = B.card) (hcard' : A'.card = B'.card)
    (hdisj : Disjoint A B)
    (hinter : ((A ∪ B) ∩ (A' ∪ B')).card < A.card) :
    YoungBasis.sliceInner (n := n) (r := r)
        (restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B))
        (restrictSlice (n := n) (r := r) (YoungBasis.chiAB A' B')) = 0 := by
  simpa using
    (sliceInner_chiAB_eq_zero_of_union_card_inter_lt (n := n) (r := r)
      (A := A) (B := B) (A' := A') (B' := B') hcard hcard' hdisj hinter)

end ChiABOrthogonalSwap

end Slice
