import Slice.YoungBasis.Expansion
import Slice.YoungBasis.Orthogonality.Swap
import Slice.YoungBasis.Basic
open Finset

namespace Slice

open BigOperators

/-!
# Orthogonality of `chiB` from pairwise cancellation

`χ_B = ∑_{A < B} χ_{A,B}`, so `χ_B` and `χ_{B'}` are orthogonal on the slice when every pair of
terms is. This file combines that reduction with the swap criterion of
`Slice.YoungBasis.Orthogonality.Swap`: `χ_B ⊥ χ_{B'}` whenever
`|(A ∪ B) ∩ (A' ∪ B')| < |A|` for all `A < B` and `A' < B'`.
-/

section ChiBOrthogonal

variable {n r d d' : ℕ} [DecidableEq (Fin n)]

/-- If `|(A ∪ B) ∩ (A' ∪ B')| < |A|` for all `A ∈ belowSets B` and `A' ∈ belowSets B'`, then the
restrictions of `χ_B` and `χ_{B'}` to the slice are orthogonal. -/
lemma sliceInner_restrictSlice_chiB_eq_zero_of_union_card_inter_lt
    (B : TopSet n d) (B' : TopSet n d')
    (hinter :
      ∀ A ∈ YoungBasis.belowSets B.val,
        ∀ A' ∈ YoungBasis.belowSets B'.val,
          ((A ∪ B.val) ∩ (A' ∪ B'.val)).card < A.card) :
    YoungBasis.sliceInner (n := n) (r := r)
        (restrictSlice (n := n) (r := r) (YoungBasis.chiB B))
        (restrictSlice (n := n) (r := r) (YoungBasis.chiB B')) = 0 := by
  classical
  refine
    sliceInner_restrictSlice_chiB_eq_zero_of_pairwise_zero (n := n) (r := r)
      (B := B) (B' := B') ?_
  intro A hA A' hA'
  have hcard : A.card = B.val.card := YoungBasis.mem_belowSets_card_eq (n := n) (A := A) (B := B.val) hA
  have hcard' : A'.card = B'.val.card :=
    YoungBasis.mem_belowSets_card_eq (n := n) (A := A') (B := B'.val) hA'
  have hdisj : Disjoint A B.val :=
    YoungBasis.mem_belowSets_disjoint (n := n) (A := A) (B := B.val) hA
  have hdisj' : Disjoint A' B'.val :=
    YoungBasis.mem_belowSets_disjoint (n := n) (A := A') (B := B'.val) hA'
  have hinter' : ((A ∪ B.val) ∩ (A' ∪ B'.val)).card < A.card := hinter A hA A' hA'
  simpa using
    (sliceInner_restrictSlice_chiAB_orthogonal_of_union_card_inter_lt (n := n) (r := r)
      (A := A) (B := B.val) (A' := A') (B' := B'.val) hcard hcard' hdisj hinter')

end ChiBOrthogonal

end Slice
