import Slice.YoungBasis.QuadraticGraph.IntervalSelection
import Slice.YoungBasis.QuadraticGraph.Alternation
import Slice.YoungBasis.Orthogonality.SameDegree
import Slice.YoungBasis.ReverseOnIcc
import Slice.YoungBasis.Basic
open Finset

namespace Slice

open BigOperators

/-!
# The quadratic-product graph of a matching pair

The graph attached to one quadratic product `χ_{A,B} χ_{A',B'}` arising when `chiB B * chiB B'`
is expanded into `chiAB` terms, as used in the matching involution in the proof of Theorem 3.1 of
Filmus, *Orthogonal basis for functions over a slice of the Boolean hypercube* (an argument the
paper attributes to Wimmer and Friedgut).

For top sets `B, B'` and sets `A < B`, `A' < B'` (membership in `YoungBasis.belowSets`), this
file defines the labelled quadratic graph `quadGraphAB` and its in-degree-one vertex set
`inDegOneVerticesAB`, and shows that `B ≠ B'` gives an in-degree-one vertex and an in-degree-one
vertex in the chosen component.

The interval-reversal involution built on this graph is the tool for same-degree orthogonality
on the slice.
-/

section LocalSetup

variable {n r d : ℕ} [DecidableEq (Fin n)]

variable (B B' : TopSet n d)
variable {A A' : Finset (Fin n)}
variable (hA : A ∈ YoungBasis.belowSets B.val)
variable (hA' : A' ∈ YoungBasis.belowSets B'.val)

omit [DecidableEq (Fin n)] in
private lemma hcardA (hA : A ∈ YoungBasis.belowSets B.val) : A.card = B.val.card :=
  YoungBasis.mem_belowSets_card_eq (n := n) (A := A) (B := B.val) hA

omit [DecidableEq (Fin n)] in
private lemma hcardA' (hA' : A' ∈ YoungBasis.belowSets B'.val) : A'.card = B'.val.card :=
  YoungBasis.mem_belowSets_card_eq (n := n) (A := A') (B := B'.val) hA'

omit [DecidableEq (Fin n)] in
private lemma hdisjA (hA : A ∈ YoungBasis.belowSets B.val) : Disjoint A B.val :=
  YoungBasis.mem_belowSets_disjoint (n := n) (A := A) (B := B.val) hA

omit [DecidableEq (Fin n)] in
private lemma hdisjA' (hA' : A' ∈ YoungBasis.belowSets B'.val) : Disjoint A' B'.val :=
  YoungBasis.mem_belowSets_disjoint (n := n) (A := A') (B := B'.val) hA'

/-! ### The quadratic-product graph attached to `(A,B)` and `(A',B')`. -/

/-- The quadratic graph of the two matchings `A → B` and `A' → B'` (the generic `quadGraph`
with the cardinality and disjointness facts supplied by `A < B` and `A' < B'`). -/
noncomputable def quadGraphAB
    (hA : A ∈ YoungBasis.belowSets B.val) (hA' : A' ∈ YoungBasis.belowSets B'.val) :
    SimpleGraph (Fin n) :=
  quadGraph (n := n) (A₁ := A) (B₁ := B.val) (A₂ := A') (B₂ := B'.val)
    (hcard₁ := hcardA (B := B) (A := A) hA)
    (hcard₂ := hcardA' (B' := B') (A' := A') hA')
    (hdisj₁ := hdisjA (B := B) (A := A) hA)
    (hdisj₂ := hdisjA' (B' := B') (A' := A') hA')

/-- The vertices that are the head of an edge of exactly one of the two matchings `A → B`,
`A' → B'`. -/
noncomputable def inDegOneVerticesAB
    (hA : A ∈ YoungBasis.belowSets B.val) (hA' : A' ∈ YoungBasis.belowSets B'.val) :
    Finset (Fin n) :=
  inDegOneVertices (n := n) (A₁ := A) (B₁ := B.val) (A₂ := A') (B₂ := B'.val)
    (hcard₁ := hcardA (B := B) (A := A) hA)
    (hcard₂ := hcardA' (B' := B') (A' := A') hA')

/-! ### Nonemptiness: `B ≠ B'` gives an `inDegOne` vertex and hence a chosen component. -/

lemma inDegOneVerticesAB_nonempty_of_Bne (hBne : B.val ≠ B'.val) :
    (inDegOneVerticesAB (n := n) (B := B) (B' := B') (A := A) (A' := A') hA hA').Nonempty := by
  classical
  -- This is exactly `inDegOneSet_nonempty_of_ne`, specialized to our labeled edge sets.
  simpa [inDegOneVerticesAB, inDegOneVertices] using
    (inDegOneSet_nonempty_of_ne (n := n)
      (A₁ := A) (B₁ := B.val) (A₂ := A') (B₂ := B'.val)
      (hcard₁ := hcardA (B := B) (A := A) hA)
      (hcard₂ := hcardA' (B' := B') (A' := A') hA')
      hBne)

lemma chosenComponentAB_exists_inDegOne_of_Bne (hBne : B.val ≠ B'.val) :
    ∃ y : Fin n,
      y ∈ inDegOneVerticesAB (n := n) (B := B) (B' := B') (A := A) (A' := A') hA hA' ∧
        y ∈ chosenComponent (n := n) (A₁ := A) (B₁ := B.val) (A₂ := A') (B₂ := B'.val)
          (hcard₁ := hcardA (B := B) (A := A) hA)
          (hcard₂ := hcardA' (B' := B') (A' := A') hA')
          (hdisj₁ := hdisjA (B := B) (A := A) hA)
          (hdisj₂ := hdisjA' (B' := B') (A' := A') hA')
          hBne := by
  classical
  -- Unpack the generic lemma for the chosen component.
  simpa [inDegOneVerticesAB, inDegOneVertices] using
    (chosenComponent_has_inDegOneVertex (n := n)
      (A₁ := A) (B₁ := B.val) (A₂ := A') (B₂ := B'.val)
      (hcard₁ := hcardA (B := B) (A := A) hA)
      (hcard₂ := hcardA' (B' := B') (A' := A') hA')
      (hdisj₁ := hdisjA (B := B) (A := A) hA)
      (hdisj₂ := hdisjA' (B' := B') (A' := A') hA')
      hBne)

end LocalSetup

end Slice
