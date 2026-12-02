import Slice.YoungBasis.Involution.HardClass.Decomp
import Slice.YoungBasis.Involution.HardClass.InsideOutsideTransport
import Slice.YoungBasis.Involution.GraphTerminal.Recursion
open Finset

namespace Slice

open BigOperators

/-!
# Vertex-set formulas under `transformEdgeSet`

For a permutation `π` preserving `I`, the heads of the `lab`-edges of `transformEdgeSet I π E` are
the image under `π` of the heads of the `lab`-edges of `outsideEdges I E` together with the tails
of the `lab`-edges of `insideEdges I E` (the inside edges are reversed);
symmetrically for tails (`inVertices_transformEdgeSet_eq_image_union`,
`outVertices_transformEdgeSet_eq_image_union`). As a consequence, the in-degree-one vertices of the
transformed edge set are described by the same unions pulled back along `π⁻¹`.

The interval-reversal invariance in the proof of Theorem 3.1 of Filmus, *Orthogonal basis for
functions over a slice of the Boolean hypercube* then reduces to showing that, for the terminal
interval, this union is the original set of heads and is stable under `π = reverseOnSet I`.
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-! ### Generic membership lemma for images under permutations -/

lemma mem_image_perm_iff (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ S.image π ↔ (π⁻¹ x) ∈ S := by
  classical
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact Finset.mem_image.mpr ⟨π⁻¹ x, hx, by simp⟩

/-! ### Simplify the decomposition using `inVertices/outVertices` -/

/-- If `π` preserves `I`, the heads of the `lab`-edges of `transformEdgeSet I π E` are the image
under `π` of the heads of the `lab`-edges outside `I` and the tails of the `lab`-edges inside
`I`. -/
lemma inVertices_transformEdgeSet_eq_image_union
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (lab : EdgeLabel) :
    inVertices (n := n) (transformEdgeSet (n := n) I π E) lab =
      ((inVertices (n := n) (outsideEdges (n := n) I E) lab) ∪
          (outVertices (n := n) (insideEdges (n := n) I E) lab)).image π := by
  classical
  have hraw :=
    inVertices_transformEdgeSet_eq_image (n := n) (I := I) (π := π) (hπI := hπI) (E := E) (lab := lab)
  refine (hraw.trans ?_)
  apply Finset.ext
  intro x
  simp [ inVertices, outVertices, insideEdges_filter_label, outsideEdges_filter_label]

/-- If `π` preserves `I`, the tails of the `lab`-edges of `transformEdgeSet I π E` are the image
under `π` of the tails of the `lab`-edges outside `I` and the heads of the `lab`-edges inside
`I`. -/
lemma outVertices_transformEdgeSet_eq_image_union
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (lab : EdgeLabel) :
    outVertices (n := n) (transformEdgeSet (n := n) I π E) lab =
      ((outVertices (n := n) (outsideEdges (n := n) I E) lab) ∪
          (inVertices (n := n) (insideEdges (n := n) I E) lab)).image π := by
  classical
  have hraw :=
    outVertices_transformEdgeSet_eq_image (n := n) (I := I) (π := π) (hπI := hπI) (E := E) (lab := lab)
  refine (hraw.trans ?_)
  apply Finset.ext
  intro x
  simp [ inVertices, outVertices, insideEdges_filter_label, outsideEdges_filter_label]

/-! ### Membership reformulations -/

lemma mem_inVertices_transformEdgeSet_iff_mem_preimage_union
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (lab : EdgeLabel) (x : Fin n) :
    x ∈ inVertices (n := n) (transformEdgeSet (n := n) I π E) lab ↔
      (π⁻¹ x) ∈
        (inVertices (n := n) (outsideEdges (n := n) I E) lab ∪
          outVertices (n := n) (insideEdges (n := n) I E) lab) := by
  classical
  rw [inVertices_transformEdgeSet_eq_image_union (n := n) (I := I) (π := π) (hπI := hπI)
    (E := E) (lab := lab)]
  simpa [mem_image_perm_iff] using
    (mem_image_perm_iff (n := n)
      (S := (inVertices (n := n) (outsideEdges (n := n) I E) lab ∪
        outVertices (n := n) (insideEdges (n := n) I E) lab))
      (π := π) (x := x))

lemma mem_outVertices_transformEdgeSet_iff_mem_preimage_union
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (lab : EdgeLabel) (x : Fin n) :
    x ∈ outVertices (n := n) (transformEdgeSet (n := n) I π E) lab ↔
      (π⁻¹ x) ∈
        (outVertices (n := n) (outsideEdges (n := n) I E) lab ∪
          inVertices (n := n) (insideEdges (n := n) I E) lab) := by
  classical
  rw [outVertices_transformEdgeSet_eq_image_union (n := n) (I := I) (π := π) (hπI := hπI)
    (E := E) (lab := lab)]
  simpa [mem_image_perm_iff] using
    (mem_image_perm_iff (n := n)
      (S := (outVertices (n := n) (outsideEdges (n := n) I E) lab ∪
        inVertices (n := n) (insideEdges (n := n) I E) lab))
      (π := π) (x := x))

/-! ### `inDegOneVertex` in terms of `inVertices` -/

omit [DecidableEq (Fin n)] in
lemma inIncidentLabel_firstEdges_iff_mem_inVertices (E : Finset (LabeledEdge n)) (x : Fin n) :
    inIncidentLabel (n := n) x (firstEdges (n := n) E) ↔ x ∈ inVertices (n := n) E EdgeLabel.first := by
  classical
  simp [GraphTerminal.firstEdges, GraphTerminal.inVertices]

omit [DecidableEq (Fin n)] in
lemma inIncidentLabel_secondEdges_iff_mem_inVertices (E : Finset (LabeledEdge n)) (x : Fin n) :
    inIncidentLabel (n := n) x (secondEdges (n := n) E) ↔ x ∈ inVertices (n := n) E EdgeLabel.second := by
  classical
  simp [GraphTerminal.secondEdges, GraphTerminal.inVertices]

omit [DecidableEq (Fin n)] in
lemma inDegOneVertex_iff_xor_mem_inVertices (E : Finset (LabeledEdge n)) (x : Fin n) :
    inDegOneVertex (n := n) E x ↔
      Xor (x ∈ inVertices (n := n) E EdgeLabel.first)
        (x ∈ inVertices (n := n) E EdgeLabel.second) := by
  classical
  simp [GraphTerminal.inDegOneVertex, Slice.inDegOne, GraphTerminal.firstEdges,
    GraphTerminal.secondEdges, GraphTerminal.inVertices]

omit [DecidableEq (Fin n)] in
lemma mem_inDegOneVertices_iff_xor_mem_inVertices (E : Finset (LabeledEdge n)) (x : Fin n) :
    x ∈ inDegOneVertices (n := n) E ↔
      Xor (x ∈ inVertices (n := n) E EdgeLabel.first)
        (x ∈ inVertices (n := n) E EdgeLabel.second) := by
  classical
  simpa [GraphTerminal.mem_inDegOneVertices_iff] using
    (inDegOneVertex_iff_xor_mem_inVertices (n := n) (E := E) (x := x))

/-! ### `inDegOneVertices` under `transformEdgeSet` (pulled back along `π⁻¹`) -/

/-- If `π` preserves `I`, `x` is an in-degree-one vertex of `transformEdgeSet I π E` iff `π⁻¹ x`
lies in exactly one of the two sets `inVertices (outsideEdges I E) lab ∪
outVertices (insideEdges I E) lab`, for `lab = first` and `lab = second`. -/
lemma mem_inDegOneVertices_transformEdgeSet_iff_mem_preimage_unions
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (x : Fin n) :
    x ∈ inDegOneVertices (n := n) (transformEdgeSet (n := n) I π E) ↔
      Xor
        ((π⁻¹ x) ∈
          (inVertices (n := n) (outsideEdges (n := n) I E) EdgeLabel.first ∪
            outVertices (n := n) (insideEdges (n := n) I E) EdgeLabel.first))
        ((π⁻¹ x) ∈
          (inVertices (n := n) (outsideEdges (n := n) I E) EdgeLabel.second ∪
            outVertices (n := n) (insideEdges (n := n) I E) EdgeLabel.second)) := by
  classical
  have hx :
      x ∈ inDegOneVertices (n := n) (transformEdgeSet (n := n) I π E) ↔
        Xor (x ∈ inVertices (n := n) (transformEdgeSet (n := n) I π E) EdgeLabel.first)
          (x ∈ inVertices (n := n) (transformEdgeSet (n := n) I π E) EdgeLabel.second) :=
    mem_inDegOneVertices_iff_xor_mem_inVertices (n := n) (E := transformEdgeSet (n := n) I π E) (x := x)
  have hfirst :
      (x ∈ inVertices (n := n) (transformEdgeSet (n := n) I π E) EdgeLabel.first) ↔
        (π⁻¹ x) ∈
          (inVertices (n := n) (outsideEdges (n := n) I E) EdgeLabel.first ∪
            outVertices (n := n) (insideEdges (n := n) I E) EdgeLabel.first) :=
    mem_inVertices_transformEdgeSet_iff_mem_preimage_union (n := n) (I := I) (π := π) (hπI := hπI)
      (E := E) (lab := EdgeLabel.first) (x := x)
  have hsecond :
      (x ∈ inVertices (n := n) (transformEdgeSet (n := n) I π E) EdgeLabel.second) ↔
        (π⁻¹ x) ∈
          (inVertices (n := n) (outsideEdges (n := n) I E) EdgeLabel.second ∪
            outVertices (n := n) (insideEdges (n := n) I E) EdgeLabel.second) :=
    mem_inVertices_transformEdgeSet_iff_mem_preimage_union (n := n) (I := I) (π := π) (hπI := hπI)
      (E := E) (lab := EdgeLabel.second) (x := x)
  simpa [hfirst, hsecond] using hx

end

end GraphTerminal

end Slice
