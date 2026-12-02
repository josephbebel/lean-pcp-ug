import Slice.YoungBasis.Involution.HardClass.InsideOutsideTransport
import Slice.YoungBasis.Involution.IncidentPermute
import Slice.YoungBasis.Involution.HardClass.Decomp
open Finset

namespace Slice

open BigOperators

/-!
# Inside edges flip under `transformEdgeSet`

For a permutation `π` preserving `I`, the edge transform `transformEdge I π` sends an edge with
both endpoints in `I` to its image under `π` with the orientation reversed. Hence, on
`insideEdges I E`, being the head of a transformed edge at `x` is the same as being the tail of
an original edge at `π⁻¹ x`, and vice versa; per label, the heads of the transformed inside edges
are the image under `π` of the tails of the original ones
(`inVertices_transformEdgeSet_insideEdges_eq_image_outVertices`).
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

lemma transformEdge_eq_flipLabeledEdge_permuteLabeledEdge_of_edgeInside
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I) (e : LabeledEdge n)
    (he : edgeInside (n := n) I e) :
    transformEdge (n := n) I π e =
      flipLabeledEdge (n := n) (permuteLabeledEdge (n := n) π e) := by
  classical
  have hπ : π e.1.1 ∈ I ∧ π e.1.2 ∈ I := by
    exact ⟨(hπI _).1 he.1, (hπI _).1 he.2⟩
  -- In the inside case, `flipInside` takes the `flipLabeledEdge` branch.
  simp [transformEdge, flipInside, permuteLabeledEdge, hπ]

lemma transformEdgeSet_insideEdges_eq_image_flip_permute
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) :
    transformEdgeSet (n := n) I π (insideEdges (n := n) I E) =
      (permuteLabeledEdgeSet (n := n) π (insideEdges (n := n) I E)).image (flipLabeledEdge (n := n)) := by
  classical
  apply Finset.ext
  intro e
  constructor
  · intro he
    rcases (mem_transformEdgeSet_iff (n := n) (I := I) (π := π)
      (E := insideEdges (n := n) I E) (e := e)).1 he with ⟨e', he', rfl⟩
    have heIn : edgeInside (n := n) I e' :=
      (mem_insideEdges_iff (n := n) (I := I) (E := E) (e := e')).1 he' |>.2
    -- Replace `transformEdge` by `flip ∘ permute` for inside edges.
    have hte :
        transformEdge (n := n) I π e' =
          flipLabeledEdge (n := n) (permuteLabeledEdge (n := n) π e') :=
      transformEdge_eq_flipLabeledEdge_permuteLabeledEdge_of_edgeInside (n := n)
        (I := I) (π := π) (hπI := hπI) (e := e') heIn
    refine Finset.mem_image.mpr ?_
    refine ⟨permuteLabeledEdge (n := n) π e', ?_, by simp [hte]⟩
    refine Finset.mem_image.mpr ?_
    exact ⟨e', he', rfl⟩
  · intro he
    rcases Finset.mem_image.mp he with ⟨eπ, heπ, rfl⟩
    rcases Finset.mem_image.mp heπ with ⟨e', he', rfl⟩
    have heIn : edgeInside (n := n) I e' :=
      (mem_insideEdges_iff (n := n) (I := I) (E := E) (e := e')).1 he' |>.2
    have hte :
        transformEdge (n := n) I π e' =
          flipLabeledEdge (n := n) (permuteLabeledEdge (n := n) π e') :=
      transformEdge_eq_flipLabeledEdge_permuteLabeledEdge_of_edgeInside (n := n)
        (I := I) (π := π) (hπI := hπI) (e := e') heIn
    refine (mem_transformEdgeSet_iff (n := n) (I := I) (π := π)
      (E := insideEdges (n := n) I E) (e := flipLabeledEdge (n := n) (permuteLabeledEdge (n := n) π e'))).2 ?_
    exact ⟨e', he', by simp [hte]⟩

/-- If `π` preserves `I`, `x` is the head of an edge of `transformEdgeSet I π (insideEdges I E)`
iff `π⁻¹ x` is the tail of an edge of `insideEdges I E`. -/
lemma inIncidentLabel_transformEdgeSet_insideEdges_iff
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (x : Fin n) :
    inIncidentLabel (n := n) x (transformEdgeSet (n := n) I π (insideEdges (n := n) I E)) ↔
      outIncidentLabel (n := n) (π⁻¹ x) (insideEdges (n := n) I E) := by
  classical
  -- Use the explicit `flip ∘ permute` description of the transformed inside-edges.
  have hset :
      transformEdgeSet (n := n) I π (insideEdges (n := n) I E) =
        (permuteLabeledEdgeSet (n := n) π (insideEdges (n := n) I E)).image (flipLabeledEdge (n := n)) :=
    transformEdgeSet_insideEdges_eq_image_flip_permute (n := n) (I := I) (π := π) (hπI := hπI) (E := E)
  -- `flipLabeledEdge` swaps source/target, so incoming becomes outgoing.
  constructor
  · rintro ⟨e, he, hx⟩
    have he' : e ∈ (permuteLabeledEdgeSet (n := n) π (insideEdges (n := n) I E)).image (flipLabeledEdge (n := n)) := by
      simpa [hset] using he
    rcases Finset.mem_image.mp he' with ⟨eπ, heπ, rfl⟩
    -- `hx` is about the target of `flipLabeledEdge eπ`, i.e. the source of `eπ`.
    have hx' : eπ.1.1 = x := by
      simpa [flipLabeledEdge] using hx
    -- Pull back along the permutation to get an outgoing edge at `π⁻¹ x` in the original set.
    have : outIncidentLabel (n := n) (π⁻¹ x) (insideEdges (n := n) I E) := by
      -- `heπ` provides `eπ = permuteLabeledEdge π e0` for some `e0 ∈ insideEdges I E`.
      rcases Finset.mem_image.mp heπ with ⟨e0, he0, rfl⟩
      refine ⟨e0, he0, ?_⟩
      -- `(permuteLabeledEdge π e0).src = x` gives `e0.src = π⁻¹ x`.
      have : π e0.1.1 = x := by
        simpa [permuteLabeledEdge] using hx'
      have := congrArg (fun y => π⁻¹ y) this
      simpa using this
    exact this
  · rintro ⟨e0, he0, hx0⟩
    -- Push forward to an incoming edge after permute+flip.
    refine ⟨flipLabeledEdge (n := n) (permuteLabeledEdge (n := n) π e0), ?_, ?_⟩
    · have : flipLabeledEdge (n := n) (permuteLabeledEdge (n := n) π e0) ∈
          (permuteLabeledEdgeSet (n := n) π (insideEdges (n := n) I E)).image (flipLabeledEdge (n := n)) := by
        refine Finset.mem_image.mpr ?_
        refine ⟨permuteLabeledEdge (n := n) π e0, ?_, rfl⟩
        refine Finset.mem_image.mpr ?_
        exact ⟨e0, he0, rfl⟩
      simpa [hset] using this
    · have : π e0.1.1 = x := by
        have := congrArg (fun y => π y) hx0
        simpa using this
      simp [flipLabeledEdge, permuteLabeledEdge, this]

/-- If `π` preserves `I`, `x` is the tail of an edge of `transformEdgeSet I π (insideEdges I E)`
iff `π⁻¹ x` is the head of an edge of `insideEdges I E`. -/
lemma outIncidentLabel_transformEdgeSet_insideEdges_iff
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (x : Fin n) :
    outIncidentLabel (n := n) x (transformEdgeSet (n := n) I π (insideEdges (n := n) I E)) ↔
      inIncidentLabel (n := n) (π⁻¹ x) (insideEdges (n := n) I E) := by
  classical
  -- Same proof as for incoming, swapping roles.
  have hset :
      transformEdgeSet (n := n) I π (insideEdges (n := n) I E) =
        (permuteLabeledEdgeSet (n := n) π (insideEdges (n := n) I E)).image (flipLabeledEdge (n := n)) :=
    transformEdgeSet_insideEdges_eq_image_flip_permute (n := n) (I := I) (π := π) (hπI := hπI) (E := E)
  constructor
  · rintro ⟨e, he, hx⟩
    have he' : e ∈ (permuteLabeledEdgeSet (n := n) π (insideEdges (n := n) I E)).image (flipLabeledEdge (n := n)) := by
      simpa [hset] using he
    rcases Finset.mem_image.mp he' with ⟨eπ, heπ, rfl⟩
    have hx' : eπ.1.2 = x := by
      simpa [flipLabeledEdge] using hx
    have : inIncidentLabel (n := n) (π⁻¹ x) (insideEdges (n := n) I E) := by
      rcases Finset.mem_image.mp heπ with ⟨e0, he0, rfl⟩
      refine ⟨e0, he0, ?_⟩
      have : π e0.1.2 = x := by
        simpa [permuteLabeledEdge] using hx'
      have := congrArg (fun y => π⁻¹ y) this
      simpa using this
    exact this
  · rintro ⟨e0, he0, hx0⟩
    refine ⟨flipLabeledEdge (n := n) (permuteLabeledEdge (n := n) π e0), ?_, ?_⟩
    · have : flipLabeledEdge (n := n) (permuteLabeledEdge (n := n) π e0) ∈
          (permuteLabeledEdgeSet (n := n) π (insideEdges (n := n) I E)).image (flipLabeledEdge (n := n)) := by
        refine Finset.mem_image.mpr ?_
        refine ⟨permuteLabeledEdge (n := n) π e0, ?_, rfl⟩
        refine Finset.mem_image.mpr ?_
        exact ⟨e0, he0, rfl⟩
      simpa [hset] using this
    · have : π e0.1.2 = x := by
        have := congrArg (fun y => π y) hx0
        simpa using this
      simp [flipLabeledEdge, permuteLabeledEdge, this]

/-- If `π` preserves `I`, the heads of the transformed inside `lab`-edges are the image under `π`
of the tails of the original inside `lab`-edges. -/
lemma inVertices_transformEdgeSet_insideEdges_eq_image_outVertices
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (lab : EdgeLabel) :
    inVertices (n := n) (transformEdgeSet (n := n) I π (insideEdges (n := n) I E)) lab =
      (outVertices (insideEdges (n := n) I E) lab).image π := by
  classical
  apply Finset.ext
  intro x
  constructor
  · intro hx
    refine Finset.mem_image.mpr ?_
    refine ⟨π⁻¹ x, ?_, by simp⟩
    have hx' :
        inIncidentLabel (n := n) x
            ((transformEdgeSet (n := n) I π (insideEdges (n := n) I E)).filter fun e => e.2 = lab) := by
      simpa [GraphTerminal.inVertices] using hx
    -- Commute label filter and use the incidence lemma.
    have hfilter :
        (transformEdgeSet (n := n) I π (insideEdges (n := n) I E)).filter (fun e => e.2 = lab) =
          transformEdgeSet (n := n) I π (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) := by
      simp [insideEdges_filter_label, transformEdgeSet_filter_label]
    have hx'' :
        outIncidentLabel (n := n) (π⁻¹ x)
            (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) := by
      have hxF : inIncidentLabel (n := n) x
            (transformEdgeSet (n := n) I π (insideEdges (n := n) I (E.filter fun e => e.2 = lab))) := by
        simpa [hfilter] using hx'
      simpa using
        (inIncidentLabel_transformEdgeSet_insideEdges_iff (n := n) (I := I) (π := π) (hπI := hπI)
          (E := (E.filter fun e => e.2 = lab)) (x := x)).1 hxF
    have hx''' :
        outIncidentLabel (n := n) (π⁻¹ x)
            ((insideEdges (n := n) I E).filter fun e => e.2 = lab) := by
      simpa [insideEdges_filter_label] using hx''
    simpa [GraphTerminal.outVertices] using hx'''
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have hy' :
        outIncidentLabel (n := n) y ((insideEdges (n := n) I E).filter fun e => e.2 = lab) := by
      simpa [GraphTerminal.outVertices] using hy
    -- Push forward: outgoing in original becomes incoming after permute+flip.
    have hfilter :
        (transformEdgeSet (n := n) I π (insideEdges (n := n) I E)).filter (fun e => e.2 = lab) =
          transformEdgeSet (n := n) I π (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) := by
      simp [insideEdges_filter_label, transformEdgeSet_filter_label]
    have hy'' :
        inIncidentLabel (n := n) (π y)
            (transformEdgeSet (n := n) I π (insideEdges (n := n) I (E.filter fun e => e.2 = lab))) := by
      have : outIncidentLabel (n := n) y (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) := by
        simpa [insideEdges_filter_label] using hy'
      have := (inIncidentLabel_transformEdgeSet_insideEdges_iff (n := n) (I := I) (π := π) (hπI := hπI)
        (E := (E.filter fun e => e.2 = lab)) (x := (π y))).2
      simpa using this (by simpa)
    have : inIncidentLabel (n := n) (π y)
        ((transformEdgeSet (n := n) I π (insideEdges (n := n) I E)).filter fun e => e.2 = lab) := by
      simpa [hfilter] using hy''
    simpa [GraphTerminal.inVertices] using this

end

end GraphTerminal

end Slice
