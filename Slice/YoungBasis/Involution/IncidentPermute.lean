import Slice.YoungBasis.Involution.SignFlip
import Slice.YoungBasis.QuadraticGraph.InOut
open Finset

namespace Slice

open BigOperators

/-!
# Incidence under vertex permutations

Relabelling the vertices of a labelled edge set by a permutation `σ` (`permuteLabeledEdgeSet`)
moves incidences accordingly: `x` is the head (resp. tail) of an edge of the relabelled set if and
only if `σ⁻¹ x` is the head (resp. tail) of an edge of the original set. These facts are used to
track incoming and outgoing edges at vertices under the interval-reversal transforms of the
orthogonality proof for the Young basis.
-/

section IncidentPermute

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-- `x` is the head of an edge of `permuteLabeledEdgeSet σ E` if and only if `σ⁻¹ x` is the head
of an edge of `E`. -/
lemma inIncidentLabel_permuteLabeledEdgeSet_iff
    (σ : Equiv.Perm (Fin n)) (E : Finset (LabeledEdge n)) (x : Fin n) :
    inIncidentLabel (n := n) x (permuteLabeledEdgeSet (n := n) σ E) ↔
      inIncidentLabel (n := n) (σ⁻¹ x) E := by
  classical
  constructor
  · rintro ⟨e, he, hx⟩
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    refine ⟨e', he', ?_⟩
    have : σ e'.1.2 = x := by
      simpa [permuteLabeledEdge] using hx
    have := congrArg (fun y => σ⁻¹ y) this
    simpa using this
  · rintro ⟨e, he, hx⟩
    refine ⟨permuteLabeledEdge (n := n) σ e, ?_, ?_⟩
    · exact mem_of_mem_permuteLabeledEdgeSet (n := n) (σ := σ) (E := E) (e := e) he
    · -- `σ` sends `e.1.2 = σ⁻¹ x` to `x`
      have : e.1.2 = σ⁻¹ x := hx
      have := congrArg (fun y => σ y) this
      simpa [permuteLabeledEdge] using this

/-- `x` is the tail of an edge of `permuteLabeledEdgeSet σ E` if and only if `σ⁻¹ x` is the tail
of an edge of `E`. -/
lemma outIncidentLabel_permuteLabeledEdgeSet_iff
    (σ : Equiv.Perm (Fin n)) (E : Finset (LabeledEdge n)) (x : Fin n) :
    outIncidentLabel (n := n) x (permuteLabeledEdgeSet (n := n) σ E) ↔
      outIncidentLabel (n := n) (σ⁻¹ x) E := by
  classical
  constructor
  · rintro ⟨e, he, hx⟩
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    refine ⟨e', he', ?_⟩
    have : σ e'.1.1 = x := by
      simpa [permuteLabeledEdge] using hx
    have := congrArg (fun y => σ⁻¹ y) this
    simpa using this
  · rintro ⟨e, he, hx⟩
    refine ⟨permuteLabeledEdge (n := n) σ e, ?_, ?_⟩
    · exact mem_of_mem_permuteLabeledEdgeSet (n := n) (σ := σ) (E := E) (e := e) he
    have : e.1.1 = σ⁻¹ x := hx
    have := congrArg (fun y => σ y) this
    simpa [permuteLabeledEdge] using this

end IncidentPermute

end Slice

