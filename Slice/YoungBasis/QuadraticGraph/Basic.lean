import Slice.YoungBasis.Basic
open Finset

namespace Slice

open BigOperators

/-!
# Matching edge sets

The matching `(A, B)` with `|A| = |B|` pairs the `i`-th smallest element of `A` with the `i`-th
smallest element of `B`; `edgeSet A B` is the set of these pairs, as directed edges from `A` to
`B`. A vertex is incident to `edgeSet A B` exactly when it lies in `A ∪ B`
(`incident_edgeSet_iff_mem_union`). The quadratic graph of two factors `χ_{A₁,B₁}`, `χ_{A₂,B₂}`,
used in the orthogonality proof for the Young basis, is built from two such edge sets.
-/

section EdgeSet

variable {n : ℕ} [DecidableEq (Fin n)]

/-- The edge set associated to the matching `(A,B)` (componentwise pairing by order). -/
noncomputable def edgeSet (A B : Finset (Fin n)) (hcard : A.card = B.card) :
    Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin A.card)).image
    (fun i => (A.orderEmbOfFin rfl i, B.orderEmbOfFin hcard.symm i))

/-- The edges of `edgeSet A B` are the pairs `(a_i, b_i)`. -/
lemma mem_edgeSet_iff {A B : Finset (Fin n)} (hcard : A.card = B.card)
    {e : Fin n × Fin n} :
    e ∈ edgeSet (n := n) A B hcard ↔
      ∃ i : Fin A.card,
        e = (A.orderEmbOfFin rfl i, B.orderEmbOfFin hcard.symm i) := by
  classical
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨i, hi, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact Finset.mem_image.mpr ⟨i, by simp⟩

lemma edgeSet_fst_mem_left {A B : Finset (Fin n)} (hcard : A.card = B.card)
    {e : Fin n × Fin n} (he : e ∈ edgeSet (n := n) A B hcard) :
    e.1 ∈ A := by
  classical
  rcases (mem_edgeSet_iff (n := n) (A := A) (B := B) hcard).1 he with ⟨i, rfl⟩
  exact Finset.orderEmbOfFin_mem (s := A) (h := rfl) i

lemma edgeSet_snd_mem_right {A B : Finset (Fin n)} (hcard : A.card = B.card)
    {e : Fin n × Fin n} (he : e ∈ edgeSet (n := n) A B hcard) :
    e.2 ∈ B := by
  classical
  rcases (mem_edgeSet_iff (n := n) (A := A) (B := B) hcard).1 he with ⟨i, rfl⟩
  exact Finset.orderEmbOfFin_mem (s := B) (h := hcard.symm) i

/-- A vertex is incident to the edge set if it is one of the endpoints of some edge. -/
def incident (x : Fin n) (E : Finset (Fin n × Fin n)) : Prop :=
  ∃ e ∈ E, e.1 = x ∨ e.2 = x

lemma incident_edgeSet_of_mem_left {A B : Finset (Fin n)} (hcard : A.card = B.card)
    {x : Fin n} (hx : x ∈ A) :
    incident (n := n) x (edgeSet (n := n) A B hcard) := by
  classical
  -- Use the index of `x` in `A`.
  let i : Fin A.card := (A.orderIsoOfFin rfl).symm ⟨x, hx⟩
  have hx_eq : A.orderEmbOfFin rfl i = x := by
    have hsymm := (A.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩
    have hval := congrArg Subtype.val hsymm
    -- `Finset.coe_orderIsoOfFin_apply` is `rfl`, so `hval` is already the goal; `simp` would
    -- rewrite `hval` to `True`.
    exact hval
  refine ⟨(A.orderEmbOfFin rfl i, B.orderEmbOfFin hcard.symm i), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨i, by simp⟩
  · exact Or.inl hx_eq

lemma incident_edgeSet_of_mem_right {A B : Finset (Fin n)} (hcard : A.card = B.card)
    {x : Fin n} (hx : x ∈ B) :
    incident (n := n) x (edgeSet (n := n) A B hcard) := by
  classical
  -- Use the index of `x` in `B`.
  let i : Fin A.card := (B.orderIsoOfFin hcard.symm).symm ⟨x, hx⟩
  have hx_eq : B.orderEmbOfFin hcard.symm i = x := by
    have hsymm := (B.orderIsoOfFin hcard.symm).apply_symm_apply ⟨x, hx⟩
    have hval := congrArg Subtype.val hsymm
    -- `Finset.coe_orderIsoOfFin_apply` is `rfl`, so `hval` is already the goal; `simp` would
    -- rewrite `hval` to `True`.
    exact hval
  refine ⟨(A.orderEmbOfFin rfl i, B.orderEmbOfFin hcard.symm i), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨i, by simp⟩
  · exact Or.inr hx_eq

/-- A vertex is incident to `edgeSet A B` if and only if it lies in `A ∪ B`. -/
lemma incident_edgeSet_iff_mem_union {A B : Finset (Fin n)} (hcard : A.card = B.card)
    {x : Fin n} :
    incident (n := n) x (edgeSet (n := n) A B hcard) ↔ x ∈ A ∪ B := by
  classical
  constructor
  · rintro ⟨e, he, hx⟩
    rcases hx with hx | hx
    · have hxA : e.1 ∈ A := edgeSet_fst_mem_left (n := n) (A := A) (B := B) hcard he
      simpa [hx] using (Finset.mem_union.mpr (Or.inl hxA))
    · have hxB : e.2 ∈ B := edgeSet_snd_mem_right (n := n) (A := A) (B := B) hcard he
      simpa [hx] using (Finset.mem_union.mpr (Or.inr hxB))
  · intro hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · exact incident_edgeSet_of_mem_left (n := n) (A := A) (B := B) hcard hxA
    · exact incident_edgeSet_of_mem_right (n := n) (A := A) (B := B) hcard hxB

end EdgeSet

end Slice
