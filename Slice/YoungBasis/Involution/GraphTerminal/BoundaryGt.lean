import Slice.YoungBasis.Involution.GraphTerminal.EndpointAttachment
import Slice.YoungBasis.Involution.HardClass.Boundary
open Finset

namespace Slice

open BigOperators

/-!
# Boundary order for the terminal interval

This file proves an order property of the terminal interval `terminalInterval E hE` of the
interval-reversal involution on a labelled edge set `E` (defined in
`Slice.YoungBasis.Involution.GraphTerminal.Recursion`):

*If `x` lies in the terminal interval `Iterm`, then any neighbour of `x` outside `Iterm`
is strictly larger than `x`* (`boundaryGt_terminalInterval`).

This is the "endpoint attachment points to a larger vertex" property in the proof of
Theorem 3.1 of Filmus, *Orthogonal basis for functions over a slice of the Boolean hypercube*.
It follows from the definition of `stepInterval`: when we pass from `I` to `stepInterval E I`,
the only possible neighbour inside `I` but outside the new interval is the removed maximum vertex.

Combined with the orientation hypothesis `EdgeLt E` (`src < tgt` for every directed edge),
it shows that no vertex of the terminal interval is the head of an edge of
`outsideEdges Iterm E`.
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-! ### Boundary neighbors are larger -/

/-- Every neighbour in `quadGraph E` of a vertex `x ∈ I` that lies outside `I` is larger than
`x`. -/
def BoundaryGt (E : Finset (LabeledEdge n)) (I : Finset (Fin n)) : Prop :=
  ∀ ⦃x y : Fin n⦄, x ∈ I → (quadGraph (n := n) E).Adj x y → y ∉ I → x < y

lemma boundaryGt_chosenComponent (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) :
    BoundaryGt (n := n) E (chosenComponent (n := n) E hE) := by
  intro x y hx hxy hy
  -- `chosenComponent` is a connected component in the whole graph, so it has no neighbors outside.
  have hyC : y ∈ chosenComponent (n := n) E hE := by
    have hxR :
        (quadGraph (n := n) E).Reachable (chosenMaxVertex (n := n) E hE) x :=
      (mem_componentFinset_iff (n := n) (G := quadGraph (n := n) E)
        (v := chosenMaxVertex (n := n) E hE) (x := x)).1 (by simpa [chosenComponent] using hx)
    have hxyR : (quadGraph (n := n) E).Reachable x y :=
      ⟨SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil⟩
    have hyR :
        (quadGraph (n := n) E).Reachable (chosenMaxVertex (n := n) E hE) y :=
      hxR.trans hxyR
    exact (mem_componentFinset_iff (n := n) (G := quadGraph (n := n) E)
      (v := chosenMaxVertex (n := n) E hE) (x := y)).2 hyR
  exact (hy hyC).elim

lemma boundaryGt_initialInterval (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) :
    BoundaryGt (n := n) E (initialInterval (n := n) E hE) := by
  classical
  by_cases hcyc : isCycleComponent (n := n) E hE
  · -- Cycle case: `initialInterval = chosenComponent.erase M` with `M` the maximum.
    intro x y hx hxy hy
    have hx' :
        x ∈ (chosenComponent (n := n) E hE).erase (chosenMaxVertex (n := n) E hE) := by
      simpa [initialInterval, hcyc] using hx
    have hy' :
        y ∉ (chosenComponent (n := n) E hE).erase (chosenMaxVertex (n := n) E hE) := by
      simpa [initialInterval, hcyc] using hy
    have hxC : x ∈ chosenComponent (n := n) E hE := (Finset.mem_erase.mp hx').2
    have hyC : y ∈ chosenComponent (n := n) E hE := by
      -- neighbors stay in the connected component
      exact mem_componentFinset_of_adj (n := n) (G := quadGraph (n := n) E)
        (u := chosenMaxVertex (n := n) E hE) (x := x) (y := y)
        (by simpa [chosenComponent] using hxC) hxy
    -- Since `y ∉ chosenComponent.erase M`, it must be the erased maximum `M`.
    have hyM : y = chosenMaxVertex (n := n) E hE := by
      have hyNotErase :
          y ∉ (chosenComponent (n := n) E hE).erase (chosenMaxVertex (n := n) E hE) := hy'
      have hyIn : y ∈ chosenComponent (n := n) E hE := hyC
      have : y = chosenMaxVertex (n := n) E hE := by
        by_contra hne
        have : y ∈ (chosenComponent (n := n) E hE).erase (chosenMaxVertex (n := n) E hE) :=
          Finset.mem_erase.mpr ⟨hne, hyIn⟩
        exact hyNotErase this
      exact this
    subst hyM
    -- `x` is in the erase, so `x < M` since `M` is the maximum.
    have hxNe : x ≠ chosenMaxVertex (n := n) E hE := (Finset.mem_erase.mp hx').1
    -- Any `x` in the chosen component is eligible, since `chosenMaxVertex` is eligible and the
    -- component is connected.
    have hxElig : x ∈ eligibleVertices (n := n) E := by
      rcases (mem_eligibleVertices_iff (n := n) (E := E) (x := chosenMaxVertex (n := n) E hE)).1
          (chosenMaxVertex_mem_eligible (n := n) (E := E) hE) with
        ⟨y0, hy0, hy0R⟩
      -- `y0` is in the same component, hence can reach any `x ∈ chosenComponent`.
      have hy0C :
          y0 ∈ chosenComponent (n := n) E hE := by
        have hy0R' :
            (quadGraph (n := n) E).Reachable (chosenMaxVertex (n := n) E hE) y0 :=
          hy0R.symm
        exact (mem_componentFinset_iff (n := n) (G := quadGraph (n := n) E)
          (v := chosenMaxVertex (n := n) E hE) (x := y0)).2 hy0R'
      have hxR :
          (quadGraph (n := n) E).Reachable (chosenMaxVertex (n := n) E hE) x :=
        (mem_componentFinset_iff (n := n) (G := quadGraph (n := n) E)
          (v := chosenMaxVertex (n := n) E hE) (x := x)).1 (by simpa [chosenComponent] using hxC)
      have hy0RtoX :
          (quadGraph (n := n) E).Reachable y0 x := by
        exact hy0R.trans hxR
      exact (mem_eligibleVertices_iff (n := n) (E := E) (x := x)).2 ⟨y0, hy0, hy0RtoX⟩
    have hxEraseElig : x ∈ (eligibleVertices (n := n) E).erase (chosenMaxVertex (n := n) E hE) :=
      Finset.mem_erase.mpr ⟨hxNe, hxElig⟩
    -- `x` lies in `eligibleVertices E` minus its maximum, so it is smaller than the maximum.
    classical
    unfold chosenMaxVertex at hxEraseElig ⊢
    simpa using
      (Finset.lt_max'_of_mem_erase_max' (s := eligibleVertices (n := n) E) (H := _) (a := x)
        (by simpa using hxEraseElig))
  · -- Non-cycle case: `initialInterval = chosenComponent`, which has no outside neighbours.
    simpa [initialInterval, hcyc] using boundaryGt_chosenComponent (n := n) (E := E) hE

lemma boundaryGt_stepInterval
    (E : Finset (LabeledEdge n)) (I : Finset (Fin n)) (hI : I.Nonempty)
    (hB : BoundaryGt (n := n) E I) :
    BoundaryGt (n := n) E (stepInterval (n := n) E I hI) := by
  classical
  intro x y hx hxy hy
  -- First, `x ∈ I` since `stepInterval ⊆ I.erase M ⊆ I`.
  have hxI : x ∈ I := by
    have hxErase :
        x ∈ I.erase (maxVertex (n := n) (I := I) hI) :=
      stepInterval_subset_erase_maxVertex (n := n) (E := E) (I := I) hI hx
    exact (Finset.mem_erase.mp hxErase).2
  by_cases hyI : y ∈ I
  · -- If `y` is still in `I`, then `y` must be the removed maximum vertex `M`.
    have h_or :=
      mem_stepInterval_or_eq_maxVertex_of_adj_of_mem (n := n) (E := E) (I := I) (hI := hI)
        (x := x) (y := y) hx hyI hxy
    rcases h_or with hyStep | hyM
    · exact (hy hyStep).elim
    · subst hyM
      -- `x ∈ I.erase M` implies `x < M`.
      have hxErase :
          x ∈ I.erase (maxVertex (n := n) (I := I) hI) :=
        stepInterval_subset_erase_maxVertex (n := n) (E := E) (I := I) hI hx
      simpa [maxVertex] using
        (Finset.lt_max'_of_mem_erase_max' (s := I) (H := hI) (a := x) (by simpa [maxVertex] using hxErase))
  · -- If `y ∉ I`, we can use the boundary hypothesis for `I`.
    exact hB hxI hxy hyI

lemma boundaryGt_iterateInterval
    (E : Finset (LabeledEdge n)) :
    ∀ (fuel : ℕ) (I : Finset (Fin n)),
      BoundaryGt (n := n) E I →
        BoundaryGt (n := n) E (iterateInterval (n := n) E fuel I)
  | 0, I, hI => by
      simpa [iterateInterval] using hI
  | Nat.succ fuel, I, hI => by
      classical
      by_cases hEven : Even I.card
      · simpa [iterateInterval, hEven] using hI
      · by_cases hne : I.Nonempty
        · have hstep :
              BoundaryGt (n := n) E (stepInterval (n := n) E I hne) :=
            boundaryGt_stepInterval (n := n) (E := E) (I := I) (hI := hne) hI
          simpa [iterateInterval, hEven, dite_eq_left hne] using
            boundaryGt_iterateInterval (E := E) fuel (stepInterval (n := n) E I hne) hstep
        · simpa [iterateInterval, hEven, dite_eq_right hne] using hI

/-- Every neighbour of a vertex of the terminal interval that lies outside the interval is larger
than that vertex. -/
lemma boundaryGt_terminalInterval
    (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) :
    BoundaryGt (n := n) E (terminalInterval (n := n) E hE) := by
  classical
  -- Start from `initialInterval`, where the boundary is only the removed maximum in the cycle case.
  have h0 : BoundaryGt (n := n) E (initialInterval (n := n) E hE) :=
    boundaryGt_initialInterval (n := n) (E := E) hE
  -- `terminalInterval` is `iterateInterval` on the initial interval with fuel `I₀.card`.
  simpa [terminalInterval] using
    boundaryGt_iterateInterval (n := n) (E := E) (fuel := (initialInterval (n := n) E hE).card)
      (I := initialInterval (n := n) E hE) h0

/-! ### No incoming outside-edges from boundary order + orientation -/

/-- Every directed edge of `E` points from a smaller to a larger vertex. -/
def EdgeLt (E : Finset (LabeledEdge n)) : Prop :=
  ∀ ⦃e : LabeledEdge n⦄, e ∈ E → e.1.1 < e.1.2

omit [DecidableEq (Fin n)] in
lemma edgeLt_filter {E : Finset (LabeledEdge n)} {p : LabeledEdge n → Prop} [DecidablePred p]
    (hE : EdgeLt (n := n) E) :
    EdgeLt (n := n) (E.filter p) := by
  intro e he
  exact hE (e := e) (Finset.mem_filter.mp he).1

omit [DecidableEq (Fin n)] in
/-- If every outside neighbour of `I` is larger (`BoundaryGt E I`) and every edge of `E` points
upwards (`EdgeLt E`), then no vertex of `I` is the head of an edge of `outsideEdges I E`. -/
lemma not_inIncidentLabel_outsideEdges_of_boundaryGt_of_edgeLt
    (I : Finset (Fin n)) (E : Finset (LabeledEdge n))
    (hB : BoundaryGt (n := n) E I) (hE : EdgeLt (n := n) E)
    {x : Fin n} (hx : x ∈ I) :
    ¬ inIncidentLabel (n := n) x (outsideEdges (n := n) I E) := by
  classical
  intro hin
  rcases hin with ⟨e, heOut, htgt⟩
  have heE : e ∈ E := (mem_outsideEdges_iff (n := n) (I := I) (E := E) (e := e)).1 heOut |>.1
  have hnotIn : ¬ edgeInside (n := n) I e :=
    (mem_outsideEdges_iff (n := n) (I := I) (E := E) (e := e)).1 heOut |>.2
  have hxTgt : e.1.2 ∈ I := by simpa [htgt] using hx
  have hsrcNot : e.1.1 ∉ I := by
    intro hsrc
    apply hnotIn
    exact ⟨hsrc, hxTgt⟩
  -- Use boundaryGt on the adjacent pair `(tgt, src)`.
  have hadj : (quadGraph (n := n) E).Adj e.1.2 e.1.1 := by
    refine ⟨?_, ?_⟩
    · exact (ne_of_lt (hE (e := e) heE)).symm
    · refine ⟨e, heE, ?_⟩
      exact Or.inr ⟨rfl, rfl⟩
  have hgt : e.1.2 < e.1.1 := hB hxTgt hadj hsrcNot
  have hlt : e.1.1 < e.1.2 := hE (e := e) heE
  exact (lt_asymm hlt hgt).elim

end

end GraphTerminal

end Slice
