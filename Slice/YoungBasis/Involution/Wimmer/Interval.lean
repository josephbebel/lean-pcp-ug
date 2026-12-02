import Slice.YoungBasis.QuadraticGraph.IntervalSelection
import Slice.YoungBasis.QuadraticGraph.ChosenComponent
import Slice.YoungBasis.QuadraticGraph.Components
open Finset

namespace Slice

open BigOperators

/-!
# Wimmer–Friedgut interval selection

Basic objects for the Wimmer–Friedgut interval selection in the proof of Theorem 3.1 of
Filmus, *Orthogonal basis for functions over a slice of the Boolean hypercube*.

Given an "interval" (a connected vertex finset) `I` inside the chosen component, let `M` be the
maximum vertex in `I`.  Consider the induced subgraph on `I` and the neighbors of `M` inside `I`.
Since the quadratic-product graph has maximum degree `2`, `M` has at most two neighbors in `I`.

- If `M` has exactly one neighbor in `I` (so it is an endpoint), removing `M` leaves a smaller
  interval and the parity of the number of edges flips.
- If `M` has two neighbors, removing `M` splits `I` into two subinterval components.  Wimmer then
  chooses a subinterval containing an `inDegOne` vertex, breaking ties by the larger maximum.

This file defines the neighbors `neighborsIn I x` of a vertex inside `I` (at most two, by
`card_neighborsIn_le_two`), the maximum vertex `maxVertex`, and a simplified step `wimmerStep`
that always keeps the component of the largest neighbor. The full selection rule is
`WimmerTerminal.stepIntervalWF`.
-/

section WimmerInterval

variable {n : ℕ} [DecidableEq (Fin n)]
variable {A₁ B₁ A₂ B₂ : Finset (Fin n)}
variable (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
variable (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)

open scoped Classical

/-- The quadratic-product graph `quadGraph`. -/
noncomputable abbrev quadGraphWF : SimpleGraph (Fin n) :=
  quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂

/-- The quadratic-product graph restricted to the edges inside `I` (`restrictGraph`). -/
noncomputable abbrev restrictGraphWF (I : Finset (Fin n)) : SimpleGraph (Fin n) :=
  restrictGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ I

/-- The in-degree-one vertices lying in `I` (`inDegOneVerticesIn`). -/
noncomputable abbrev inDegOneVerticesInWF (I : Finset (Fin n)) : Finset (Fin n) :=
  inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ (I := I)

/-- The neighbors of `x` in the quadratic-product graph that lie in `I`. -/
noncomputable def neighborsIn (I : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  (neighborsFinset (n := n)
      (quadGraphWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂) x) ∩ I

lemma neighborsIn_subset (I : Finset (Fin n)) (x : Fin n) :
    neighborsIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I x ⊆ I := by
  intro y hy
  exact (Finset.mem_inter.mp hy).2

lemma card_neighborsIn_le_two (I : Finset (Fin n)) (x : Fin n) :
    (neighborsIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I x).card ≤ 2 := by
  classical
  -- Intersecting with `I` can only decrease the neighbor count.
  have hdeg :
      (neighborsFinset (n := n)
          (quadGraphWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂) x).card ≤ 2 :=
    card_neighbors_le_two (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ x
  exact le_trans (Finset.card_le_card (Finset.inter_subset_left)) hdeg

/-- The maximum vertex of a nonempty interval. -/
noncomputable def maxVertex (I : Finset (Fin n)) (hI : I.Nonempty) : Fin n :=
  I.max' hI

omit [DecidableEq (Fin n)] in
lemma maxVertex_mem (I : Finset (Fin n)) (hI : I.Nonempty) :
    maxVertex (n := n) (I := I) hI ∈ I := by
  classical
  simpa [maxVertex] using Finset.max'_mem I hI

/-- A simplified Wimmer step: remove `M = max I`; if `M` has a neighbor in `I`, take the
connected component (in the induced graph on `I.erase M`) containing the largest neighbor, and
otherwise take `I.erase M`.

This is only the finset update. In the intended setting (intervals inside the chosen component)
`M` has at most two neighbors, the induced graph is a path, and parity behaves as in the paper;
none of this is assumed here.
-/
noncomputable def wimmerStep (I : Finset (Fin n)) (hI : I.Nonempty) : Finset (Fin n) :=
  by
    classical
    let M : Fin n := maxVertex (n := n) (I := I) hI
    let I' : Finset (Fin n) := I.erase M
    let N : Finset (Fin n) :=
      neighborsIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I M
    by_cases hN : N.Nonempty
    · -- pick the component at the largest neighbor
      let u : Fin n := N.max' hN
      exact componentFinset (n := n)
        (restrictGraphWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I') u
    · -- no neighbor inside `I` means `M` is isolated in the induced subgraph
      exact I'

end WimmerInterval

end Slice
