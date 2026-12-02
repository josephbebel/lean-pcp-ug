import Slice.YoungBasis.Involution.GraphTerminal.Recursion
import Slice.YoungBasis.Involution.GraphTerminal.Properties
open Finset

namespace Slice

open BigOperators

/-!
# Endpoint attachment

A local graph fact about one step `stepInterval E I` of the terminal-interval recursion, used in
the invariance part of the interval-reversal involution (proof of Theorem 3.1 of Filmus,
*Orthogonal basis for functions over a slice of the Boolean hypercube*). With `M` the maximum
of `I`, the selected subinterval `J ⊆ I.erase M` is either all of `I.erase M` or a connected
component of the graph induced on `I.erase M`.

Consequently, any neighbour of a vertex of `J` that still lies in `I.erase M` lies in `J`
(`mem_stepInterval_of_adj_of_mem_erase_maxVertex`). Thus the only possible neighbour inside `I`
but outside `J` is the removed maximum vertex `M`
(`mem_stepInterval_or_eq_maxVertex_of_adj_of_mem`).
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-! ### Basic closure of `componentFinset` under adjacency -/

lemma mem_componentFinset_of_adj {G : SimpleGraph (Fin n)} {u x y : Fin n}
    (hx : x ∈ componentFinset (n := n) G u) (hxy : G.Adj x y) :
    y ∈ componentFinset (n := n) G u := by
  classical
  have hux : G.Reachable u x :=
    (mem_componentFinset_iff (n := n) (G := G) (v := u) (x := x)).1 hx
  have hxyR : G.Reachable x y :=
    ⟨SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil⟩
  exact (mem_componentFinset_iff (n := n) (G := G) (v := u) (x := y)).2 (hux.trans hxyR)

omit [DecidableEq (Fin n)] in
lemma adj_restrictGraph_of_adj_of_mem
    {E : Finset (LabeledEdge n)} {I : Finset (Fin n)} {x y : Fin n}
    (hxy : (quadGraph (n := n) E).Adj x y) (hx : x ∈ I) (hy : y ∈ I) :
    (restrictGraph (n := n) E I).Adj x y := by
  exact ⟨hxy, hx, hy⟩

/-! ### Closure of `stepInterval` inside `I.erase M` -/

/-- A neighbour in `quadGraph E` of a vertex of `stepInterval E I hI` that lies in `I` minus its
maximum lies in `stepInterval E I hI`. -/
lemma mem_stepInterval_of_adj_of_mem_erase_maxVertex
    (E : Finset (LabeledEdge n)) (I : Finset (Fin n)) (hI : I.Nonempty)
    {x y : Fin n}
    (hx : x ∈ stepInterval (n := n) E I hI)
    (hy : y ∈ I.erase (maxVertex (n := n) (I := I) hI))
    (hxy : (quadGraph (n := n) E).Adj x y) :
    y ∈ stepInterval (n := n) E I hI := by
  classical
  -- Follow the case split in the definition of `stepInterval`; in each case it is either
  -- `I.erase M` or a connected component of the graph induced on it.
  let M : Fin n := maxVertex (n := n) (I := I) hI
  let I' : Finset (Fin n) := I.erase M
  let N : Finset (Fin n) := neighborsIn (n := n) E I M
  change y ∈ stepInterval (n := n) E I hI
  -- First, record `x ∈ I'`: `stepInterval ⊆ I'`.
  have hxI' : x ∈ I' := by
    have hsub := stepInterval_subset_erase_maxVertex (n := n) (E := E) (I := I) hI
    exact hsub hx
  -- Turn `hxy` into adjacency in the induced graph on `I'`.
  have hxy' : (restrictGraph (n := n) E I').Adj x y := by
    refine adj_restrictGraph_of_adj_of_mem (n := n) (E := E) (I := I') (x := x) (y := y) hxy ?_ ?_
    · exact hxI'
    · simpa [I', M] using hy
  by_cases hN : N.Nonempty
  · -- `M` has a neighbour in `I`: `stepInterval` is a component `J` (or a second component `K`).
    let u : Fin n := N.max' hN
    let J : Finset (Fin n) := componentFinset (n := n) (restrictGraph (n := n) E I') u
    let N' : Finset (Fin n) := N.erase u
    by_cases hN' : N'.Nonempty
    · let v : Fin n := N'.max' hN'
      let K : Finset (Fin n) := componentFinset (n := n) (restrictGraph (n := n) E I') v
      let hasJ : Prop := (inDegOneVerticesIn (n := n) E J).Nonempty
      let hasK : Prop := (inDegOneVerticesIn (n := n) E K).Nonempty
      by_cases hHasJ : hasJ
      · by_cases hHasK : hasK
        · by_cases hJne : J.Nonempty
          · by_cases hKne : K.Nonempty
            · let MJ : Fin n := J.max' hJne
              let MK : Fin n := K.max' hKne
              by_cases hcmp : MJ ≤ MK
              · have hdef :
                    stepInterval (n := n) E I hI = K := by
                    simp [stepInterval, M, I', N, hN, u, J, N', hN', v, K, hasJ, hasK,
                      hHasJ, hHasK, hJne, hKne, MJ, MK, hcmp]
                have hxK : x ∈ K := by simpa [hdef] using hx
                have hyK : y ∈ K :=
                  mem_componentFinset_of_adj (n := n) (G := restrictGraph (n := n) E I') (u := v)
                    (x := x) (y := y) hxK hxy'
                simpa [hdef] using hyK
              · have hdef :
                    stepInterval (n := n) E I hI = J := by
                    simp [stepInterval, M, I', N, hN, u, J, N', hN', v, K, hasJ, hasK,
                      hHasJ, hHasK, hJne, hKne, MJ, MK, hcmp]
                have hxJ : x ∈ J := by simpa [hdef] using hx
                have hyJ : y ∈ J :=
                  mem_componentFinset_of_adj (n := n) (G := restrictGraph (n := n) E I') (u := u)
                    (x := x) (y := y) hxJ hxy'
                simpa [hdef] using hyJ
            · -- `K = ∅`: `stepInterval = J`.
              have hdef : stepInterval (n := n) E I hI = J := by
                simp [stepInterval, M, I', N, hN, u, J, N', hN', v, K, hasJ, hasK,
                  hHasJ, hHasK, hJne, hKne]
              have hxJ : x ∈ J := by simpa [hdef] using hx
              have hyJ : y ∈ J :=
                mem_componentFinset_of_adj (n := n) (G := restrictGraph (n := n) E I') (u := u)
                  (x := x) (y := y) hxJ hxy'
              simpa [hdef] using hyJ
          · -- `J = ∅`: `stepInterval = K`.
            have hdef : stepInterval (n := n) E I hI = K := by
              simp [stepInterval, M, I', N, hN, u, J, N', hN', v, K, hasJ, hasK,
                hHasJ, hHasK, hJne]
            have hxK : x ∈ K := by simpa [hdef] using hx
            have hyK : y ∈ K :=
              mem_componentFinset_of_adj (n := n) (G := restrictGraph (n := n) E I') (u := v)
                (x := x) (y := y) hxK hxy'
            simpa [hdef] using hyK
        · -- `K` has no in-degree-one vertex: `stepInterval = J`.
          have hdef : stepInterval (n := n) E I hI = J := by
            simp [stepInterval, M, I', N, hN, u, J, N', hN', v, K, hasJ, hasK, hHasJ, hHasK]
          have hxJ : x ∈ J := by simpa [hdef] using hx
          have hyJ : y ∈ J :=
            mem_componentFinset_of_adj (n := n) (G := restrictGraph (n := n) E I') (u := u)
              (x := x) (y := y) hxJ hxy'
          simpa [hdef] using hyJ
      · by_cases hHasK : hasK
        · -- Only `K` has an in-degree-one vertex: `stepInterval = K`.
          have hdef : stepInterval (n := n) E I hI = K := by
            simp [stepInterval, M, I', N, hN, u, J, N', hN', v, K, hasJ, hasK, hHasJ, hHasK]
          have hxK : x ∈ K := by simpa [hdef] using hx
          have hyK : y ∈ K :=
            mem_componentFinset_of_adj (n := n) (G := restrictGraph (n := n) E I') (u := v)
              (x := x) (y := y) hxK hxy'
          simpa [hdef] using hyK
        · -- Neither component has an in-degree-one vertex: the one with larger maximum is chosen.
          by_cases hJne : J.Nonempty
          · by_cases hKne : K.Nonempty
            · let MJ : Fin n := J.max' hJne
              let MK : Fin n := K.max' hKne
              by_cases hcmp : MJ ≤ MK
              · have hdef :
                    stepInterval (n := n) E I hI = K := by
                    simp [stepInterval, M, I', N, hN, u, J, N', hN', v, K, hasJ, hasK,
                      hHasJ, hHasK, hJne, hKne, MJ, MK, hcmp]
                have hxK : x ∈ K := by simpa [hdef] using hx
                have hyK : y ∈ K :=
                  mem_componentFinset_of_adj (n := n) (G := restrictGraph (n := n) E I') (u := v)
                    (x := x) (y := y) hxK hxy'
                simpa [hdef] using hyK
              · have hdef :
                    stepInterval (n := n) E I hI = J := by
                    simp [stepInterval, M, I', N, hN, u, J, N', hN', v, K, hasJ, hasK,
                      hHasJ, hHasK, hJne, hKne, MJ, MK, hcmp]
                have hxJ : x ∈ J := by simpa [hdef] using hx
                have hyJ : y ∈ J :=
                  mem_componentFinset_of_adj (n := n) (G := restrictGraph (n := n) E I') (u := u)
                    (x := x) (y := y) hxJ hxy'
                simpa [hdef] using hyJ
            · -- `K` empty: returns `J`.
              have hdef : stepInterval (n := n) E I hI = J := by
                simp [stepInterval, M, I', N, hN, u, J, N', hN', v, K, hasJ, hasK,
                  hHasJ, hHasK, hJne, hKne]
              have hxJ : x ∈ J := by simpa [hdef] using hx
              have hyJ : y ∈ J :=
                mem_componentFinset_of_adj (n := n) (G := restrictGraph (n := n) E I') (u := u)
                  (x := x) (y := y) hxJ hxy'
              simpa [hdef] using hyJ
          · -- `J` empty: returns `K`.
            have hdef : stepInterval (n := n) E I hI = K := by
              simp [stepInterval, M, I', N, hN, u, J, N', hN', v, K, hasJ, hasK, hHasJ, hHasK, hJne]
            have hxK : x ∈ K := by simpa [hdef] using hx
            have hyK : y ∈ K :=
              mem_componentFinset_of_adj (n := n) (G := restrictGraph (n := n) E I') (u := v)
                (x := x) (y := y) hxK hxy'
            simpa [hdef] using hyK
    · -- `M` has only one neighbour `u` in `I`: `stepInterval = J`.
      have hdef : stepInterval (n := n) E I hI = J := by
        simp [stepInterval, M, I', N, hN, u, J, N', hN']
      have hxJ : x ∈ J := by simpa [hdef] using hx
      have hyJ : y ∈ J :=
        mem_componentFinset_of_adj (n := n) (G := restrictGraph (n := n) E I') (u := u)
          (x := x) (y := y) hxJ hxy'
      simpa [hdef] using hyJ
  · -- No neighbor of `M` inside `I`: `stepInterval = I'`.
    have hdef : stepInterval (n := n) E I hI = I' := by
      simp [stepInterval, M, I', N, hN]
    simpa [hdef, I', M] using hy

/-- If all neighbours of `x ∈ stepInterval E I hI` lie in `I`, then they lie in
`stepInterval E I hI ∪ {maxVertex hI}`. -/
lemma neighborsFinset_subset_stepInterval_union_maxVertex_of_neighbors_subset
    (E : Finset (LabeledEdge n)) (I : Finset (Fin n)) (hI : I.Nonempty)
    {x : Fin n}
    (hx : x ∈ stepInterval (n := n) E I hI)
    (hneigh : neighborsFinset (n := n) (quadGraph (n := n) E) x ⊆ I) :
    neighborsFinset (n := n) (quadGraph (n := n) E) x ⊆
      stepInterval (n := n) E I hI ∪ {maxVertex (n := n) (I := I) hI} := by
  classical
  intro y hyN
  have hyI : y ∈ I := hneigh hyN
  by_cases hxy : y = maxVertex (n := n) (I := I) hI
  · subst hxy
    exact Finset.mem_union.mpr (Or.inr (by simp))
  · have hyErase : y ∈ I.erase (maxVertex (n := n) (I := I) hI) := by
      simp [Finset.mem_erase, hyI, hxy]
    have hAdj : (quadGraph (n := n) E).Adj x y :=
      (mem_neighborsFinset_iff (n := n) (G := quadGraph (n := n) E) (x := x) (y := y)).1 hyN
    have hyStep : y ∈ stepInterval (n := n) E I hI :=
      mem_stepInterval_of_adj_of_mem_erase_maxVertex (n := n) (E := E) (I := I) (hI := hI)
        (x := x) (y := y) hx hyErase hAdj
    exact Finset.mem_union.mpr (Or.inl hyStep)

/-- A neighbour in `I` of a vertex of `stepInterval E I hI` either lies in the new interval or is
the removed maximum of `I`. -/
lemma mem_stepInterval_or_eq_maxVertex_of_adj_of_mem
    (E : Finset (LabeledEdge n)) (I : Finset (Fin n)) (hI : I.Nonempty)
    {x y : Fin n}
    (hx : x ∈ stepInterval (n := n) E I hI)
    (hy : y ∈ I)
    (hxy : (quadGraph (n := n) E).Adj x y) :
    y ∈ stepInterval (n := n) E I hI ∨ y = maxVertex (n := n) (I := I) hI := by
  classical
  by_cases hyM : y = maxVertex (n := n) (I := I) hI
  · exact Or.inr hyM
  · left
    have hyErase : y ∈ I.erase (maxVertex (n := n) (I := I) hI) := by
      exact Finset.mem_erase.mpr ⟨hyM, hy⟩
    exact mem_stepInterval_of_adj_of_mem_erase_maxVertex (n := n) (E := E) (I := I) (hI := hI)
      (x := x) (y := y) hx hyErase hxy

end

end GraphTerminal

end Slice
