import Hardness.FourToOne.AppendixA.HypergraphTable

/-!
# A polynomial-time writer for the Appendix A hypergraph (Theorem 3.1)

`encode c u` maps the encoding of a bundled game `G` to the encoding `encodeBits` of
`reducedHypergraph c u G`, the hypergraph `H` of Appendix A with `ℓ = 2c²` layers and alphabets of
sizes `7^u` and `2^u`: the vertex count in unary, then one bit per ordered triple of vertex codes,
set when some ordering of the triple passes `orderedAccept`. `encode_mem_FP` shows the writer is
polynomial-time and `encode_eq` that it is correct on every instance of Theorem A.2's promise.
-/

noncomputable section

namespace Hardness.FourToOne.HypergraphEncoder

open RepeatedEncoder
open AppendixA AppendixA.Layered

theorem vertexCount_encode (G : UniqueGames.DKKMS.BundledGame) (ℓ : ℕ) :
    vertexCount G.sA G.sB ℓ G.encode =
      Fintype.card (HVertex (Fin G.nA) (Fin G.nB) (Fin G.sA) (Fin G.sB) ℓ) := by
  simp only [vertexCount, header_zero_encode, header_one_encode, card_hVertex_fin]

theorem tripleAccept_iff (G : UniqueGames.DKKMS.BundledGame) (hsB : 0 < G.sB)
    (hproj : IsProjectionGame G.game) (c ℓ : ℕ)
    (p : Fin (Fintype.card (HVertex (Fin G.nA) (Fin G.nB) (Fin G.sA) (Fin G.sB) ℓ)) ×
      Fin (Fintype.card (HVertex (Fin G.nA) (Fin G.nB) (Fin G.sA) (Fin G.sB) ℓ)) ×
      Fin (Fintype.card (HVertex (Fin G.nA) (Fin G.nB) (Fin G.sA) (Fin G.sB) ℓ))) :
    tripleAccept c G.sA G.sB ℓ G.encode p.1 p.2.1 p.2.2 ↔
      tripleTable ⟨_, (hypergraph (toProjLabelCover G hsB) c ℓ).map
        (hVertexNumbering G.nA G.nB G.sA G.sB ℓ)⟩ (tripleEquiv _ p) = true := by
  rw [tripleTable_map_eq_true]
  have h (x y z) := orderedAccept_iff G hsB hproj c ℓ
    ((hVertexNumbering G.nA G.nB G.sA G.sB ℓ).symm x)
    ((hVertexNumbering G.nA G.nB G.sA G.sB ℓ).symm y)
    ((hVertexNumbering G.nA G.nB G.sA G.sB ℓ).symm z)
  simp only [Equiv.apply_symm_apply] at h
  simp only [tripleAccept, h]

/-- On an encoded projection game, `table` is the triple table of `H` relabelled by
`hVertexNumbering`. -/
theorem table_encode (G : UniqueGames.DKKMS.BundledGame) (hsB : 0 < G.sB)
    (hproj : IsProjectionGame G.game) (c ℓ : ℕ) :
    table c G.sA G.sB ℓ G.encode =
      List.ofFn (tripleTable ⟨_, (hypergraph (toProjLabelCover G hsB) c ℓ).map
        (hVertexNumbering G.nA G.nB G.sA G.sB ℓ)⟩) := by
  let n := Fintype.card (HVertex (Fin G.nA) (Fin G.nB) (Fin G.sA) (Fin G.sB) ℓ)
  have hn := vertexCount_encode G ℓ
  apply List.ext_getElem
  · simp only [table, List.length_map, List.length_range, List.length_ofFn, hn]
  · intro k hk hk'
    simp only [table, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [hn]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    let idx : Fin (n * (n * n)) := ⟨k, by simpa only [List.length_ofFn] using hk'⟩
    let p := (tripleEquiv n).symm idx
    have h0 : (p.1 : ℕ) = k / (n * n) := rfl
    have h1 : (p.2.1 : ℕ) = k % (n * n) / n := rfl
    have h2 : (p.2.2 : ℕ) = k % (n * n) % n := rfl
    have h := tripleAccept_iff G hsB hproj c ℓ p
    rw [(tripleEquiv n).apply_symm_apply idx] at h
    simpa only [h0, h1, h2] using h

/-- On every instance of Theorem A.2's promise (`IsTheoremA2Instance G u`) the writer outputs the
encoding of `reducedHypergraph c u G`.  Its behaviour outside that promise is irrelevant to a
promise reduction. -/
theorem encode_eq (c u : ℕ) (G : UniqueGames.DKKMS.BundledGame)
    (hA : IsTheoremA2Instance G u) :
    encode c u G.encode = encodeBits (reducedHypergraph c u G) := by
  rcases G with ⟨nA, nB, sA, sB, game⟩
  obtain ⟨hsA, hsB, hproj, -⟩ := hA
  simp only at hsA hsB
  subst sA
  subst sB
  rw [reducedHypergraph_eq c u ⟨rfl, rfl⟩]
  simp only [encode, encodeBits, table_encode _ (by positivity) hproj]
  rw [vertexCount_encode (⟨nA, nB, 7 ^ u, 2 ^ u, game⟩ : UniqueGames.DKKMS.BundledGame)]
  rfl

end Hardness.FourToOne.HypergraphEncoder
