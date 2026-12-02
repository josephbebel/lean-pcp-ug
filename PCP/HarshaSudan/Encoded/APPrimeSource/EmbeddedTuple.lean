import PCP.HarshaSudan.Encoded.APPrime.EmbeddedTuple

/-!
# The embedded grid tuple at the fields selected by the source

This file specializes the reflection lemmas for `apPrimeEmbeddedTupleProgram` (the query tuple of
the `AP'` graph query, Harsha–Sudan Definition 22) to the inner and outer fields that
`graphSourceSearchInput` selects from the encoded 3SAT source. Under the parameter equations
for the dimension `mm` and the inner extension degree `e`, the `i`-th outer coefficient word of
the tuple of rank `j` is the image under the field embedding of the `i`-th coordinate of the
`j`-th grid point (`apPrimeEmbeddedTupleProgram_source_reflect`), and the tuple consists of
`mm + 1` words of width `e * u` (`apPrimeEmbeddedTupleProgram_source_length`).
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan Polynomial UniqueGames.DKKMS

/-- At the fields selected by the source, with `mm` and `e` given by the source parameter
formulas: there are inner and outer modulus words of lengths `e` and `e * u` and a root `beta`
of the inner modulus in the outer field such that, for every grid rank `j` and `i ≤ mm`, the
`i`-th outer word of the embedded tuple of rank `j` decodes to the image under
`AdjoinRoot.liftAlgHom` of the `i`-th coordinate of the `j`-th grid point. -/
theorem apPrimeEmbeddedTupleProgram_source_reflect (C scale u : ℕ)
    (source : List Bool) (mm e : ℕ)
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm) :
    ∃ inner : Fin e → Bool, ∃ outer : Fin (e * u) → Bool,
      let innerW := List.ofFn inner
      let outerW := List.ofFn outer
      let beta := rootSearchProgram
        (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
      ∃ hroot : Polynomial.aeval
        (AdjoinRoot.mk (modulus outerW) (decode beta)) (modulus innerW) = 0,
      ∀ (j : Fin ((2 ^ innerW.length) ^ (mm + 2))) (i : Fin (mm + 1)),
        AdjoinRoot.mk (modulus outerW)
          (decode (frontierFieldSlot outerW.length (apPrimeEmbeddedTupleProgram C scale u
            (wirePair source (List.replicate j.val true))) i.val)) =
          (AdjoinRoot.liftAlgHom (modulus innerW)
            (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
            (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
            ((coefficientPointEquiv
              (quotientCoeffEquiv (modulus innerW) innerW.length
                (modulus_monic innerW)
                (Polynomial.natDegree_eq_of_degree_eq_some
                  (modulus_degree innerW)))).symm j i.castSucc) := by
  obtain ⟨inner, outer, _, _, hroot, _, hgraph⟩ :=
    graphSourceSearchInput_reflect C scale u source [] mm e
      hmm he hepos hupos hroute hQ hpad
  refine ⟨inner, outer, hroot, ?_⟩
  intro j i
  let innerW := List.ofFn inner
  let outerW := List.ofFn outer
  let beta := rootSearchProgram
    (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
  have hroute' : 2 ^ innerW.length ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale := by
    simpa [innerW] using hroute
  have href := embeddedTupleFold_grid_coefficientPoint_reflect
    C scale source innerW outerW beta mm j i hroot hroute'
  dsimp only at href
  have hdim : List.replicate mm false ++ [false, false] =
      List.replicate (mm + 2) false := by
    rw [List.replicate_add]
    rfl
  simp only [apPrimeEmbeddedTupleProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    hgraph, List.length_replicate, hdim]
  exact href

/-- Under the same parameter equations, the embedded tuple consists of `mm + 1` outer
coefficient words, each of width `e * u`. -/
theorem apPrimeEmbeddedTupleProgram_source_length (C scale u : ℕ)
    (source rank : List Bool) (mm e : ℕ)
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm) :
    (apPrimeEmbeddedTupleProgram C scale u
      (wirePair source rank)).length = (mm + 1) * (e * u) := by
  obtain ⟨inner, outer, _, _, _, _, hgraph⟩ :=
    graphSourceSearchInput_reflect C scale u source [] mm e
      hmm he hepos hupos hroute hQ hpad
  have hlen := apPrimeEmbeddedTupleProgram_length C scale u source rank
  simp only [hgraph, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, List.length_ofFn] at hlen
  exact hlen

end BinaryPolynomial
end
end PCP.HarshaSudan
