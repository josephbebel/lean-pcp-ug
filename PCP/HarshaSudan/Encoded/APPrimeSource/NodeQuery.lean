import PCP.HarshaSudan.Encoded.APPrime.NodeQuery
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierNodeQuery
import PCP.HarshaSudan.Encoded.Graph.SourceSearch
import PCP.HarshaSudan.Encoded.APPrime.LagrangeBasis
import PCP.HarshaSudan.Encoded.APPrime.SelectedTensor

/-!
# The node questions at the fields selected by the source

`sourceNodeQueryProgram` computes the node queries of the `AP'` verifier (Harsha–Sudan
Definition 22) from the encoded 3SAT source, a unary point rank and a unary node index; the
outer modulus, the embedding root `beta` and the dimension are read from
`graphSourceSearchInput`, and the outer order word is computed from the outer modulus and the
source cap. The Frontier implementation runs in polynomial time,
each output word decodes to the corresponding row of the paper's node query
(`sourceNodeQueryProgram_reflect`), and the output has `mm + 3` words of width `e * u`
(`sourceNodeQueryProgram_length`), the same as a matrix query.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS

/-- The node query of the `AP'` verifier, on input
`wirePair source (wirePair unaryPointRank unaryNodeIndex)`. The outer modulus, the embedding root
`beta`, the outer order word and the dimension `mm + 2` are computed from `source`; the result is
`selectedNodeQueryProgram` at those parameters, the point of the given rank and the given node. -/
def sourceNodeQueryProgram (C scale u : ℕ) (z : List Bool) : List Bool :=
  let source := UniqueGames.DKKMS.wirePairPrefix z
  let pointRank := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix z)
  let nodeIndex := UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix z)
  let graph := graphSourceSearchInput C scale u (UniqueGames.DKKMS.wirePair source [])
  let geometry := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairPrefix graph)
  let outer := UniqueGames.DKKMS.wirePairPrefix geometry
  let beta := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix geometry)
  let mm := UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix geometry))
  let q := orderRulerProgram
    (UniqueGames.DKKMS.wirePair outer (sourceOuterCapProgram C scale u source))
  selectedNodeQueryProgram
    (UniqueGames.DKKMS.wirePair outer (UniqueGames.DKKMS.wirePair beta (UniqueGames.DKKMS.wirePair q (UniqueGames.DKKMS.wirePair (mm ++ [false, false])
      (UniqueGames.DKKMS.wirePair pointRank nodeIndex)))))

theorem frontierRankedPoint_eq_legacy (outer q rankWord : List Bool) (dim : ℕ)
    (hq : q.length = 2 ^ outer.length) :
    ((List.range dim).map fun i =>
      (Cslib.BitString.lowBits outer.length
        (rankWord.length >>> (outer.length * i))).reverse).flatten =
    selectedPointVectorProgram (wirePair (wirePair outer (wirePair q rankWord)) (List.replicate dim false)) := by
  erw [selectedPointVectorProgram_eq]
  simp only [selectedPointVectorWords_eq_flatten, UniqueGames.DKKMS.wirePairPrefix_wirePair, UniqueGames.DKKMS.wirePairSuffix_wirePair,
    List.length_replicate]
  congr 1
  apply List.map_congr_left
  intro i _
  erw [uniformPointDigitProgram_reflect _ _ _ _ (by rw [hq]; positivity) hq.le]
  rw [padCoefficientWord_eq_append _ _ (by simp), List.length_ofFn, Nat.sub_self,
    List.replicate_zero, List.append_nil]
  simpa only [List.length_replicate, hq] using
    frontierGridDigit_eq_index outer.length rankWord.length i

theorem frontierNodeQuery_eq_legacy (outer beta q rankWord nodeWord : List Bool) (dim : ℕ)
    (hq : q.length = 2 ^ outer.length) (houter : 0 < outer.length) :
    frontierNodeQuery outer beta dim rankWord.length nodeWord.length =
      selectedNodeQueryProgram (wirePair outer (wirePair beta (wirePair q (wirePair (List.replicate dim false)
        (wirePair rankWord nodeWord))))) := by
  simp only [frontierNodeQuery, selectedNodeQueryProgram, UniqueGames.DKKMS.wirePairPrefix_wirePair, UniqueGames.DKKMS.wirePairSuffix_wirePair]
  erw [frontierRankedPoint_eq_legacy outer q rankWord dim hq]
  rw [padCoefficientWord_eq_take_append]

theorem frontierSourceNodeQuery_eq_legacy (C scale u : ℕ) (source rank index : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    frontierSourceNodeQuery C scale u source rank.length index.length =
      sourceNodeQueryProgram C scale u (wirePair source (wirePair rank index)) := by
  obtain ⟨hg, hp, _, hcap, _⟩ := frontierQuerySourceGeometry_eq_legacy C scale u source he hu hc
  unfold frontierSourceNodeQuery sourceNodeQueryProgram
  have hm (m : ℕ) : List.replicate m false ++ [false, false] =
      List.replicate (m + 2) false := by simp only [List.replicate_add]; rfl
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, hg, hm]
  apply frontierNodeQuery_eq_legacy _ _ _ _ _ _ _ hp
  rw [orderRulerProgram_replicate _ _ hcap, List.length_replicate]

attribute [local irreducible] graphSourceSearchInput
  selectedNodeQueryProgram orderRulerProgram

set_option linter.style.haveILetI false in
/-- At the outer field selected by the source, with `mm` and `e` given by the source parameter
formulas: there are an irreducible outer modulus of length `e * u` and a root word `beta` such
that, for every matrix family `rhoHat`, point rank `c`, node index `j ≤ mm + 3` and row, the
row-th output word decodes to the row-th coordinate of the node query
`queryPoint … (Sum.inl j)` (with heads the powers `beta ^ (i + 1)`) at the point of rank `c`. -/
theorem sourceNodeQueryProgram_reflect (C scale u : ℕ)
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
      ∃ horr : Irreducible (modulus (List.ofFn outer)),
      let innerW := List.ofFn inner
      let outerW := List.ofFn outer
      let beta := rootSearchProgram
        (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
      letI : Fact (Irreducible (modulus outerW)) := ⟨horr⟩
      letI : Fintype (AdjoinRoot (modulus outerW)) :=
        Module.fintypeOfFintype
          (AdjoinRoot.powerBasis (modulus_monic outerW).ne_zero).basis
      ∃ hcard : Fintype.card (AdjoinRoot (modulus outerW)) = 2 ^ (e * u),
      ∀ (h : ℕ) (hs : Fin h → AdjoinRoot (modulus outerW))
        (rhoHat : Fin 6 → Matrix (Fin (mm + 2)) (Fin (mm + 2))
          (AdjoinRoot (modulus outerW)))
        (c : Fin (Fintype.card (AdjoinRoot (modulus outerW)) ^ (mm + 2)))
        (j : Fin (mm + 4)) (row : Fin (mm + 3)),
        AdjoinRoot.mk (modulus outerW) (decode (frontierFieldSlot outerW.length
          (sourceNodeQueryProgram C scale u
            (wirePair source (wirePair (List.replicate c.val true)
              (List.replicate j.val true)))) row.val)) =
          queryPoint (mm + 2) h
            (fun i => (AdjoinRoot.mk (modulus outerW) (decode beta)) ^ (i.val + 1))
            hs rhoHat
            ((selectedPointEquiv
              (quotientCoeffEquiv (modulus outerW) outerW.length (modulus_monic outerW)
                (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)))
              (by simpa [outerW] using hcard)).symm c)
            (Sum.inl j) row := by
  classical
  obtain ⟨inner, outer, _, horr, _, _, hgraph⟩ :=
    graphSourceSearchInput_reflect C scale u source [] mm e
      hmm he hepos hupos hroute hQ hpad
  letI : Fact (Irreducible (modulus (List.ofFn outer))) := ⟨horr⟩
  letI : Fintype (AdjoinRoot (modulus (List.ofFn outer))) :=
    Module.fintypeOfFintype
      (AdjoinRoot.powerBasis (modulus_monic (List.ofFn outer)).ne_zero).basis
  have hfinrank : Module.finrank (ZMod 2)
      (AdjoinRoot (modulus (List.ofFn outer))) = (List.ofFn outer).length := by
    rw [(AdjoinRoot.powerBasis (modulus_monic (List.ofFn outer)).ne_zero).finrank,
      AdjoinRoot.powerBasis_dim,
      Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree (List.ofFn outer))]
  have hcard : Fintype.card (AdjoinRoot (modulus (List.ofFn outer))) =
      2 ^ (e * u) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), hfinrank]
    simp
  refine ⟨inner, outer, horr, hcard, ?_⟩
  intro h hs rhoHat c j row
  let innerW := List.ofFn inner
  let outerW := List.ofFn outer
  let beta := rootSearchProgram
    (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
  let q := orderRulerProgram
    (UniqueGames.DKKMS.wirePair outerW (sourceOuterCapProgram C scale u source))
  have hcap : 2 ^ outerW.length ≤
      (sourceOuterCapProgram C scale u source).length := by
    have hc := encodedOuterPrimitiveModulusInput_covers C scale u e source hroute
    simpa only [encodedOuterPrimitiveModulusInput, UniqueGames.DKKMS.wirePairSuffix_wirePair,
      outerW, List.length_ofFn] using hc
  have hq : q.length = 2 ^ outerW.length := by
    change (orderRulerProgram
      (UniqueGames.DKKMS.wirePair outerW (sourceOuterCapProgram C scale u source))).length = _
    rw [orderRulerProgram_replicate outerW
      (sourceOuterCapProgram C scale u source) hcap]
    simp
  have houterpos : 0 < outerW.length := by
    simp only [outerW, List.length_ofFn]
    exact Nat.mul_pos hepos hupos
  have hcard' : Fintype.card (AdjoinRoot (modulus outerW)) =
      2 ^ outerW.length := by
    simpa [outerW] using hcard
  have href := selectedNodeQueryProgram_reflect outerW beta q
    hcard' hq houterpos (mm + 2) h hs rhoHat c j row
  simp only [sourceNodeQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    hgraph]
  have hdim : List.replicate mm false ++ [false, false] =
      List.replicate (mm + 2) false := by
    rw [List.replicate_add]
    rfl
  rw [hdim]
  exact href

/-- Under the same parameter equations, a node query consists of `mm + 3` words of width
`e * u` (one head and `mm + 2` point coordinates), the same length as a matrix query. -/
theorem sourceNodeQueryProgram_length (C scale u : ℕ)
    (source rank node : List Bool) (mm e : ℕ)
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
    (sourceNodeQueryProgram C scale u (wirePair source (wirePair rank node))).length =
      (mm + 3) * (e * u) := by
  obtain ⟨inner, outer, _, _, _, _, hgraph⟩ :=
    graphSourceSearchInput_reflect C scale u source [] mm e
      hmm he hepos hupos hroute hQ hpad
  simp only [sourceNodeQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    hgraph]
  have hdim : List.replicate mm false ++ [false, false] =
      List.replicate (mm + 2) false := by
    rw [List.replicate_add]
    rfl
  rw [hdim]
  erw [selectedNodeQueryProgram_length]
  simp [Nat.add_assoc]

end BinaryPolynomial
end
end PCP.HarshaSudan
