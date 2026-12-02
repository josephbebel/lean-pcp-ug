import PCP.HarshaSudan.Encoded.APPrime.SelectedUpdateQuery
import PCP.HarshaSudan.Encoded.MIP.PointVector
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierUpdateQuery
import PCP.HarshaSudan.Encoded.Graph.SourceSearch
import PCP.HarshaSudan.Encoded.BinaryField.PrimitiveOrder
import PCP.HarshaSudan.Encoded.APPrime.LagrangeBasis
import PCP.HarshaSudan.Encoded.APPrimeSource.NodeQuery

/-!
# The coordinate-update questions at the fields selected by the source

`sourceUpdateQueryProgram` computes the coordinate-update queries of the `AP'` verifier
(Harsha–Sudan Definition 22) from the encoded 3SAT source, a point rank, a coordinate and a grid
index; the fields, the embedding root and the dimension are read from `graphSourceSearchInput`,
and the outer order word is computed from the outer modulus and the source cap. The Frontier
implementation runs in polynomial time (`frontierSourceUpdateQuery_computableInPolyTime`), and
each output word decodes to the corresponding row of the paper's update query
(`sourceUpdateQueryProgram_reflect`).
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS

theorem frontierUpdateQuery_eq_legacy (inner outer beta cap rankWord gridWord : List Bool)
    (dim coordinate : ℕ) (hcap : cap.length = 2 ^ outer.length)
    (hinner : 2 ^ inner.length ≤ cap.length) (houter : 0 < outer.length)
    (hgrid : gridWord.length < 2 ^ inner.length) :
    frontierUpdateQuery outer beta inner.length dim rankWord.length coordinate gridWord.length =
      selectedUpdatePointProgram (wirePair inner (wirePair outer (wirePair beta (wirePair cap
        (wirePair (List.replicate dim false) (wirePair rankWord
          (wirePair (List.replicate coordinate false) gridWord))))))) := by
  let q := List.replicate cap.length true
  let point := selectedPointVectorProgram (wirePair (wirePair outer (wirePair q rankWord))
    (List.replicate dim false))
  let grid := embeddedGridWordProgram (wirePair inner (wirePair outer (wirePair beta (wirePair cap gridWord))))
  have hnode :
      gridDigitProgram 0 (wirePair inner (wirePair (orderRulerProgram (UniqueGames.DKKMS.wirePair inner cap)) gridWord)) =
        (Cslib.BitString.lowBits inner.length gridWord.length).reverse := by
    rw [orderRulerProgram_replicate inner cap hinner]
    erw [gridDigitProgram_reflect _ _ _ _ (by simp) (by simp)]
    simpa [Nat.mod_eq_of_lt hgrid] using
      (frontierGridDigit_eq_index inner.length gridWord.length 0).symm
  let value := frontierEval outer beta (Cslib.BitString.lowBits inner.length gridWord.length).reverse
  have hgridEq : value ++ List.replicate (outer.length - value.length) false = grid := by
    unfold value grid embeddedGridWordProgram
    simp only [
      wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    have hnodeWire := hnode
    rw [hnodeWire]
    rw [padCoefficientWord_eq_append _ _ (frontierEval_length_le _ _ _)]
  simp only [frontierUpdateQuery, selectedUpdatePointProgram, selectedUpdateTailProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.flatMap_def, List.length_replicate]
  rw [padCoefficientWord_eq_take_append]
  change ((frontierGraphModularMul outer beta)^[coordinate + 2] [true] ++
      List.replicate outer.length false).take outer.length ++ _ =
    ((frontierGraphModularMul outer beta)^[coordinate + 2] [true] ++
      List.replicate outer.length false).take outer.length ++
      updatePointTailProgram (wirePair (wirePair outer (wirePair point
        (wirePair grid (List.replicate coordinate false)))) (List.replicate dim false))
  rw [updatePointTailProgram_eq _ _ _ _ _, updatePointRows_eq_flatten]
  congr 2
  apply List.map_congr_left
  intro i hi
  by_cases h : i = coordinate
  · subst i
    rw [if_pos rfl]
    simpa only [ite_true] using hgridEq
  · have he : List.replicate i false ≠ List.replicate coordinate false :=
      fun hh => h (by simpa using congrArg List.length hh)
    rw [ite_eq_right h, if_neg he]
    let j : Fin dim := ⟨i, List.mem_range.mp hi⟩
    change _ = frontierFieldSlot outer.length point j.val
    erw [selectedPointVectorProgram_block_wire outer q rankWord dim j]
    erw [uniformPointDigitProgram_reflect _ _ _ _ (by simp [q, hcap])
      (by simpa [q] using hcap.le)]
    rw [padCoefficientWord_eq_append _ _ (by simp), List.length_ofFn, Nat.sub_self,
      List.replicate_zero, List.append_nil]
    simpa only [q, List.length_replicate, hcap] using
      frontierGridDigit_eq_index outer.length rankWord.length i

/-- The coordinate-update query of the `AP'` verifier, on input
`wirePair source (wirePair pointRank (wirePair unaryCoordinate unaryGridIndex))`: the selector word
`beta ^ (j + 2)` followed by the updated point. The inner and outer moduli, the embedding root
`beta`, the outer order word and the dimension `mm + 2` are computed from `source`; the result
is `selectedUpdatePointProgram` at those parameters. -/
def sourceUpdateQueryProgram (C scale u : ℕ) (z : List Bool) : List Bool :=
  let source := UniqueGames.DKKMS.wirePairPrefix z
  let query := UniqueGames.DKKMS.wirePairSuffix z
  let pointRank := UniqueGames.DKKMS.wirePairPrefix query
  let coordinate := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix query)
  let gridIndex := UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix query)
  let graph := graphSourceSearchInput C scale u (UniqueGames.DKKMS.wirePair source [])
  let geometry := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairPrefix graph)
  let outer := UniqueGames.DKKMS.wirePairPrefix geometry
  let rest := UniqueGames.DKKMS.wirePairSuffix geometry
  let beta := UniqueGames.DKKMS.wirePairPrefix rest
  let inner := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix rest)
  let mm := UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix rest)
  let q := orderRulerProgram
    (UniqueGames.DKKMS.wirePair outer (sourceOuterCapProgram C scale u source))
  selectedUpdatePointProgram
    (UniqueGames.DKKMS.wirePair inner (UniqueGames.DKKMS.wirePair outer (UniqueGames.DKKMS.wirePair beta
      (UniqueGames.DKKMS.wirePair q (UniqueGames.DKKMS.wirePair (mm ++ [false, false])
        (UniqueGames.DKKMS.wirePair pointRank (UniqueGames.DKKMS.wirePair coordinate gridIndex)))))))

theorem frontierSourceUpdateQuery_eq_legacy (C scale u : ℕ) (source rank grid : List Bool)
    (coordinate : ℕ)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hgrid : grid.length < 2 ^ (frontierSourceModuli C scale u source).2.length) :
    frontierSourceUpdateQuery C scale u source rank.length coordinate grid.length =
      sourceUpdateQueryProgram C scale u
        (wirePair source (wirePair rank (wirePair (List.replicate coordinate false) grid))) := by
  obtain ⟨hg, hp, hdeg, hcap, _⟩ :=
    frontierQuerySourceGeometry_eq_legacy C scale u source he hu hc
  have hm (m : ℕ) : List.replicate m false ++ [false, false] =
      List.replicate (m + 2) false := by simp only [List.replicate_add]; rfl
  unfold frontierSourceUpdateQuery sourceUpdateQueryProgram
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, hg, hm, orderRulerProgram_replicate _ _ hcap]
  apply frontierUpdateQuery_eq_legacy _ _ _ _ _ _ _ _ (List.length_replicate ..) _ hp hgrid
  simpa only [List.length_replicate] using Nat.pow_le_pow_right (by decide : 0 < 2) hdeg

attribute [local irreducible] graphSourceSearchInput
  selectedUpdatePointProgram orderRulerProgram

set_option linter.style.haveILetI false in
/-- With `mm` and `e` given by the source parameter formulas, there are irreducible inner and
outer moduli of lengths `e` and `e * u` and a root `beta` of the inner modulus in the outer field
such that, for every matrix family `rhoHat`, point rank `c`, coordinate `j`, grid index `l` and
row, the row-th output word decodes to the row-th coordinate of the update query
`queryPoint … (Sum.inr (Sum.inr (Sum.inl (j, l))))` at the point of rank `c`. -/
theorem sourceUpdateQueryProgram_reflect (C scale u : ℕ)
    (source : List Bool) (mm e : ℕ) [NeZero mm]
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
      ∃ hirr : Irreducible (modulus (List.ofFn inner)),
      ∃ horr : Irreducible (modulus (List.ofFn outer)),
      let innerW := List.ofFn inner
      let outerW := List.ofFn outer
      let beta := rootSearchProgram
        (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
      letI : Fact (Irreducible (modulus innerW)) := ⟨hirr⟩
      letI : Fact (Irreducible (modulus outerW)) := ⟨horr⟩
      letI : Fintype (AdjoinRoot (modulus innerW)) :=
        Module.fintypeOfFintype
          (AdjoinRoot.powerBasis (modulus_monic innerW).ne_zero).basis
      letI : Fintype (AdjoinRoot (modulus outerW)) :=
        Module.fintypeOfFintype
          (AdjoinRoot.powerBasis (modulus_monic outerW).ne_zero).basis
      letI : DecidableEq (AdjoinRoot (modulus innerW)) := Classical.decEq _
      letI : DecidableEq (AdjoinRoot (modulus outerW)) := Classical.decEq _
      ∃ hroot : Polynomial.aeval
        (AdjoinRoot.mk (modulus outerW) (decode beta)) (modulus innerW) = 0,
      ∃ hinnerCard : Fintype.card (AdjoinRoot (modulus innerW)) = 2 ^ e,
      ∃ houterCard : Fintype.card (AdjoinRoot (modulus outerW)) = 2 ^ (e * u),
      ∀ (rhoHat : Fin 6 →
          Matrix (Fin (mm + 2)) (Fin (mm + 2))
            (AdjoinRoot (modulus outerW)))
        (c : Fin (Fintype.card (AdjoinRoot (modulus outerW)) ^ (mm + 2)))
        (j : Fin (mm + 2))
        (l : Fin (gridOf
          (AdjoinRoot.liftAlgHom (modulus innerW)
            (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
            (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom).card)
        (row : Fin (mm + 3)),
        let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
          (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
          (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
        let enum := canonicalPrimeGridEnum iota innerW.length
          (quotientCoeffEquiv (modulus innerW) innerW.length
            (modulus_monic innerW)
            (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW)))
          (by simpa [innerW] using hinnerCard)
        AdjoinRoot.mk (modulus outerW) (decode (frontierFieldSlot outerW.length
          (sourceUpdateQueryProgram C scale u
            (wirePair source (wirePair (List.replicate c.val true)
              (wirePair (List.replicate j.val false)
                (List.replicate l.val true))))) row.val)) =
          queryPoint (mm + 2) (gridOf iota).card
            (fun i => (AdjoinRoot.mk (modulus outerW) (decode beta)) ^ (i.val + 1))
            (fun q => (enum q : AdjoinRoot (modulus outerW)))
            rhoHat
            ((selectedPointEquiv
              (quotientCoeffEquiv (modulus outerW) outerW.length
                (modulus_monic outerW)
                (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)))
              (by simpa [outerW] using houterCard)).symm c)
            (Sum.inr (Sum.inr (Sum.inl (j, l)))) row := by
  classical
  obtain ⟨inner, outer, hirr, horr, hroot, _, hgraph⟩ :=
    graphSourceSearchInput_reflect C scale u source [] mm e
      hmm he hepos hupos hroute hQ hpad
  letI : Fact (Irreducible (modulus (List.ofFn inner))) := ⟨hirr⟩
  letI : Fact (Irreducible (modulus (List.ofFn outer))) := ⟨horr⟩
  letI : Fintype (AdjoinRoot (modulus (List.ofFn inner))) :=
    Module.fintypeOfFintype
      (AdjoinRoot.powerBasis (modulus_monic (List.ofFn inner)).ne_zero).basis
  letI : Fintype (AdjoinRoot (modulus (List.ofFn outer))) :=
    Module.fintypeOfFintype
      (AdjoinRoot.powerBasis (modulus_monic (List.ofFn outer)).ne_zero).basis
  letI : DecidableEq (AdjoinRoot (modulus (List.ofFn inner))) := Classical.decEq _
  letI : DecidableEq (AdjoinRoot (modulus (List.ofFn outer))) := Classical.decEq _
  have hinnerRank : Module.finrank (ZMod 2)
      (AdjoinRoot (modulus (List.ofFn inner))) = (List.ofFn inner).length := by
    rw [(AdjoinRoot.powerBasis (modulus_monic (List.ofFn inner)).ne_zero).finrank,
      AdjoinRoot.powerBasis_dim,
      Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree (List.ofFn inner))]
  have houterRank : Module.finrank (ZMod 2)
      (AdjoinRoot (modulus (List.ofFn outer))) = (List.ofFn outer).length := by
    rw [(AdjoinRoot.powerBasis (modulus_monic (List.ofFn outer)).ne_zero).finrank,
      AdjoinRoot.powerBasis_dim,
      Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree (List.ofFn outer))]
  have hinnerCard : Fintype.card (AdjoinRoot (modulus (List.ofFn inner))) =
      2 ^ e := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), hinnerRank]
    simp
  have houterCard : Fintype.card (AdjoinRoot (modulus (List.ofFn outer))) =
      2 ^ (e * u) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), houterRank]
    simp
  refine ⟨inner, outer, hirr, horr, hroot, hinnerCard, houterCard, ?_⟩
  intro rhoHat c j l row
  dsimp only
  let innerW := List.ofFn inner
  let outerW := List.ofFn outer
  let beta := rootSearchProgram
    (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
  let q := orderRulerProgram
    (UniqueGames.DKKMS.wirePair outerW (sourceOuterCapProgram C scale u source))
  have houterCap : 2 ^ outerW.length ≤
      (sourceOuterCapProgram C scale u source).length := by
    have hc := encodedOuterPrimitiveModulusInput_covers C scale u e source hroute
    simpa only [encodedOuterPrimitiveModulusInput, UniqueGames.DKKMS.wirePairSuffix_wirePair,
      outerW, List.length_ofFn] using hc
  have hq : q.length = 2 ^ outerW.length := by
    change (orderRulerProgram
      (UniqueGames.DKKMS.wirePair outerW (sourceOuterCapProgram C scale u source))).length = _
    rw [orderRulerProgram_replicate outerW
      (sourceOuterCapProgram C scale u source) houterCap]
    simp
  have hinnerCap : 2 ^ innerW.length ≤ 2 ^ outerW.length := by
    have hexp : e ≤ e * u := by
      simpa using Nat.mul_le_mul_left e hupos
    simpa [innerW, outerW] using
      Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hexp
  have hinnerCard' : Fintype.card (AdjoinRoot (modulus innerW)) =
      2 ^ innerW.length := by
    simpa [innerW] using hinnerCard
  have houterCard' : Fintype.card (AdjoinRoot (modulus outerW)) =
      2 ^ outerW.length := by
    simpa [outerW] using houterCard
  have houterPos : 0 < outerW.length := by
    simp [outerW, Nat.mul_pos hepos hupos]
  have href := selectedUpdateQueryPoint_reflect innerW outerW beta
    (mm + 2) q hinnerCard' houterCard'
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
    houterPos hq hinnerCap hroot rhoHat c j l row
  simp only [sourceUpdateQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    hgraph]
  have hdim : List.replicate mm false ++ [false, false] =
      List.replicate (mm + 2) false := by
    rw [List.replicate_add]
    rfl
  rw [hdim]
  exact href

end BinaryPolynomial
end
end PCP.HarshaSudan
