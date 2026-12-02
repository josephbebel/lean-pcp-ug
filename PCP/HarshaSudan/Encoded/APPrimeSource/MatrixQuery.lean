import PCP.HarshaSudan.Encoded.APPrime.SelectedMatrixQuery
import PCP.HarshaSudan.Encoded.MIP.PointVector
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierMatrixQuery
import PCP.HarshaSudan.Encoded.Graph.SourceSearch
import PCP.HarshaSudan.Encoded.APPrimeSource.NodeQuery

/-!
# The matrix questions at the fields selected by the source

`sourceMatrixQueryProgram C scale u k` computes the `k`-th of the six matrix queries of the `AP'`
verifier (Harsha–Sudan Definition 22) from the encoded 3SAT source and a unary point rank: the
outer modulus, the embedding root `beta` and the dimension `mm` are read from
`graphSourceSearchInput`, the outer order word is computed from the outer modulus and the source
cap, and the point is the one of the given rank. The Frontier implementation runs in polynomial
time. Each output word decodes to the
corresponding row of the paper's matrix query (`sourceMatrixQueryProgram_reflect`); and the
output has `mm + 3` words of width `e * u` (`sourceMatrixQueryProgram_length`).
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS

attribute [local irreducible] frontierGraphModularMul

open Cslib.AffineDisperser.Li Polynomial in
theorem frontierMatrixSuccessorRow_pad_eq_legacy (b : Bool) (outer beta flat : List Bool)
    (m rank i : ℕ) (hiBound : i < m + 2)
    (hslot : ∀ j < m + 2, frontierFieldSlot outer.length flat j =
      (Cslib.BitString.lowBits outer.length (rank >>> (outer.length * j))).reverse) :
    padCoefficientWord outer.length (frontierMatrixSuccessorRow b outer beta m rank i) =
      padCoefficientWord outer.length (homogeneousRowWordProgram b
        (wirePair outer (wirePair beta (wirePair (List.replicate m false)
          (wirePair (List.replicate i false) flat))))) := by
  have hzero : frontierFieldSlot outer.length flat 0 =
      (Cslib.BitString.lowBits outer.length rank).reverse := by
    simpa using hslot 0 (by omega)
  have hlast := hslot m (by omega)
  apply congrArg (padCoefficientWord outer.length)
  unfold frontierMatrixSuccessorRow homogeneousRowWordProgram
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, ← List.replicate_succ, List.length_replicate,
    List.length_nil, hlast, hzero]
  by_cases hi : i = m + 1
  · simp [hi]
  · by_cases hj : i = m
    · simp [hi, hj]
    · by_cases hk : i + 1 = m
      · simp [hi, hj, hk,
          homogeneousLastWordProgram]
      · have hnext := hslot (i + 1) (by omega)
        simp [hi, hj, hk, hnext]

attribute [local irreducible] frontierNodeQuery frontierMatrixSuccessorRow

theorem frontierMatrixSuccessor_eq_legacy (b : Bool) (outer beta q rankWord : List Bool)
    (m : ℕ) (hq : q.length = 2 ^ outer.length) :
    ((List.range (m + 2)).flatMap fun i =>
      padCoefficientWord outer.length (frontierMatrixSuccessorRow b outer beta m rankWord.length i)) =
    homogeneousMatrixVectorProgram b (wirePair outer (wirePair beta (wirePair (List.replicate m false)
      (selectedPointVectorProgram (wirePair (wirePair outer (wirePair q rankWord))
        (List.replicate (m + 2) false)))))) := by
  let flat := selectedPointVectorProgram (wirePair (wirePair outer (wirePair q rankWord))
    (List.replicate (m + 2) false))
  rw [homogeneousMatrixVectorProgram_eq, homogeneousMatrixVectorWords_eq_flatten]
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro i hi
  apply frontierMatrixSuccessorRow_pad_eq_legacy b outer beta flat m rankWord.length i
    (List.mem_range.mp hi)
  intro j hj
  let idx : Fin (m + 2) := ⟨j, hj⟩
  erw [selectedPointVectorProgram_block_wire outer q rankWord (m + 2) idx]
  erw [uniformPointDigitProgram_reflect _ _ _ _ (by rw [hq]; positivity) hq.le,
    padCoefficientWord_eq_append _ _ (by simp), List.length_ofFn, Nat.sub_self, List.replicate_zero,
    List.append_nil]
  simpa only [List.length_replicate, hq] using
    (frontierGridDigit_eq_index outer.length rankWord.length j).symm

theorem frontierMatrixProjection_eq_legacy (outer q rankWord : List Bool)
    (m : ℕ) (hq : q.length = 2 ^ outer.length) :
    ((List.range (m + 1)).map (fun i => (Cslib.BitString.lowBits outer.length
      (rankWord.length >>> (outer.length * i))).reverse)).flatten ++
      List.replicate outer.length false =
    projectionMatrixVectorProgram (wirePair outer (wirePair (List.replicate m false)
      (selectedPointVectorProgram (wirePair (wirePair outer (wirePair q rankWord))
        (List.replicate (m + 2) false))))) := by
  let flat := selectedPointVectorProgram (wirePair (wirePair outer (wirePair q rankWord))
    (List.replicate (m + 2) false))
  unfold projectionMatrixVectorProgram
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    ← List.replicate_succ']
  change _ = updatePointTailProgram (wirePair (wirePair outer (wirePair flat
    (wirePair (List.replicate outer.length false) (List.replicate (m + 1) false))))
    (List.replicate (m + 2) false))
  rw [updatePointTailProgram_eq _ _ _ _ _, updatePointRows_eq_flatten]
  conv_rhs => rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
    List.flatten_singleton]
  rw [if_pos rfl]
  congr 2
  apply List.map_congr_left
  intro i hi
  have hlt := List.mem_range.mp hi
  have he : List.replicate i false ≠ List.replicate (m + 1) false :=
    fun h => (ne_of_lt hlt) (by simpa using congrArg List.length h)
  rw [if_neg he]
  let idx : Fin (m + 2) := ⟨i, by omega⟩
  change _ = frontierFieldSlot outer.length flat idx.val
  erw [selectedPointVectorProgram_block_wire outer q rankWord (m + 2) idx]
  erw [uniformPointDigitProgram_reflect _ _ _ _ (by rw [hq]; positivity) hq.le,
    padCoefficientWord_eq_append _ _ (by simp), List.length_ofFn, Nat.sub_self, List.replicate_zero,
    List.append_nil]
  simpa only [List.length_replicate, hq] using
    frontierGridDigit_eq_index outer.length rankWord.length i

theorem matrixSelector_eq_nodeSelector (outer beta : List Bool) :
    frontierNodeQuery outer beta 0 0 0 =
      padCoefficientWord outer.length (frontierGraphModularMul outer beta [true]) := by
  simp [frontierNodeQuery, padCoefficientWord_eq_take_append]

theorem frontierMatrixQuery_eq_legacy (k : Fin 6) (outer beta q rankWord : List Bool)
    (m : ℕ) (hq : q.length = 2 ^ outer.length) (houter : 0 < outer.length) :
    frontierMatrixQuery k outer beta m rankWord.length =
      selectedMatrixQueryProgram k (wirePair outer (wirePair beta (wirePair q
        (wirePair (List.replicate m false) rankWord)))) := by
  have hp : frontierNodeQuery outer beta (m + 1) rankWord.length 0 =
      frontierNodeQuery outer beta 0 0 0 ++
        ((List.range (m + 1)).map (fun i => (Cslib.BitString.lowBits outer.length
          (rankWord.length >>> (outer.length * i))).reverse)).flatten := by
    simp [frontierNodeQuery]
  have hrep : List.replicate m false ++ [false, false] = List.replicate (m + 2) false := by
    simp only [List.replicate_add]
    rfl
  simp only [frontierMatrixQuery, selectedMatrixQueryProgram, matrixQueryProgram, matrixImageProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, hrep, List.length_replicate]
  fin_cases k <;>
    simp [hp, List.append_assoc, matrixSelector_eq_nodeSelector outer beta,
      frontierMatrixProjection_eq_legacy outer q rankWord m hq]
  all_goals first
    | simpa only [padCoefficientWord_eq_take_append] using
        frontierMatrixSuccessor_eq_legacy false outer beta q rankWord m hq
    | simpa only [padCoefficientWord_eq_take_append] using
        frontierMatrixSuccessor_eq_legacy true outer beta q rankWord m hq

/-- The `k`-th matrix query of the `AP'` verifier, on input `wirePair source unaryPointRank`. The
outer modulus, the embedding root `beta`, the outer order word and `mm` are computed
from `source`; the result is `selectedMatrixQueryProgram k` at those parameters and the point
of the given rank. -/
def sourceMatrixQueryProgram (C scale u : ℕ) (k : Fin 6)
    (z : List Bool) : List Bool :=
  let source := UniqueGames.DKKMS.wirePairPrefix z
  let pointRank := UniqueGames.DKKMS.wirePairSuffix z
  let graph := graphSourceSearchInput C scale u (UniqueGames.DKKMS.wirePair source [])
  let geometry := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairPrefix graph)
  let outer := UniqueGames.DKKMS.wirePairPrefix geometry
  let beta := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix geometry)
  let mm := UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix geometry))
  let q := orderRulerProgram
    (UniqueGames.DKKMS.wirePair outer (sourceOuterCapProgram C scale u source))
  selectedMatrixQueryProgram k
    (UniqueGames.DKKMS.wirePair outer (UniqueGames.DKKMS.wirePair beta (UniqueGames.DKKMS.wirePair q (UniqueGames.DKKMS.wirePair mm pointRank))))

theorem frontierSourceMatrixQuery_eq_legacy (C scale u : ℕ) (k : Fin 6) (source rank : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    frontierSourceMatrixQuery C scale u k source rank.length =
      sourceMatrixQueryProgram C scale u k (wirePair source rank) := by
  obtain ⟨hg, hp, _, hcap, _⟩ := frontierQuerySourceGeometry_eq_legacy C scale u source he hu hc
  unfold frontierSourceMatrixQuery sourceMatrixQueryProgram
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, hg]
  apply frontierMatrixQuery_eq_legacy _ _ _ _ _ _ _ hp
  rw [orderRulerProgram_replicate _ _ hcap, List.length_replicate]

attribute [local irreducible] graphSourceSearchInput
  selectedMatrixQueryProgram orderRulerProgram

set_option linter.style.haveILetI false in
/-- At the fields selected by the source, with `mm` and `e` given by the source parameter
formulas: there are irreducible inner and outer moduli and a root `beta` of the inner modulus
in the outer field such that, for every `AP'` instance `colorAPPrimeInstance TH tag CA _ L`
over the inner field, every point rank `c` and every row, the row-th output word decodes to the
row-th coordinate of the `k`-th matrix query (`queryPoint` at index `Sum.inr (Sum.inl k)`) at
the point of rank `c`. -/
theorem sourceMatrixQueryProgram_reflect (C scale u : ℕ) (k : Fin 6)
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
      ∃ hcard : Fintype.card (AdjoinRoot (modulus outerW)) = 2 ^ (e * u),
      ∀ {P : DeBruijnColorProblem}
        (TH : (Fin (mm + 1) → AdjoinRoot (modulus innerW)) →
          AdjoinRoot (modulus innerW))
        (tag : Fin 4 → AdjoinRoot (modulus innerW))
        (CA : ColorArithmetization P (AdjoinRoot (modulus innerW)))
        (L h : ℕ) (hs : Fin h → AdjoinRoot (modulus outerW))
        (c : Fin (Fintype.card (AdjoinRoot (modulus outerW)) ^ (mm + 2)))
        (row : Fin (mm + 3)),
        let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
          (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
          (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
        AdjoinRoot.mk (modulus outerW) (decode (frontierFieldSlot outerW.length
          (sourceMatrixQueryProgram C scale u k
            (wirePair source (List.replicate c.val true))) row.val)) =
          queryPoint (mm + 2) h
            (fun j => (AdjoinRoot.mk (modulus outerW) (decode beta)) ^ (j.val + 1)) hs
            (apPrimeQueryRhoHat iota
              (colorAPPrimeInstance TH tag CA (AdjoinRoot.root (modulus innerW)) L))
            ((selectedPointEquiv
              (quotientCoeffEquiv (modulus outerW) outerW.length (modulus_monic outerW)
                (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)))
              (by simpa [outerW] using hcard)).symm c)
            (Sum.inr (Sum.inl k)) row := by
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
  have hfinrank : Module.finrank (ZMod 2)
      (AdjoinRoot (modulus (List.ofFn outer))) = (List.ofFn outer).length := by
    rw [(AdjoinRoot.powerBasis (modulus_monic (List.ofFn outer)).ne_zero).finrank,
      AdjoinRoot.powerBasis_dim,
      Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree (List.ofFn outer))]
  have hcard : Fintype.card (AdjoinRoot (modulus (List.ofFn outer))) =
      2 ^ (e * u) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), hfinrank]
    simp
  refine ⟨inner, outer, hirr, horr, hroot, hcard, ?_⟩
  intro P TH tag CA L h hs c row
  dsimp only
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
  have hcard' : Fintype.card (AdjoinRoot (modulus outerW)) =
      2 ^ outerW.length := by
    simpa [outerW] using hcard
  have href := selectedMatrixQueryProgram_reflect k innerW outerW beta
    mm hroot TH tag CA L hcard' q hq c h hs row
  simp only [sourceMatrixQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    hgraph]
  exact href

/-- Under the same parameter equations, each matrix query consists of `mm + 3` words of width
`e * u`: one head field word and `mm + 2` point coordinates. -/
theorem sourceMatrixQueryProgram_length (C scale u : ℕ) (k : Fin 6)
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
    (sourceMatrixQueryProgram C scale u k (wirePair source rank)).length =
      (mm + 3) * (e * u) := by
  obtain ⟨inner, outer, _, _, _, _, hgraph⟩ :=
    graphSourceSearchInput_reflect C scale u source [] mm e
      hmm he hepos hupos hroute hQ hpad
  simp only [sourceMatrixQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    hgraph]
  erw [selectedMatrixQueryProgram_length]
  simp

end BinaryPolynomial
end
end PCP.HarshaSudan
