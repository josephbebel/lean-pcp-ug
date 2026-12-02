import PCP.HarshaSudan.Encoded.APPrime.SelectedTensor
import PCP.HarshaSudan.Encoded.MIP.PointVector
import PCP.HarshaSudan.Encoded.APPrime.FrontierTuple
import PCP.HarshaSudan.Encoded.APPrimeGrid.Value
import PCP.HarshaSudan.Encoded.Graph.SourceSearch

/-!
# Embedding an inner-field grid tuple into the outer field

`apPrimeEmbeddedTupleProgram` computes the query tuple of the `AP'` graph query. It reads the grid
tuple selected by the source (`mm + 1` elements of the inner field `AdjoinRoot (modulus inner)`),
maps each into the outer field `AdjoinRoot (modulus outer)` by evaluation at the embedding root
`beta`, and writes the results as consecutive fixed-width outer coefficient words. The reflection
lemmas identify each word with the image under the field embedding `AdjoinRoot.liftAlgHom`.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan Polynomial UniqueGames.DKKMS

/-- The `n`-th inner word of `innerFlat`, evaluated at `beta` modulo `modulus outer` and padded to
the outer width: the outer coefficient word of inner tuple coordinate `n`. -/
def embeddedTupleRow (control : List Bool) (n : ℕ) : List Bool :=
  let outer := wirePairPrefix control
  let inner := wirePairPrefix (wirePairSuffix control)
  let beta := wirePairPrefix (wirePairSuffix (wirePairSuffix control))
  let innerFlat := wirePairSuffix (wirePairSuffix (wirePairSuffix control))
  let h := frontierFieldSlot inner.length innerFlat n
  padCoefficientWord outer.length (frontierEval outer beta h)

/-- The concatenation of the rows `embeddedTupleRow control i` for `i = 0, …, n - 1`. -/
def embeddedTupleRows (control : List Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => embeddedTupleRows control n ++ embeddedTupleRow control n

theorem embeddedTupleRows_length (control : List Bool) (n : ℕ) :
    (embeddedTupleRows control n).length = n * (wirePairPrefix control).length := by
  induction n with
  | zero => simp [embeddedTupleRows]
  | succ n ih => simp [embeddedTupleRows, embeddedTupleRow, ih, Nat.add_mul]

/-- Concatenate the embedded rows on input `wirePair control unaryCoordinateCount`. -/
def embeddedTupleFold (z : List Bool) : List Bool :=
  embeddedTupleRows (wirePairPrefix z) (wirePairSuffix z).length

theorem embeddedTupleFold_eq (control fuel : List Bool) :
    embeddedTupleFold (wirePair control fuel) = embeddedTupleRows control fuel.length := by
  simp only [embeddedTupleFold, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

theorem embeddedTupleRows_eq_flatten (control : List Bool) (n : ℕ) :
    embeddedTupleRows control n =
      ((List.range n).map (embeddedTupleRow control)).flatten := by
  induction n with
  | zero => simp [embeddedTupleRows]
  | succ n ih => simp [embeddedTupleRows, List.range_succ, ih]

/-- The fold's `i`-th word is the evaluation at `beta`, modulo `modulus outer`, of the `i`-th inner
word, padded to the outer width. -/
theorem embeddedTupleFold_block (outer inner beta innerFlat : List Bool)
    (m : ℕ) (i : Fin m) :
    frontierFieldSlot outer.length (embeddedTupleFold
      (wirePair (wirePair outer (wirePair inner (wirePair beta innerFlat)))
        (List.replicate m false))) i.val =
      padCoefficientWord outer.length (frontierEval outer beta
        (frontierFieldSlot inner.length innerFlat i.val)) := by
  rw [embeddedTupleFold_eq, embeddedTupleRows_eq_flatten]
  simp only [List.length_replicate]
  let control := wirePair outer (wirePair inner (wirePair beta innerFlat))
  let bs := (List.range m).map (embeddedTupleRow control)
  have hwidth : ∀ w ∈ bs, w.length = outer.length := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨n, _, rfl⟩
    simp only [embeddedTupleRow, control, wirePairPrefix_wirePair, padCoefficientWord_length]
  have hi : i.val < bs.length := by simp [bs]
  have hblock := take_drop_flatten_of_length outer.length bs hwidth i.val hi
  simp only [bs, List.getElem_map, List.getElem_range] at hblock
  rw [frontierFieldSlot, Nat.mul_comm outer.length i.val, hblock]
  simp only [embeddedTupleRow, control, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

/-- When `beta` is a root of `modulus inner` in the outer field, the fold's `i`-th outer word is the
image of the `i`-th inner word under the embedding `AdjoinRoot (modulus inner) → AdjoinRoot
(modulus outer)` that sends the root to `beta`. -/
theorem embeddedTupleFold_reflect (outer inner beta innerFlat : List Bool)
    (m : ℕ) (i : Fin m)
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0) :
    AdjoinRoot.mk (modulus outer)
      (decode (frontierFieldSlot outer.length (embeddedTupleFold
        (wirePair (wirePair outer (wirePair inner (wirePair beta innerFlat)))
          (List.replicate m false))) i.val)) =
      (AdjoinRoot.liftAlgHom (modulus inner)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
        (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
        (AdjoinRoot.mk (modulus inner)
          (decode (frontierFieldSlot inner.length innerFlat i.val))) := by
  rw [embeddedTupleFold_block,
    decode_padCoefficientWord outer.length _ (frontierEval_length_le outer beta _)]
  exact frontierEval_lift inner outer beta _ hroot

/-- For the grid tuple of rank `j`, the `i`-th outer word is the image under the embedding of the
inner-field element whose coefficient bits are the `i`-th base-`2^e` digit of `j`, where
`e = inner.length`. The tuple has `mm + 2` coordinates; the last one is part of the rank `j` but is
not among the `mm + 1` words passed to `TH : H^(mm+1) → H`. -/
theorem embeddedTupleFold_grid_reflect (C scale : ℕ)
    (source inner outer beta : List Bool) (mm : ℕ)
    (j : Fin ((2 ^ inner.length) ^ (mm + 2))) (i : Fin (mm + 1))
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (hroute : 2 ^ inner.length ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale) :
    let innerFlat := apPrimeGridTupleProgram C scale
      (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair inner (UniqueGames.DKKMS.wirePair (List.replicate j.val true)
        (List.replicate (mm + 2) false))))
    AdjoinRoot.mk (modulus outer)
      (decode (frontierFieldSlot outer.length (embeddedTupleFold
        (wirePair (wirePair outer (wirePair inner (wirePair beta innerFlat)))
          (List.replicate (mm + 1) false))) i.val)) =
      (AdjoinRoot.liftAlgHom (modulus inner)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
        (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
        (AdjoinRoot.mk (modulus inner)
          (decode (List.ofFn ((boolFunIndex inner.length).symm
            ⟨j.val / (2 ^ inner.length) ^ i.val % (2 ^ inner.length),
              Nat.mod_lt _ (pow_pos (by omega) _)⟩)))) := by
  let innerFlat := apPrimeGridTupleProgram C scale
    (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair inner (UniqueGames.DKKMS.wirePair (List.replicate j.val true)
      (List.replicate (mm + 2) false))))
  change AdjoinRoot.mk (modulus outer)
    (decode (frontierFieldSlot outer.length (embeddedTupleFold
      (wirePair (wirePair outer (wirePair inner (wirePair beta innerFlat)))
        (List.replicate (mm + 1) false))) i.val)) = _
  rw [embeddedTupleFold_reflect outer inner beta innerFlat (mm + 1) i hroot]
  have hrow := apPrimeGridTupleProgram_block C scale source inner
    (mm + 2) j i.castSucc hroute
  change frontierFieldSlot inner.length innerFlat i.val = _ at hrow
  rw [hrow]
  simp only [Fin.val_castSucc]

/-- The query tuple is the first `mm + 1` coordinates of a point of the coefficient-point
enumeration `coefficientPointEquiv`: the `i`-th outer word is the image under the embedding of
coordinate `i` of the `j`-th point. -/
theorem embeddedTupleFold_grid_coefficientPoint_reflect (C scale : ℕ)
    (source inner outer beta : List Bool) (mm : ℕ)
    (j : Fin ((2 ^ inner.length) ^ (mm + 2))) (i : Fin (mm + 1))
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (hroute : 2 ^ inner.length ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale) :
    let fieldBits := quotientCoeffEquiv (modulus inner) inner.length
      (modulus_monic inner)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree inner))
    let innerFlat := apPrimeGridTupleProgram C scale
      (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair inner (UniqueGames.DKKMS.wirePair (List.replicate j.val true)
        (List.replicate (mm + 2) false))))
    AdjoinRoot.mk (modulus outer)
      (decode (frontierFieldSlot outer.length (embeddedTupleFold
        (wirePair (wirePair outer (wirePair inner (wirePair beta innerFlat)))
          (List.replicate (mm + 1) false))) i.val)) =
      (AdjoinRoot.liftAlgHom (modulus inner)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
        (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
        ((coefficientPointEquiv fieldBits).symm j i.castSucc) := by
  let fieldBits := quotientCoeffEquiv (modulus inner) inner.length
    (modulus_monic inner)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree inner))
  let innerFlat := apPrimeGridTupleProgram C scale
    (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair inner (UniqueGames.DKKMS.wirePair (List.replicate j.val true)
      (List.replicate (mm + 2) false))))
  have hvalue := embeddedTupleFold_grid_reflect C scale source inner outer beta
    mm j i hroot hroute
  change AdjoinRoot.mk (modulus outer)
    (decode (frontierFieldSlot outer.length (embeddedTupleFold
      (wirePair (wirePair outer (wirePair inner (wirePair beta innerFlat)))
        (List.replicate (mm + 1) false))) i.val)) = _ at hvalue
  change AdjoinRoot.mk (modulus outer)
    (decode (frontierFieldSlot outer.length (embeddedTupleFold
      (wirePair (wirePair outer (wirePair inner (wirePair beta innerFlat)))
        (List.replicate (mm + 1) false))) i.val)) = _
  rw [hvalue]
  have hrow : List.ofFn ((boolFunIndex inner.length).symm
      ⟨j.val / (2 ^ inner.length) ^ i.val % (2 ^ inner.length),
        Nat.mod_lt _ (pow_pos (by omega) _)⟩) =
      List.ofFn (fieldBits.symm
        ((coefficientPointEquiv fieldBits).symm j i.castSucc)) := by
    rw [coefficientPointEquiv_symm_coordinate]
    congr 1
    apply (boolFunIndex inner.length).injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    rfl
  rw [hrow]
  have hinnerVal : AdjoinRoot.mk (modulus inner)
      (decode (List.ofFn (fieldBits.symm
        ((coefficientPointEquiv fieldBits).symm j i.castSucc)))) =
      (coefficientPointEquiv fieldBits).symm j i.castSucc := by
    change fieldBits (fieldBits.symm _) = _
    exact Equiv.apply_symm_apply _ _
  rw [hinnerVal]

end BinaryPolynomial
end
end PCP.HarshaSudan

namespace PCP.HarshaSudan
section

open BinaryPolynomial Polynomial
open UniqueGames.DKKMS

theorem frontierEmbeddedGridTuple_eq_fold (C scale : ℕ)
    (source inner outer beta : List Bool) (m rank : ℕ)
    (hc : 2 ^ inner.length ≤ (sourceCapProgram C scale source).length) :
    let flat := apPrimeGridTupleProgram C scale
      (wirePair source
        (wirePair inner (wirePair (List.replicate rank true) (List.replicate (m + 2) false))))
    frontierEmbeddedGridTuple outer beta inner.length m rank =
      embeddedTupleFold (wirePair (wirePair outer (wirePair inner (wirePair beta flat)))
        (List.replicate (m + 1) false)) := by
  let flat := apPrimeGridTupleProgram C scale
    (wirePair source
      (wirePair inner (wirePair (List.replicate rank true) (List.replicate (m + 2) false))))
  have hrow (i : ℕ) (hi : i < m + 2) :
      frontierFieldSlot inner.length flat i =
        (Cslib.BitString.lowBits inner.length (rank >>> (inner.length * i))).reverse := by
    let q := List.replicate (2 ^ inner.length) false
    let index := List.replicate rank true
    have hd := selectedPointVectorProgram_block_wire inner q index (m + 2) ⟨i, hi⟩
    have hflat : flat = selectedPointVectorProgram
        (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.wirePair inner
          (UniqueGames.DKKMS.wirePair q index)) (List.replicate (m + 2) false)) := by
      simp only [flat, apPrimeGridTupleProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
        orderRulerProgram_replicate inner (sourceCapProgram C scale source) hc, q, index]
    rw [hflat, hd]
    let d := rank / (2 ^ inner.length) ^ i % 2 ^ inner.length
    simp only [uniformPointDigitProgram_wirePair, q, index,
      List.length_replicate]
    change padCoefficientWord inner.length (Cslib.BitString.lowBits inner.length d).reverse = _
    rw [padCoefficientWord_eq_append _ _ (by simp)]
    simp only [List.length_reverse, Cslib.BitString.length_lowBits, Nat.sub_self,
      List.replicate_zero, List.append_nil]
    dsimp only [d]
    rw [Cslib.BitString.lowBits_mod_two_pow, Nat.shiftRight_eq_div_pow, pow_mul]
  change _ = embeddedTupleFold (wirePair (wirePair outer (wirePair inner (wirePair beta flat)))
    (List.replicate (m + 1) false))
  rw [embeddedTupleFold_eq, embeddedTupleRows_eq_flatten]
  simp only [frontierEmbeddedGridTuple, List.flatMap_def, List.length_replicate]
  congr 1
  apply List.map_congr_left
  intro i hi
  have h := hrow i (by simp only [List.mem_range] at hi; omega)
  simp only [embeddedTupleRow, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  change _ = padCoefficientWord outer.length (frontierEval outer beta (frontierFieldSlot inner.length flat i))
  rw [h, padCoefficientWord_eq_append _ _ (frontierEval_length_le _ _ _)]

/-- The `AP'` graph-query tuple program, on input `pair source unaryTupleRank`. The source
determines both quotient moduli `inner` and `outer`, the embedding root `beta`, and `mm`. The
output is `mm + 1` consecutive outer coefficient words, the query layout that
`graphSourceSearchProgram` reads. -/
def apPrimeEmbeddedTupleProgram (C scale u : ℕ) (z : List Bool) : List Bool :=
  let source := wirePairPrefix z
  let tupleRank := wirePairSuffix z
  let graph := graphSourceSearchInput C scale u (wirePair source [])
  let geometry := wirePairPrefix (wirePairPrefix graph)
  let outer := wirePairPrefix geometry
  let beta := wirePairPrefix (wirePairSuffix geometry)
  let inner := wirePairPrefix (wirePairSuffix (wirePairSuffix geometry))
  let mm := wirePairSuffix (wirePairSuffix (wirePairSuffix geometry))
  let dim := mm ++ [false, false]
  let count := List.replicate (mm.length + 1) false
  let innerFlat := apPrimeGridTupleProgram C scale
    (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair inner (UniqueGames.DKKMS.wirePair tupleRank dim)))
  embeddedTupleFold
    (wirePair (wirePair outer (wirePair inner (wirePair beta innerFlat))) count)

/-- Every graph-query row is the evaluation at `beta`, modulo `modulus outer`, of the corresponding
inner-grid coefficient word, padded to the outer width. -/
theorem apPrimeEmbeddedTupleProgram_block (C scale u : ℕ)
    (source tupleRank : List Bool)
    (i : Fin ((wirePairSuffix (wirePairSuffix (wirePairSuffix
      (wirePairPrefix (wirePairPrefix (graphSourceSearchInput C scale u
        (wirePair source []))))))).length + 1)) :
    let graph := graphSourceSearchInput C scale u (wirePair source [])
    let geometry := wirePairPrefix (wirePairPrefix graph)
    let outer := wirePairPrefix geometry
    let beta := wirePairPrefix (wirePairSuffix geometry)
    let inner := wirePairPrefix (wirePairSuffix (wirePairSuffix geometry))
    let mm := wirePairSuffix (wirePairSuffix (wirePairSuffix geometry))
    let innerFlat := apPrimeGridTupleProgram C scale
      (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair inner (UniqueGames.DKKMS.wirePair tupleRank (mm ++ [false, false]))))
    frontierFieldSlot outer.length (apPrimeEmbeddedTupleProgram C scale u
      (wirePair source tupleRank)) i.val =
      padCoefficientWord outer.length (BinaryPolynomial.frontierEval outer beta
        (frontierFieldSlot inner.length innerFlat i.val)) := by
  dsimp only
  simp only [apPrimeEmbeddedTupleProgram, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair]
  exact BinaryPolynomial.embeddedTupleFold_block _ _ _ _ _ i

/-- The graph query contains exactly `mm+1` outer field slots, with no
separator bits inside the flattened tuple. -/
theorem apPrimeEmbeddedTupleProgram_length (C scale u : ℕ)
    (source tupleRank : List Bool) :
    let graph := graphSourceSearchInput C scale u (wirePair source [])
    let geometry := wirePairPrefix (wirePairPrefix graph)
    let outer := wirePairPrefix geometry
    let mm := wirePairSuffix (wirePairSuffix (wirePairSuffix geometry))
    (apPrimeEmbeddedTupleProgram C scale u
      (wirePair source tupleRank)).length = (mm.length + 1) * outer.length := by
  dsimp only
  simp only [apPrimeEmbeddedTupleProgram, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair]
  rw [BinaryPolynomial.embeddedTupleFold_eq,
    BinaryPolynomial.embeddedTupleRows_length, List.length_replicate]
  simp only [wirePairPrefix_wirePair]

end
end PCP.HarshaSudan
