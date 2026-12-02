import PCP.HarshaSudan.Encoded.APPrime.TensorFactor
import PCP.HarshaSudan.Encoded.ThreeSATSourceCap
import PCP.HarshaSudan.Encoded.MIP.PointVector

/-!
# Inner-field grid tuples by numeric rank

`apPrimeGridTupleProgram` maps a numeric tuple rank `j` to the tuple of the inner grid `H^dim`
whose `i`-th coordinate has the `i`-th base-`2^e` digit of `j` as its coefficient word
(`apPrimeGridTupleProgram_block`); `apPrimeGridTupleProgram_coefficientPoint` identifies this with
the bijection `coefficientPointEquiv` used by `gridExtend`.
-/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS (wirePair wirePairPrefix wirePairSuffix
  wirePairPrefix_wirePair wirePairSuffix_wirePair)

/-- The grid tuple of rank `unaryIndex`, as a flat list of `dim` coefficient words, in the
coordinate order of `gridExtend`.  The input is `wirePair source (wirePair inner (wirePair unaryIndex
unaryDim))`; the field size `2^|inner|` is computed with the source-derived cap
`sourceCapProgram`. -/
def apPrimeGridTupleProgram (C scale : ℕ) (z : List Bool) : List Bool :=
  let source := wirePairPrefix z
  let inner := wirePairPrefix (wirePairSuffix z)
  let index := wirePairPrefix (wirePairSuffix (wirePairSuffix z))
  let dim := wirePairSuffix (wirePairSuffix (wirePairSuffix z))
  let cap := sourceCapProgram C scale source
  let q := BinaryPolynomial.orderRulerProgram (UniqueGames.DKKMS.wirePair inner cap)
  selectedPointVectorProgram
    (UniqueGames.DKKMS.wirePair
      (UniqueGames.DKKMS.wirePair inner (UniqueGames.DKKMS.wirePair q index)) dim)

theorem apPrimeGridTupleProgram_length (C scale : ℕ)
    (source inner index : List Bool) (dim : ℕ) :
    (apPrimeGridTupleProgram C scale
      (wirePair source (wirePair inner
        (wirePair index (List.replicate dim false))))).length =
      dim * inner.length := by
  simp only [apPrimeGridTupleProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  exact selectedPointVectorProgram_length_wire inner _ index dim

/-- Block `i` of the tuple of rank `j` is the coefficient word of the `i`-th base-`2^|inner|` digit
of `j`.  The hypothesis `hroute` is Lemma 4's bound on the inner field size, which makes the
source-derived cap large enough. -/
theorem apPrimeGridTupleProgram_block (C scale : ℕ)
    (source inner : List Bool) (dim : ℕ)
    (j : Fin ((2 ^ inner.length) ^ dim)) (i : Fin dim)
    (hroute : 2 ^ inner.length ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale) :
    BinaryPolynomial.frontierFieldSlot inner.length (apPrimeGridTupleProgram C scale
      (wirePair source (wirePair inner
        (wirePair (List.replicate j.val true) (List.replicate dim false))))) i.val =
      List.ofFn ((boolFunIndex inner.length).symm
        ⟨j.val / (2 ^ inner.length) ^ i.val % (2 ^ inner.length),
          Nat.mod_lt _ (pow_pos (by omega) _)⟩) := by
  have hcap := sourceCapProgram_covers C scale inner.length source hroute
  simp only [apPrimeGridTupleProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [selectedPointVectorProgram_block_wire]
  have hq := BinaryPolynomial.orderRulerProgram_replicate inner
    (sourceCapProgram C scale source) hcap
  erw [uniformPointDigitProgram_reflect inner
    (BinaryPolynomial.orderRulerProgram
      (UniqueGames.DKKMS.wirePair inner (sourceCapProgram C scale source)))
    (List.replicate i.val false) (List.replicate j.val true)
    (by rw [hq]; simp [pow_pos (by omega : 0 < 2) _])
    (by rw [hq]; simp)]
  simp only [hq, List.length_replicate]
  simp [BinaryPolynomial.padCoefficientWord]

/-- Block `i` of the tuple of rank `j` is the coefficient word of coordinate `i` of the point
`(coefficientPointEquiv fieldBits).symm j`, for any bijection `fieldBits` between `|inner|`-bit
words and the field. -/
theorem apPrimeGridTupleProgram_coefficientPoint {F : Type*}
    (C scale : ℕ) (source inner : List Bool) (dim : ℕ)
    (fieldBits : (Fin inner.length → Bool) ≃ F)
    (j : Fin ((2 ^ inner.length) ^ dim)) (i : Fin dim)
    (hroute : 2 ^ inner.length ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale) :
    BinaryPolynomial.frontierFieldSlot inner.length (apPrimeGridTupleProgram C scale
      (wirePair source (wirePair inner
        (wirePair (List.replicate j.val true) (List.replicate dim false))))) i.val =
      List.ofFn (fieldBits.symm
        ((coefficientPointEquiv fieldBits).symm j i)) := by
  rw [apPrimeGridTupleProgram_block C scale source inner dim j i hroute]
  rw [coefficientPointEquiv_symm_coordinate]
  congr 1
  apply (boolFunIndex inner.length).injective
  apply Fin.ext
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rfl

end
end PCP.HarshaSudan
