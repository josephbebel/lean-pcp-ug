import PCP.HarshaSudan.Encoded.APPrimeGrid.Tuple
import PCP.HarshaSudan.Encoded.MIP.PointVector
import PCP.HarshaSudan.Encoded.APPrime.FrontierWeightedScan
import PCP.HarshaSudan.Encoded.BinaryField.OuterModulusSearch

/-!
# The tensor-product Lagrange factor at source-selected points

`apPrimeSelectedTensorProgram` evaluates, for the dimension `dim = mm + 2` determined by the
encoded source, the tensor-product Lagrange indicator `∏ᵢ L_{ι tᵢ}(xᵢ)` of the interpolation grid
`ι(H)^dim` at the inner grid tuple `t` and the outer point `x` with given numeric ranks.  It is in
`FP`, and `apPrimeSelectedTensorProgram_reflect` identifies its output with that product.
-/

namespace PCP.HarshaSudan
section

open BinaryPolynomial
open UniqueGames.DKKMS
open scoped BigOperators

theorem frontierGridDigit_eq_index (degree rank i : ℕ) :
    (Cslib.BitString.lowBits degree (rank >>> (degree * i))).reverse =
      List.ofFn ((boolFunIndex degree).symm
        ⟨rank / (2 ^ degree) ^ i % (2 ^ degree), Nat.mod_lt _ (by positivity)⟩) := by
  let v := rank / (2 ^ degree) ^ i % (2 ^ degree)
  have hlt : v < 2 ^ degree := Nat.mod_lt _ (by positivity)
  rw [Nat.shiftRight_eq_div_pow, pow_mul, ← Cslib.BitString.lowBits_mod_two_pow]
  exact primitiveModulusCandidate_lowBits degree ⟨v, hlt⟩

open Cslib Cslib.AffineDisperser.Li Polynomial in
theorem frontierSelectedTensor_value (outer beta : List Bool)
    (degree cap dim tupleRank pointRank : ℕ) :
    let φ := fun w => AdjoinRoot.mk (modulus outer) (decode w)
    φ (frontierSelectedTensor outer beta degree cap dim tupleRank pointRank) =
      ∏ i ∈ Finset.range dim,
        φ (frontierLagrangeBasis outer beta
          (BitString.lowBits degree (tupleRank >>> (degree * i))).reverse
          (BitString.lowBits outer.length (pointRank >>> (outer.length * i))).reverse degree cap) := by
  dsimp only [frontierSelectedTensor]
  induction dim with
  | zero => simp [decode, bit]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.prod_range_succ]
    unfold frontierGraphModularMul
    rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode, polyOfBits_polyMul,
      frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_mul]
    unfold frontierGraphModularMul at ih
    rw [ih]

/-- The tensor-product Lagrange indicator `∏ᵢ L_{ι tᵢ}(xᵢ)` over the `mm + 2` coordinates chosen
by the source, for the inner tuple `t` of rank `tupleRank` and the outer point `x` of rank
`pointRank`.  The input is
`wirePair source (wirePair (wirePair inner outer) (wirePair beta (wirePair tupleRank pointRank)))`; the source also
determines the iteration bounds for the inner and outer field sizes. -/
def apPrimeSelectedTensorProgram (C scale u : ℕ) (z : List Bool) : List Bool :=
  let source := wirePairPrefix z
  let rest := wirePairSuffix z
  let fields := wirePairPrefix rest
  let inner := wirePairPrefix fields
  let outer := wirePairSuffix fields
  let beta := wirePairPrefix (wirePairSuffix rest)
  let ranks := wirePairSuffix (wirePairSuffix rest)
  let tupleRank := wirePairPrefix ranks
  let pointRank := wirePairSuffix ranks
  let dim := sourceMMProgram C scale (sourceSizeRuler source) ++ [false, false]
  let cap := sourceCapProgram C scale source
  let innerFlat := apPrimeGridTupleProgram C scale
    (wirePair source (wirePair inner (wirePair tupleRank dim)))
  let qOuter := BinaryPolynomial.orderRulerProgram
    (UniqueGames.DKKMS.wirePair outer (sourceOuterCapProgram C scale u source))
  let outerFlat := selectedPointVectorProgram
    (wirePair (wirePair outer (wirePair qOuter pointRank)) dim)
  BinaryPolynomial.tensorFactorProgram
    (wirePair (wirePair (wirePair outer (wirePair inner beta))
      (wirePair (wirePair innerFlat outerFlat) cap)) dim)

/-- Block `i` of the outer point of rank `j` (selected with the source's outer iteration bound) is
the `i`-th base-`2^|outer|` digit of `j`, as a bit word. -/
theorem apPrimeSelectedOuterPoint_block (C scale u : ℕ)
    (source inner outer : List Bool) (dim : ℕ)
    (j : Fin ((2 ^ outer.length) ^ dim)) (i : Fin dim)
    (hdegree : outer.length = inner.length * u)
    (hroute : 2 ^ inner.length ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale) :
    frontierFieldSlot outer.length
      (selectedPointVectorProgram (wirePair
        (wirePair outer (wirePair (BinaryPolynomial.orderRulerProgram
          (UniqueGames.DKKMS.wirePair outer (sourceOuterCapProgram C scale u source)))
          (List.replicate j.val true))) (List.replicate dim false))) i.val =
      List.ofFn ((boolFunIndex outer.length).symm
        ⟨j.val / (2 ^ outer.length) ^ i.val % (2 ^ outer.length),
          Nat.mod_lt _ (pow_pos (by omega) _)⟩) := by
  have hcapInner := sourceCapProgram_covers C scale inner.length source hroute
  have hcapOuter : 2 ^ outer.length ≤
      (sourceOuterCapProgram C scale u source).length := by
    rw [hdegree, sourceOuterCapProgram_length, pow_mul]
    exact Nat.pow_le_pow_left hcapInner u
  erw [selectedPointVectorProgram_block_wire]
  have hq := BinaryPolynomial.orderRulerProgram_replicate outer
    (sourceOuterCapProgram C scale u source) hcapOuter
  erw [uniformPointDigitProgram_reflect outer
    (BinaryPolynomial.orderRulerProgram
      (UniqueGames.DKKMS.wirePair outer (sourceOuterCapProgram C scale u source)))
    (List.replicate i.val false) (List.replicate j.val true)
    (by rw [hq]; simp [pow_pos (by omega : 0 < 2) _])
    (by rw [hq]; simp)]
  simp only [hq, List.length_replicate]
  simp [padCoefficientWord]

end
end PCP.HarshaSudan

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan Polynomial UniqueGames.DKKMS
open scoped BigOperators

/-- On the binary quotient fields selected by the source, the output of
`apPrimeSelectedTensorProgram` decodes to `∏ᵢ L_{ι tᵢ}(xᵢ)`, the full tensor Lagrange indicator
at the inner tuple `t` of rank `tupleRank` and the outer point `x` of rank `pointRank`. -/
theorem apPrimeSelectedTensorProgram_reflect (C scale u : ℕ)
    (source inner outer beta : List Bool)
    [Fact (Irreducible (modulus inner))]
    [Fact (Irreducible (modulus outer))]
    [Fintype (AdjoinRoot (modulus inner))]
    [DecidableEq (AdjoinRoot (modulus outer))]
    [CharP (AdjoinRoot (modulus inner)) 2]
    [CharP (AdjoinRoot (modulus outer)) 2]
    (hcard : Fintype.card (AdjoinRoot (modulus inner)) = 2 ^ inner.length)
    (hdegree : outer.length = inner.length * u)
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta))
      (modulus inner) = 0)
    (hroute : 2 ^ inner.length ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (tupleRank : Fin ((2 ^ inner.length) ^
      ((sourceMMProgram C scale (sourceSizeRuler source)).length + 2)))
    (pointRank : Fin ((2 ^ outer.length) ^
      ((sourceMMProgram C scale (sourceSizeRuler source)).length + 2))) :
    let dim := (sourceMMProgram C scale (sourceSizeRuler source)).length + 2
    let innerBits := quotientCoeffEquiv (modulus inner) inner.length
      (modulus_monic inner)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree inner))
    let outerBits := quotientCoeffEquiv (modulus outer) outer.length
      (modulus_monic outer)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outer))
    let ι := (AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
    AdjoinRoot.mk (modulus outer)
      (decode (apPrimeSelectedTensorProgram C scale u
        (wirePair source (wirePair (wirePair inner outer)
          (wirePair beta (wirePair (List.replicate tupleRank.val true)
            (List.replicate pointRank.val true))))))) =
      ∏ i : Fin dim,
        Polynomial.eval ((coefficientPointEquiv outerBits).symm pointRank i)
          (Lagrange.basis (gridOf ι) id
            (ι ((coefficientPointEquiv innerBits).symm tupleRank i))) := by
  let dim := (sourceMMProgram C scale (sourceSizeRuler source)).length + 2
  let dimWord := sourceMMProgram C scale (sourceSizeRuler source) ++ [false, false]
  let cap := sourceCapProgram C scale source
  let innerFlat := apPrimeGridTupleProgram C scale
    (wirePair source (wirePair inner (wirePair (List.replicate tupleRank.val true) dimWord)))
  let qOuter := orderRulerProgram
    (UniqueGames.DKKMS.wirePair outer (sourceOuterCapProgram C scale u source))
  let outerFlat := selectedPointVectorProgram
    (wirePair (wirePair outer (wirePair qOuter (List.replicate pointRank.val true))) dimWord)
  let innerBits := quotientCoeffEquiv (modulus inner) inner.length
    (modulus_monic inner)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree inner))
  let outerBits := quotientCoeffEquiv (modulus outer) outer.length
    (modulus_monic outer)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outer))
  let ι := (AdjoinRoot.liftAlgHom (modulus inner)
    (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
    (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
  have hcap := sourceCapProgram_covers C scale inner.length source hroute
  have hdim : dimWord.length = dim := by simp [dimWord, dim]
  have href := tensorFactorProgram_reflect inner outer beta innerFlat outerFlat cap
    dim hcard hroot hcap
  dsimp only at href
  rw [tensorFactorProgram_eq, List.length_replicate] at href
  change AdjoinRoot.mk (modulus outer)
    (decode (tensorFactorProduct
      (wirePair (wirePair outer (wirePair inner beta))
        (wirePair (wirePair innerFlat outerFlat) cap)) dim)) = _ at href
  change AdjoinRoot.mk (modulus outer)
    (decode (apPrimeSelectedTensorProgram C scale u
      (wirePair source (wirePair (wirePair inner outer)
        (wirePair beta (wirePair (List.replicate tupleRank.val true)
          (List.replicate pointRank.val true))))))) =
    ∏ i : Fin dim,
      Polynomial.eval ((coefficientPointEquiv outerBits).symm pointRank i)
        (Lagrange.basis (gridOf ι) id
          (ι ((coefficientPointEquiv innerBits).symm tupleRank i)))
  simp only [apPrimeSelectedTensorProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [tensorFactorProgram_eq, hdim, href]
  have hinnerFlatEq : innerFlat = apPrimeGridTupleProgram C scale
      (wirePair source (wirePair inner
        (wirePair (List.replicate tupleRank.val true) (List.replicate dim false)))) := by
    simp only [innerFlat, apPrimeGridTupleProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    erw [selectedPointVectorProgram_eq, selectedPointVectorProgram_eq, hdim]
    simp
  have houterFlatEq : outerFlat = selectedPointVectorProgram
      (wirePair (wirePair outer (wirePair qOuter (List.replicate pointRank.val true)))
        (List.replicate dim false)) := by
    simp only [outerFlat]
    erw [selectedPointVectorProgram_eq, selectedPointVectorProgram_eq, hdim]
    simp
  apply Finset.prod_congr rfl
  intro i hi
  have hinnerRow := apPrimeGridTupleProgram_coefficientPoint C scale
    source inner dim innerBits tupleRank i hroute
  rw [← hinnerFlatEq] at hinnerRow
  have houterRow := apPrimeSelectedOuterPoint_block C scale u
    source inner outer dim pointRank i hdegree hroute
  rw [← houterFlatEq] at houterRow
  have houterCoeff : List.ofFn ((boolFunIndex outer.length).symm
      ⟨pointRank.val / (2 ^ outer.length) ^ i.val % (2 ^ outer.length),
        Nat.mod_lt _ (pow_pos (by omega) _)⟩) =
      List.ofFn (outerBits.symm
        ((coefficientPointEquiv outerBits).symm pointRank i)) := by
    rw [coefficientPointEquiv_symm_coordinate]
    congr 1
    apply (boolFunIndex outer.length).injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    rfl
  rw [houterCoeff] at houterRow
  have hslotInner : tapeFieldSlotProgram
      (wirePair (List.replicate inner.length false)
        (wirePair (List.replicate i.val false) innerFlat)) =
      frontierFieldSlot inner.length innerFlat i.val := by
    simp only [tapeFieldSlotProgram_eq_wire, frontierFieldSlot, wirePairPrefix_wirePair,
      wirePairSuffix_wirePair, List.length_replicate, Nat.mul_comm]
  have hslotOuter : tapeFieldSlotProgram
      (wirePair (List.replicate outer.length false)
        (wirePair (List.replicate i.val false) outerFlat)) =
      frontierFieldSlot outer.length outerFlat i.val := by
    simp only [tapeFieldSlotProgram_eq_wire, frontierFieldSlot, wirePairPrefix_wirePair,
      wirePairSuffix_wirePair, List.length_replicate, Nat.mul_comm]
  rw [hslotInner, hslotOuter]
  rw [hinnerRow, houterRow]
  have hinnerVal : AdjoinRoot.mk (modulus inner)
      (decode (List.ofFn (innerBits.symm
        ((coefficientPointEquiv innerBits).symm tupleRank i)))) =
      (coefficientPointEquiv innerBits).symm tupleRank i := by
    change innerBits (innerBits.symm _) = _
    exact Equiv.apply_symm_apply _ _
  have houterVal : AdjoinRoot.mk (modulus outer)
      (decode (List.ofFn (outerBits.symm
        ((coefficientPointEquiv outerBits).symm pointRank i)))) =
      (coefficientPointEquiv outerBits).symm pointRank i := by
    change outerBits (outerBits.symm _) = _
    exact Equiv.apply_symm_apply _ _
  rw [hinnerVal, houterVal]

theorem frontierSelectedTensor_reflect (inner outer beta cap : List Bool) (dim : ℕ)
    [Fact (Irreducible (modulus inner))] [Fact (Irreducible (modulus outer))]
    [Fintype (AdjoinRoot (modulus inner))] [DecidableEq (AdjoinRoot (modulus outer))]
    [CharP (AdjoinRoot (modulus inner)) 2] [CharP (AdjoinRoot (modulus outer)) 2]
    (hcard : Fintype.card (AdjoinRoot (modulus inner)) = 2 ^ inner.length)
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (hc : 2 ^ inner.length ≤ cap.length)
    (j : Fin ((2 ^ inner.length) ^ dim)) (k : Fin ((2 ^ outer.length) ^ dim)) :
    let ι := (AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
    let coeff := fun w => quotientCoeffEquiv (modulus w) w.length (modulus_monic w)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree w))
    AdjoinRoot.mk (modulus outer)
      (decode (frontierSelectedTensor outer beta inner.length cap.length dim j.val k.val)) =
      ∏ i : Fin dim, Polynomial.eval ((coefficientPointEquiv (coeff outer)).symm k i)
        (Lagrange.basis (gridOf ι) id
          (ι ((coefficientPointEquiv (coeff inner)).symm j i))) := by
  dsimp only
  refine (frontierSelectedTensor_value outer beta inner.length cap.length dim j.val k.val).trans ?_
  rw [← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  let h := (Cslib.BitString.lowBits inner.length (j.val >>> (inner.length * i.val))).reverse
  let x := (Cslib.BitString.lowBits outer.length (k.val >>> (outer.length * i.val))).reverse
  have heval := (frontierLagrangeBasis_value outer beta h x inner.length cap.length hc).trans
    (lagrangeBasisProgram_value inner outer beta h x cap hc).symm
  change AdjoinRoot.mk (modulus outer)
    (decode (frontierLagrangeBasis outer beta h x inner.length cap.length)) = _
  rw [heval, lagrangeBasisProgram_reflect inner outer beta h x cap hcard hroot hc]
  have hcoord (w : List Bool) (rank : Fin ((2 ^ w.length) ^ dim)) :
      AdjoinRoot.mk (modulus w) (decode
        (Cslib.BitString.lowBits w.length (rank.val >>> (w.length * i.val))).reverse) =
        (coefficientPointEquiv (quotientCoeffEquiv (modulus w) w.length (modulus_monic w)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree w)))).symm rank i := by
    rw [frontierGridDigit_eq_index, coefficientPointEquiv_symm_coordinate]
    rfl
  rw [show AdjoinRoot.mk (modulus outer) (decode x) = _ from hcoord outer k,
    show AdjoinRoot.mk (modulus inner) (decode h) = _ from hcoord inner j]

end BinaryPolynomial
end
end PCP.HarshaSudan
