import Hardness.BhangaleKhot.Sparsify.Map
import UniqueGames.DKKMS.Weighted.UnaryVectorReader

namespace Hardness.BhangaleKhot.Sparsify

open UniqueGames.DKKMS BhangaleKhot.Poly.Apps Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators

/-- Read a unary size in a fixed numbered field of the weighted-tuple encoding. -/
def frontierTupleSize (i : ℕ) (w : List Bool) : ℕ :=
  (wirePairPrefix (wirePairSuffix^[i] w)).length

theorem frontierTupleSize_computableInPolyTime (i : ℕ) :
    ComputableInPolyTime (frontierTupleSize i) encBits encUnary :=
  Decoder.unary.computableInPolyTime.comp
    (wirePairPrefix_computableInPolyTime.comp (iterate_wirePairSuffix_computableInPolyTime i))

/-- Recover the number of copies from the vertex count and vertex multiplicities. -/
def frontierCopies (P : Params) (w : List Bool) : ℕ :=
  let nV := frontierTupleSize 0 w
  P.R * nV * multiplicitySum nV (wirePairPrefix (wirePairSuffix w)) + nV

theorem frontierCopies_computableInPolyTime (P : Params) :
    ComputableInPolyTime (frontierCopies P) encBits encUnary :=
  let hn := frontierTupleSize_computableInPolyTime 0
  let hvm := wirePairPrefix_computableInPolyTime.comp wirePairSuffix_computableInPolyTime
  unary_add' (unary_mul' (unary_mul' (const P.R) hn)
    (multiplicitySum_computableInPolyTime hn hvm)) hn

theorem frontierCopies_encode (P : Params) (T : WeightedTupleInstance) :
    frontierCopies P (weightedTupleEncoding.encode T) = nCopies P T := by
  simp [frontierCopies, frontierTupleSize, weightedTupleEncoding, WeightedTupleInstance.encode,
    multiplicitySum_unaryVec, nCopies, copies, blowK, Finset.sum_add_distrib, Finset.mul_sum]

/-- Recover the total constraint multiplicity from the final field. -/
def frontierConstraintTotal (w : List Bool) : ℕ :=
  multiplicitySum (frontierTupleSize 2 w) (wirePairSuffix^[6] w)

theorem frontierConstraintTotal_computableInPolyTime :
    ComputableInPolyTime frontierConstraintTotal encBits encUnary :=
  multiplicitySum_computableInPolyTime (frontierTupleSize_computableInPolyTime 2)
    (iterate_wirePairSuffix_computableInPolyTime 6)

theorem frontierConstraintTotal_encode (T : WeightedTupleInstance) :
    frontierConstraintTotal (weightedTupleEncoding.encode T) = ctot T := by
  simp [frontierConstraintTotal, frontierTupleSize, weightedTupleEncoding,
    WeightedTupleInstance.encode, Function.iterate_succ_apply, multiplicitySum_unaryVec, ctot]

/-- The width of each of the three binary numbers used for one sample. -/
def frontierCoinWidth (P : Params) (w : List Bool) : ℕ :=
  frontierConstraintTotal w + frontierCopies P w + 7

theorem frontierCoinWidth_computableInPolyTime (P : Params) :
    ComputableInPolyTime (frontierCoinWidth P) encBits encUnary :=
  unary_add' (unary_add' frontierConstraintTotal_computableInPolyTime
    (frontierCopies_computableInPolyTime P)) (const 7)

theorem frontierCoinWidth_encode (P : Params) (T : WeightedTupleInstance) :
    frontierCoinWidth P (weightedTupleEncoding.encode T) = bitsPer P T := by
  simp only [frontierCoinWidth, frontierConstraintTotal_encode, frontierCopies_encode, bitsPer]

/-- Count the sampled coin bits from the unary size and multiplicity fields of an encoded
weighted tuple. -/
def frontierCoinBudget (P : Params) (w : List Bool) : ℕ :=
  P.dRate * frontierCopies P w * 3 * frontierCoinWidth P w

theorem frontierCoinBudget_computableInPolyTime (P : Params) :
    ComputableInPolyTime (frontierCoinBudget P) encBits encUnary :=
  unary_mul' (unary_mul' (unary_mul' (const P.dRate)
    (frontierCopies_computableInPolyTime P)) (const 3))
    (frontierCoinWidth_computableInPolyTime P)

theorem frontierCoinBudget_encode (P : Params) (T : WeightedTupleInstance) :
    frontierCoinBudget P (weightedTupleEncoding.encode T) = nCoins P T := by
  simp only [frontierCoinBudget, frontierCopies_encode, frontierCoinWidth_encode, nCoins, nSamples]

theorem nCoins_computableInPolyTime (P : Params) :
    ComputableInPolyTime (nCoins P) weightedTupleEncoding.embedding encUnary :=
  ((frontierCoinBudget_computableInPolyTime P).comp
    ((ComputableInPolyTime.id' (encIn := weightedTupleEncoding.embedding)).of_enc_eq
      (g := weightedTupleEncoding.encode) fun _ => rfl)).of_enc_eq
    fun T => congrArg encUnary (frontierCoinBudget_encode P T).symm

end Hardness.BhangaleKhot.Sparsify
