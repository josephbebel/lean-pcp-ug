import Hardness.BhangaleKhot.Sparsify.FrontierCoins

namespace Hardness.BhangaleKhot.Sparsify

open UniqueGames.DKKMS BhangaleKhot.Poly.Apps Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators

/-- Find the constraint containing the selected occurrence by counting the prefixes that end
at or before the occurrence index. -/
def frontierSelectedConstraint (w : List Bool) (r : ℕ) : ℕ :=
  ((List.range (frontierTupleSize 2 w)).countP fun c =>
    decide (unaryVectorPrefixSum (wirePairSuffix^[6] w) (c + 1) ≤ r))

theorem frontierSelectedConstraint_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {r : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => frontierSelectedConstraint (w x) (r x)) enc encUnary := by
  apply countPWithInput (range.comp ((frontierTupleSize_computableInPolyTime 2).comp hw))
  have hx := fst enc encUnary
  have hc := snd enc encUnary
  have hcm := (iterate_wirePairSuffix_computableInPolyTime 6).comp (hw.comp hx)
  exact unary_le' (unaryVectorPrefixSum_computableInPolyTime hcm (unary_add' hc (const 1)))
    (hr.comp hx)

theorem frontierSelectedConstraint_encode (T : WeightedTupleInstance) (x : ℕ) :
    frontierSelectedConstraint (weightedTupleEncoding.encode T) (x % ctot T) =
      (selC T x).val := by
  rw [selC_val]
  simp only [frontierSelectedConstraint, frontierTupleSize, weightedTupleEncoding,
    WeightedTupleInstance.encode, Function.iterate_succ_apply, Function.iterate_zero_apply,
    wirePairSuffix_wirePair, wirePairPrefix_wirePair, length_unary]
  rw [← List.Nodup.card_eq_countP
    (P := fun c => unaryVectorPrefixSum (unaryVec T.cmult) (c + 1) ≤ x % ctot T)
    (List.nodup_range : (List.range T.nC).Nodup)]
  congr 1
  ext c
  simp only [List.mem_toFinset, List.mem_range, Finset.mem_filter, Finset.mem_range]
  exact and_congr_right fun hc => by
    rw [unaryVectorPrefixSum_unaryVec T.cmult (c + 1) (by omega)]
    rfl

/-- Read the first sample slot and select the corresponding constraint. -/
def frontierSampleConstraint (P : Params) (w ρ : List Bool) (t : ℕ) : ℕ :=
  frontierSelectedConstraint w (frontierSampleResidue P 0 w ρ t (frontierConstraintTotal w))

theorem frontierSampleConstraint_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (P : Params) {w ρ : X → List Bool} {t : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits)
    (hρ : ComputableInPolyTime ρ enc encBits)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => frontierSampleConstraint P (w x) (ρ x) (t x))
      enc encUnary :=
  frontierSelectedConstraint_computableInPolyTime hw
    (frontierConstraintResidue_computableInPolyTime P hw hρ ht)

theorem frontierSampleConstraint_encode (P : Params) (T : WeightedTupleInstance)
    (ρ : List Bool) (t : Fin (nSamples P T)) :
    frontierSampleConstraint P (weightedTupleEncoding.encode T) ρ t.val =
      (selC T (coinsOf P T ρ t 0)).val := by
  rw [frontierSampleConstraint, frontierConstraintResidue_encode, frontierSelectedConstraint_encode]

end Hardness.BhangaleKhot.Sparsify
