import UniqueGames.DKKMS.Weighted.UnaryVectorReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

namespace Hardness.BhangaleKhot.Poly.Apps.AKS

open UniqueGames.DKKMS Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators

/-- A fixed field of the weighted game wire word. -/
def weightedWireField (i : ℕ) (w : List Bool) : List Bool :=
  wirePairPrefix (wirePairSuffix^[i] w)

theorem weightedWireField_computableInPolyTime (i : ℕ) :
    ComputableInPolyTime (weightedWireField i) encBits encBits :=
  wirePairPrefix_computableInPolyTime.comp (iterate_wirePairSuffix_computableInPolyTime i)

theorem weightedWireField_nE (Q : MultWeightedGame) :
    weightedWireField 4 Q.encode = unary Q.nE := by
  simp [weightedWireField, MultWeightedGame.encode, Function.iterate_succ_apply]

theorem weightedWireField_mult (Q : MultWeightedGame) :
    weightedWireField 7 Q.encode = unaryVec Q.mult := by
  simp [weightedWireField, MultWeightedGame.encode, Function.iterate_succ_apply]

theorem weightedWireField_endpoint (Q : MultWeightedGame) (right : Bool) :
    weightedWireField (if right then 6 else 5) Q.encode =
      unaryVec (if right then Q.rightIdx else Q.leftIdx) := by
  cases right <;>
    simp [weightedWireField, MultWeightedGame.encode, Function.iterate_succ_apply]

/-- Total edge multiplicity, computed from the length of the unary vector. -/
def frontierTotalWeight (w : List Bool) : ℕ :=
  multiplicitySum (weightedWireField 4 w).length (weightedWireField 7 w)

theorem frontierTotalWeight_computableInPolyTime :
    ComputableInPolyTime frontierTotalWeight encBits encUnary :=
  multiplicitySum_computableInPolyTime
    (Decoder.unary.computableInPolyTime.comp (weightedWireField_computableInPolyTime 4))
    (weightedWireField_computableInPolyTime 7)

theorem frontierTotalWeight_encode (Q : MultWeightedGame) :
    frontierTotalWeight Q.encode = ∑ e, Q.mult e := by
  simp [frontierTotalWeight, weightedWireField_nE, weightedWireField_mult, multiplicitySum_unaryVec]

/-- Sum the multiplicities of the edges at a numbered endpoint. -/
def frontierMarginal (right : Bool) (w : List Bool) (u : ℕ) : ℕ :=
  ∑ e ∈ Finset.range (weightedWireField 4 w).length,
    if unaryVectorEntry (weightedWireField (if right then 6 else 5) w) e = u then
      unaryVectorEntry (weightedWireField 7 w) e else 0

theorem frontierMarginal_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (right : Bool) {w : X → List Bool} {u : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun x => frontierMarginal right (w x) (u x)) enc encUnary := by
  have hn := Decoder.unary.computableInPolyTime.comp
    ((weightedWireField_computableInPolyTime 4).comp hw)
  unfold frontierMarginal
  apply sumRange_computableInPolyTime hn
  have hx := fst enc encUnary
  have he := snd enc encUnary
  have hendpoint := unaryVectorEntry_computableInPolyTime
    ((weightedWireField_computableInPolyTime (if right then 6 else 5)).comp (hw.comp hx)) he
  have hmult := unaryVectorEntry_computableInPolyTime
    ((weightedWireField_computableInPolyTime 7).comp (hw.comp hx)) he
  exact ite_decide (unary_eq' hendpoint (hu.comp hx)) hmult (const 0)

theorem frontierMarginal_encode (right : Bool) (Q : MultWeightedGame) (u : ℕ) :
    frontierMarginal right Q.encode u =
      ∑ e, if (if right then Q.rightIdx e else Q.leftIdx e) = u then Q.mult e else 0 := by
  simp only [frontierMarginal, weightedWireField_nE, length_unary, weightedWireField_endpoint,
    weightedWireField_mult]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [unaryVectorEntry_unaryVec, unaryVectorEntry_unaryVec]
  cases right <;> rfl

end Hardness.BhangaleKhot.Poly.Apps.AKS
