import Hardness.BhangaleKhot.SplitMult.FrontierInsert
import Hardness.BhangaleKhot.SplitMult.FrontierSeparation

namespace Hardness.BhangaleKhot.Poly

open UniqueGames.DKKMS Apps.AKS Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Acceptance bit of a split edge. Separating copies insert the omitted label bit.
Non-separating copies carry the identity constraint. -/
def frontierSplitAcc (w : List Bool) (k i j : ℕ) : Bool :=
  let sA := weightedWireSize 2 w
  let e := baseOf sA k
  let x := xOf sA k
  if frontierSep w e x then frontierAcc w e (ins x (bOf k) i) j else decide (i = j)

theorem splitCopyIndices_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {k : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => baseOf (weightedWireSize 2 (w x)) (k x)) enc encUnary ∧
    ComputableInPolyTime (fun x => xOf (weightedWireSize 2 (w x)) (k x)) enc encUnary := by
  have hwidth := unary_mul' (const 2) ((weightedWireSize_computableInPolyTime 2).comp hw)
  exact ⟨unary_div' hk hwidth, unary_div' (unary_mod' hk hwidth) (const 2)⟩

theorem frontierSplitAcc_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {k i j : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => frontierSplitAcc (w x) (k x) (i x) (j x)) enc encBool := by
  obtain ⟨he, hx⟩ := splitCopyIndices_computableInPolyTime hw hk
  have hb : ComputableInPolyTime (fun x => bOf (k x)) enc encBool :=
    unary_eq' (unary_mod' hk (const 2)) (const 1)
  exact ite (frontierSep_computableInPolyTime hw he hx)
    (frontierAcc_computableInPolyTime hw he (ins_computableInPolyTime hx hb hi) hj)
    (unary_eq' hi hj)

theorem frontierSplitAcc_encode (Q : MultWeightedGame) (k : Fin (nE' Q)) (i j : Fin Q.sB) :
    frontierSplitAcc Q.encode k.val i.val j.val = acc' Q k i j := by
  have he : baseOf Q.sA k.val = (edgeOf Q k).val := rfl
  simp only [frontierSplitAcc, weightedWireSize_sA, he, frontierSep_encode, frontierAcc_encode, acc']

end Hardness.BhangaleKhot.Poly
