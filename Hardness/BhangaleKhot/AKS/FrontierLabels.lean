import Hardness.BhangaleKhot.AKS.FrontierMarginals
import Hardness.BhangaleKhot.Poly.AcceptedLabels

namespace Hardness.BhangaleKhot.Poly.Apps.AKS

open UniqueGames.DKKMS Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

def weightedWireSize (i : ℕ) (w : List Bool) : ℕ := (weightedWireField i w).length

theorem weightedWireSize_computableInPolyTime (i : ℕ) :
    ComputableInPolyTime (weightedWireSize i) encBits encUnary :=
  Decoder.unary.computableInPolyTime.comp (weightedWireField_computableInPolyTime i)

theorem weightedWireSize_sA (Q : MultWeightedGame) : weightedWireSize 2 Q.encode = Q.sA := by
  simp [weightedWireSize, weightedWireField, MultWeightedGame.encode, Function.iterate_succ_apply]

theorem weightedWireSize_sB (Q : MultWeightedGame) : weightedWireSize 3 Q.encode = Q.sB := by
  simp [weightedWireSize, weightedWireField, MultWeightedGame.encode, Function.iterate_succ_apply]

theorem weightedWireAcceptance (Q : MultWeightedGame) : wirePairSuffix^[8] Q.encode = Q.accBits := by
  simp [MultWeightedGame.encode, Function.iterate_succ_apply]

/-- Read the acceptance table, rejecting out-of-range labels before indexing the flat table. -/
def frontierAcc (w : List Bool) (e a b : ℕ) : Bool :=
  let sA := weightedWireSize 2 w
  let sB := weightedWireSize 3 w
  if a < sA ∧ b < sB then
    bitAt (wirePairSuffix^[8] w) (e * (sA * sB) + (a * sB + b))
  else false

theorem frontierAcc_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {e a b : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (he : ComputableInPolyTime e enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => frontierAcc (w x) (e x) (a x) (b x)) enc encBool := by
  have hA := (weightedWireSize_computableInPolyTime 2).comp hw
  have hB := (weightedWireSize_computableInPolyTime 3).comp hw
  have hgood := bool_and' (unary_lt' ha hA) (unary_lt' hb hB)
  have hindex := unary_add' (unary_mul' he (unary_mul' hA hB))
    (unary_add' (unary_mul' ha hB) hb)
  have htable := (iterate_wirePairSuffix_computableInPolyTime 8).comp hw
  have hread := optionGetDWithInput (bitsGetElem? htable hindex) (const false)
  have h := ite hgood hread (const false)
  exact h.of_enc_eq fun x => by
    unfold frontierAcc
    by_cases hA' : a x < weightedWireSize 2 (w x) <;>
      by_cases hB' : b x < weightedWireSize 3 (w x) <;>
      simp [hA', hB', bitAt, List.getD_eq_getElem?_getD]

theorem frontierAcc_encode (Q : MultWeightedGame) (e : Fin Q.nE) (a b : ℕ) :
    frontierAcc Q.encode e.val a b = accNat Q e a b := by
  simp only [frontierAcc, weightedWireSize_sA, weightedWireSize_sB, weightedWireAcceptance, accNat]
  by_cases ha : a < Q.sA <;> by_cases hb : b < Q.sB <;> simp [ha, hb]
  have h := congrFun (congrFun (congrFun Q.decodeAcc_accBits e) ⟨a, ha⟩) ⟨b, hb⟩
  simpa [MultWeightedGame.decodeAcc, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using h

/-- The first accepted right label in a row, with zero as the empty-row result. -/
def frontierFirstB (w : List Bool) (e a : ℕ) : ℕ :=
  ((List.range (weightedWireSize 3 w)).find? (frontierAcc w e a)).getD 0

theorem frontierFirstB_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {e a : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (he : ComputableInPolyTime e enc encUnary) (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => frontierFirstB (w x) (e x) (a x)) enc encUnary := by
  have hx := fst enc encUnary
  have hb := snd enc encUnary
  have htest := frontierAcc_computableInPolyTime (hw.comp hx) (he.comp hx) (ha.comp hx) hb
  exact optionGetDWithInput
    (findWithInput (range.comp ((weightedWireSize_computableInPolyTime 3).comp hw)) htest) (const 0)

theorem frontierFirstB_encode (Q : MultWeightedGame) (e : Fin Q.nE) (a : ℕ) :
    frontierFirstB Q.encode e.val a = firstB Q e a := by
  simp [frontierFirstB, weightedWireSize_sB, firstB, firstIn, frontierAcc_encode]

/-- Find the first left label accepted against the specified right label. -/
def frontierFirstA (w : List Bool) (e b : ℕ) : ℕ :=
  ((List.range (weightedWireSize 2 w)).find? fun a => frontierAcc w e a b).getD 0

theorem frontierFirstA_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {e b : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (he : ComputableInPolyTime e enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => frontierFirstA (w x) (e x) (b x)) enc encUnary := by
  have hx := fst enc encUnary
  have ha := snd enc encUnary
  have htest := frontierAcc_computableInPolyTime (hw.comp hx) (he.comp hx) ha (hb.comp hx)
  exact optionGetDWithInput
    (findWithInput (range.comp ((weightedWireSize_computableInPolyTime 2).comp hw)) htest) (const 0)

theorem frontierFirstA_encode (Q : MultWeightedGame) (e : Fin Q.nE) (b : ℕ) :
    frontierFirstA Q.encode e.val b = firstA Q e b := by
  simp [frontierFirstA, weightedWireSize_sA, firstA, firstIn, frontierAcc_encode]

end Hardness.BhangaleKhot.Poly.Apps.AKS
