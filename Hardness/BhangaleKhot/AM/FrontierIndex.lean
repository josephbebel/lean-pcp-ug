import Hardness.BhangaleKhot.AM.Defs
import Hardness.BhangaleKhot.AKS.FrontierLabels

namespace Hardness.BhangaleKhot.Poly.Apps.AM

open UniqueGames.DKKMS Turing.MultiTapeTM AKS
open Turing.MultiTapeTM.ComputableInPolyTime

theorem unaryFixedPower_computableInPolyTime {X : Type} {enc : X ↪ List Bool} {n : X → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (k : ℕ) :
    ComputableInPolyTime (fun x => n x ^ k) enc encUnary := by
  induction k with
  | zero => exact const 1
  | succ k ih => simpa only [pow_succ] using unary_mul' ih hn

def frontierAMBlock (k q L : ℕ) (w : List Bool) : ℕ :=
  weightedWireSize 4 w ^ k * nZ k q L

def frontierAMCount (k q L : ℕ) (w : List Bool) : ℕ :=
  weightedWireSize 0 w * frontierAMBlock k q L w

def frontierAMLeft (k q L : ℕ) (w : List Bool) (c : ℕ) : ℕ :=
  c / frontierAMBlock k q L w

def frontierAMNoise (k q L : ℕ) (w : List Bool) (c : ℕ) : ℕ :=
  c % frontierAMBlock k q L w % nZ k q L

def frontierAMEdge (k q L j : ℕ) (w : List Bool) (c : ℕ) : ℕ :=
  let n := weightedWireSize 4 w
  c % frontierAMBlock k q L w / nZ k q L / n ^ j % n

theorem frontierAMBlock_computableInPolyTime (k q L : ℕ) :
    ComputableInPolyTime (frontierAMBlock k q L) encBits encUnary :=
  unary_mul' (unaryFixedPower_computableInPolyTime (weightedWireSize_computableInPolyTime 4) k)
    (const (nZ k q L))

theorem frontierAMCount_computableInPolyTime (k q L : ℕ) :
    ComputableInPolyTime (frontierAMCount k q L) encBits encUnary :=
  unary_mul' (weightedWireSize_computableInPolyTime 0)
    (frontierAMBlock_computableInPolyTime k q L)

theorem frontierAMLeft_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (k q L : ℕ)
    {w : X → List Bool} {c : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => frontierAMLeft k q L (w x) (c x)) enc encUnary :=
  unary_div' hc ((frontierAMBlock_computableInPolyTime k q L).comp hw)

theorem frontierAMNoise_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (k q L : ℕ)
    {w : X → List Bool} {c : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => frontierAMNoise k q L (w x) (c x)) enc encUnary :=
  unary_mod' (unary_mod' hc ((frontierAMBlock_computableInPolyTime k q L).comp hw))
    (const (nZ k q L))

theorem frontierAMEdge_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (k q L j : ℕ)
    {w : X → List Bool} {c : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => frontierAMEdge k q L j (w x) (c x)) enc encUnary := by
  have hn := (weightedWireSize_computableInPolyTime 4).comp hw
  have htuple := unary_div' (unary_mod' hc ((frontierAMBlock_computableInPolyTime k q L).comp hw))
    (const (nZ k q L))
  exact unary_mod' (unary_div' htuple (unaryFixedPower_computableInPolyTime hn j)) hn

theorem frontierAMCount_encode (k q L : ℕ) (Q : MultWeightedGame) :
    frontierAMCount k q L Q.encode = nCon k q L Q := by
  simp [frontierAMCount, frontierAMBlock, nCon, weightedWireSize, weightedWireField,
    MultWeightedGame.encode, Function.iterate_succ_apply]

theorem frontierAMLeft_encode {k q L : ℕ} (Q : MultWeightedGame) (c : Fin (nCon k q L Q)) :
    frontierAMLeft k q L Q.encode c = (cU c).val := by
  simp only [frontierAMLeft, frontierAMBlock, weightedWireSize, weightedWireField_nE, length_unary]
  rfl

theorem frontierAMNoise_encode {k q L : ℕ} (Q : MultWeightedGame) (c : Fin (nCon k q L Q)) :
    frontierAMNoise k q L Q.encode c = (cZ c).val := by
  simp only [frontierAMNoise, frontierAMBlock, weightedWireSize, weightedWireField_nE, length_unary]
  rfl

theorem frontierAMEdge_encode {k q L : ℕ} (Q : MultWeightedGame) (c : Fin (nCon k q L Q))
    (j : Fin k) :
    frontierAMEdge k q L j Q.encode c = (eFun Q k (cE c) j).val := by
  simp only [frontierAMEdge, frontierAMBlock, weightedWireSize, weightedWireField_nE, length_unary,
    eFun, finFunctionFinEquiv_symm_apply_val]
  rfl

end Hardness.BhangaleKhot.Poly.Apps.AM
