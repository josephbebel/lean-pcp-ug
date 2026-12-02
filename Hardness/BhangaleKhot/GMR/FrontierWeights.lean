import Hardness.BhangaleKhot.GMR.Bridge
import Hardness.BhangaleKhot.AKS.FrontierLabels

namespace Hardness.BhangaleKhot.Poly.Apps.MAS

open UniqueGames.DKKMS Turing.MultiTapeTM AKS
open Turing.MultiTapeTM.ComputableInPolyTime

def frontierNC (C : Consts) (w : List Bool) : ℕ :=
  weightedWireSize 4 w * weightedWireSize 4 w * C.K

theorem frontierNC_computableInPolyTime (C : Consts) :
    ComputableInPolyTime (frontierNC C) encBits encUnary := by
  have he := weightedWireSize_computableInPolyTime 4
  exact unary_mul' (unary_mul' he he) (const C.K)

theorem weightedWireSize_nE (Q : MultWeightedGame) : weightedWireSize 4 Q.encode = Q.nE := by
  rw [weightedWireSize, weightedWireField_nE, length_unary]

theorem frontierNC_encode (C : Consts) (Q : MultWeightedGame) :
    frontierNC C Q.encode = nCN C Q := by
  simp only [frontierNC, weightedWireSize_nE, nCN]

/-- Rounded multiplicity of a Max Acyclic Subgraph constraint. -/
def frontierCMult (C : Consts) (w : List Bool) (c : ℕ) : ℕ :=
  let n := weightedWireSize 4 w
  let e₁ := c / C.K / n
  let e₂ := c / C.K % n
  let u := unaryVectorEntry (weightedWireField 5 w) e₁
  let v := unaryVectorEntry (weightedWireField 5 w) e₂
  let r := c % C.K
  let m := unaryVectorEntry (weightedWireField 7 w)
  let cn := unaryVectorEntry (unaryVec fun i : Fin C.K => C.cnum i) r
  let cd := unaryVectorEntry (unaryVec fun i : Fin C.K => C.cden i) r
  if u = v then
    (C.P * frontierNC C w + 1) * m e₁ * m e₂ * cn /
      (frontierTotalWeight w * frontierMarginal false w u * cd)
  else 0

theorem frontierCMult_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (C : Consts) {w : X → List Bool} {c : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => frontierCMult C (w x) (c x)) enc encUnary := by
  have hn := (weightedWireSize_computableInPolyTime 4).comp hw
  have hq := unary_div' hc (const C.K)
  have he₁ := unary_div' hq hn
  have he₂ := unary_mod' hq hn
  have hleft := (weightedWireField_computableInPolyTime 5).comp hw
  have hu := unaryVectorEntry_computableInPolyTime hleft he₁
  have hv := unaryVectorEntry_computableInPolyTime hleft he₂
  have hm := (weightedWireField_computableInPolyTime 7).comp hw
  have hm₁ := unaryVectorEntry_computableInPolyTime hm he₁
  have hm₂ := unaryVectorEntry_computableInPolyTime hm he₂
  have hr := unary_mod' hc (const C.K)
  have hcn := unaryVectorEntry_computableInPolyTime
    (const (unaryVec fun i : Fin C.K => C.cnum i)) hr
  have hcd := unaryVectorEntry_computableInPolyTime
    (const (unaryVec fun i : Fin C.K => C.cden i)) hr
  have hprec := unary_add' (unary_mul' (const C.P) ((frontierNC_computableInPolyTime C).comp hw))
    (const 1)
  have hnum := unary_mul' (unary_mul' (unary_mul' hprec hm₁) hm₂) hcn
  have hden := unary_mul' (unary_mul' (frontierTotalWeight_computableInPolyTime.comp hw)
    (frontierMarginal_computableInPolyTime false hw hu)) hcd
  exact ite_decide (unary_eq' hu hv) (unary_div' hnum hden) (const 0)

theorem frontierCMult_encode (C : Consts) (Q : MultWeightedGame) (c : Fin (nCN C Q)) :
    frontierCMult C Q.encode c = cmultN C Q c := by
  have hK : 0 < C.K := by
    by_contra! h
    have hc := c.isLt
    simp [nCN, Nat.eq_zero_of_le_zero h] at hc
  have hr : c.val % C.K < C.K := Nat.mod_lt _ hK
  have h₁ : c.val / C.K / Q.nE < Q.nE := by
    rw [Nat.div_lt_iff_lt_mul Q.nE_pos, Nat.div_lt_iff_lt_mul hK]
    simpa [nCN] using c.isLt
  have h₂ : c.val / C.K % Q.nE < Q.nE := Nat.mod_lt _ Q.nE_pos
  have hfield : weightedWireField 5 Q.encode = unaryVec Q.leftIdx :=
    weightedWireField_endpoint Q false
  have hmarg (u : ℕ) : frontierMarginal false Q.encode u = margN Q u := by
    rw [frontierMarginal_encode, margN_eq]
    rfl
  have hl₁ : leftN Q (e1Of C Q c) = Q.leftIdx ⟨_, h₁⟩ := leftN_val ⟨_, h₁⟩
  have hl₂ : leftN Q (e2Of C Q c) = Q.leftIdx ⟨_, h₂⟩ := leftN_val ⟨_, h₂⟩
  have hm₁ : multN Q (e1Of C Q c) = Q.mult ⟨_, h₁⟩ := multN_val ⟨_, h₁⟩
  have hm₂ : multN Q (e2Of C Q c) = Q.mult ⟨_, h₂⟩ := multN_val ⟨_, h₂⟩
  rw [cmultN, hl₁, hl₂, hm₁, hm₂]
  simp only [frontierCMult, weightedWireSize_nE, frontierNC_encode, hfield,
    weightedWireField_mult, frontierTotalWeight_encode, hmarg, totalN_eq, precN, rOf]
  rw [unaryVectorEntry_unaryVec _ ⟨_, h₁⟩, unaryVectorEntry_unaryVec _ ⟨_, h₂⟩,
    unaryVectorEntry_unaryVec _ ⟨_, h₁⟩, unaryVectorEntry_unaryVec _ ⟨_, h₂⟩,
    unaryVectorEntry_unaryVec _ ⟨_, hr⟩, unaryVectorEntry_unaryVec _ ⟨_, hr⟩]

end Hardness.BhangaleKhot.Poly.Apps.MAS
