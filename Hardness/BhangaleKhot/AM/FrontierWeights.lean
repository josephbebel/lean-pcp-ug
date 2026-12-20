import Hardness.BhangaleKhot.AM.FrontierIndex

namespace Hardness.BhangaleKhot.Poly.Apps.AM

open UniqueGames.DKKMS Turing.MultiTapeTM AKS
open Turing.MultiTapeTM.ComputableInPolyTime

def frontierAMFactor (k q L j : ℕ) (w : List Bool) (c : ℕ) : ℕ :=
  let e := frontierAMEdge k q L j w c
  if unaryVectorEntry (weightedWireField 5 w) e = frontierAMLeft k q L w c then
    unaryVectorEntry (weightedWireField 7 w) e
  else 0

theorem frontierAMFactor_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (k q L j : ℕ) {w : X → List Bool} {c : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => frontierAMFactor k q L j (w x) (c x)) enc encUnary := by
  have he := frontierAMEdge_computableInPolyTime k q L j hw hc
  have hl := unaryVectorEntry_computableInPolyTime ((weightedWireField_computableInPolyTime 5).comp hw) he
  have hm := unaryVectorEntry_computableInPolyTime ((weightedWireField_computableInPolyTime 7).comp hw) he
  exact ite_decide (unary_eq' hl (frontierAMLeft_computableInPolyTime k q L hw hc)) hm (const 0)

theorem frontierAMFactor_encode {k q L : ℕ} (Q : MultWeightedGame)
    (c : Fin (nCon k q L Q)) (j : Fin k) :
    frontierAMFactor k q L j Q.encode c =
      if Q.leftIdx (eFun Q k (cE c) j) = cU c then Q.mult (eFun Q k (cE c) j) else 0 := by
  have hl : weightedWireField 5 Q.encode = unaryVec Q.leftIdx := weightedWireField_endpoint Q false
  rw [frontierAMFactor, frontierAMEdge_encode Q c j, frontierAMLeft_encode Q c,
    hl, weightedWireField_mult]
  dsimp only
  rw [unaryVectorEntry_unaryVec, unaryVectorEntry_unaryVec]

variable {k q : ℕ} {P : (Fin k → Fin q) → Bool}

/-- Rounded constraint multiplicity in the pairwise-independence reduction. -/
def frontierAMWeight (D : PairwiseDistQ k q P) (ε : ℚ) (L : ℕ) (η : ℚ)
    (w : List Bool) (c : ℕ) : ℕ :=
  let z := frontierAMNoise k q L w c
  let m := frontierMarginal false w (frontierAMLeft k q L w c)
  let n := c0 η * frontierAMCount k q L w + 1
  let rhoN := unaryVectorEntry (unaryVec (rhoNum D ε L)) z
  let rhoD := unaryVectorEntry (unaryVec (rhoDen D ε L)) z
  n * (m * (∏ j ∈ Finset.range k, frontierAMFactor k q L j w c) * rhoN) /
    (frontierTotalWeight w * m ^ k * rhoD)

theorem frontierAMWeight_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (D : PairwiseDistQ k q P) (ε : ℚ) (L : ℕ) (η : ℚ) {w : X → List Bool} {c : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => frontierAMWeight D ε L η (w x) (c x)) enc encUnary := by
  have hm := frontierMarginal_computableInPolyTime false hw (frontierAMLeft_computableInPolyTime k q L hw hc)
  have hz := frontierAMNoise_computableInPolyTime k q L hw hc
  have hn := unary_add' (unary_mul' (const (c0 η)) ((frontierAMCount_computableInPolyTime k q L).comp hw))
    (const 1)
  have hp (r : ℕ) : ComputableInPolyTime
      (fun x => ∏ j ∈ Finset.range r, frontierAMFactor k q L j (w x) (c x)) enc encUnary := by
    induction r with
    | zero => simpa using (const 1 : ComputableInPolyTime (fun _ : X => 1) enc encUnary)
    | succ r ih =>
      simpa only [Finset.prod_range_succ] using
        (unary_mul' ih (frontierAMFactor_computableInPolyTime k q L r hw hc))
  have hρn := unaryVectorEntry_computableInPolyTime (const (unaryVec (rhoNum D ε L))) hz
  have hρd := unaryVectorEntry_computableInPolyTime (const (unaryVec (rhoDen D ε L))) hz
  exact unary_div' (unary_mul' hn (unary_mul' (unary_mul' hm (hp k)) hρn))
    (unary_mul' (unary_mul' (frontierTotalWeight_computableInPolyTime.comp hw)
      (unaryFixedPower_computableInPolyTime hm k)) hρd)

theorem frontierAMWeight_encode (D : PairwiseDistQ k q P) (ε : ℚ) (L : ℕ) (η : ℚ)
    (Q : MultWeightedGame) (c : Fin (nCon k q L Q)) :
    frontierAMWeight D ε L η Q.encode c = cmultV D ε L η Q c := by
  have hprod :
      (∏ j ∈ Finset.range k, frontierAMFactor k q L j Q.encode c) =
        ∏ j : Fin k, if Q.leftIdx (eFun Q k (cE c) j) = cU c then Q.mult (eFun Q k (cE c) j) else 0 := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun j _ => frontierAMFactor_encode Q c j
  simp only [frontierAMWeight, frontierAMNoise_encode, frontierAMLeft_encode, frontierAMCount_encode]
  rw [unaryVectorEntry_unaryVec _ (cZ c), unaryVectorEntry_unaryVec _ (cZ c), hprod,
    frontierMarginal_encode, frontierTotalWeight_encode]
  rfl

end Hardness.BhangaleKhot.Poly.Apps.AM
