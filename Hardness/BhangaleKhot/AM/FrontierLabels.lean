import Hardness.BhangaleKhot.AM.FrontierIndex
import Hardness.BhangaleKhot.AKS.FrontierVertices

namespace Hardness.BhangaleKhot.Poly.Apps.AM

open UniqueGames.DKKMS Turing.MultiTapeTM AKS
open Turing.MultiTapeTM.ComputableInPolyTime

/-- The noise symbol read by slot `j` after applying the edge's label permutation. -/
def frontierAMSymbol (k q L j : ℕ) (w : List Bool) (c i : ℕ) : ℕ :=
  let e := frontierAMEdge k q L j w c
  let p := frontierFirstA w e i
  let index := if p < L then p else 0
  frontierAMNoise k q L w c / (q ^ k) ^ min index L % q ^ k / q ^ j % q

theorem frontierAMSymbol_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (k q L j : ℕ) (hq : 0 < q) {w : X → List Bool} {c i : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hc : ComputableInPolyTime c enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => frontierAMSymbol k q L j (w x) (c x) (i x)) enc encUnary := by
  have he := frontierAMEdge_computableInPolyTime k q L j hw hc
  have hp := frontierFirstA_computableInPolyTime hw he hi
  have hix := ite_decide (unary_lt' hp (const L)) hp (const 0)
  have hpow := cappedPower_computableInPolyTime (q ^ k) L (pow_pos hq _) hix
  have hz := frontierAMNoise_computableInPolyTime k q L hw hc
  exact unary_mod'
    (unary_div' (unary_mod' (unary_div' hz hpow) (const (q ^ k))) (const (q ^ j))) (const q)

theorem frontierAMSymbol_encode {k q L : ℕ} [NeZero L] (Q : MultWeightedGame)
    (c : Fin (nCon k q L Q)) (j : Fin k) (i : Fin L) :
    frontierAMSymbol k q L j Q.encode c i = (yv Q L (eFun Q k (cE c) j) (cZ c) j i).val := by
  rw [frontierAMSymbol, frontierAMEdge_encode Q c j]
  dsimp only
  rw [frontierFirstA_encode, frontierAMNoise_encode Q c]
  unfold yv
  rw [zFun_val]
  have he : (clampL L (firstA Q (eFun Q k (cE c) j) i)).val =
      (if firstA Q (eFun Q k (cE c) j) i < L then firstA Q (eFun Q k (cE c) j) i else 0) := by
    unfold clampL
    split <;> rfl
  rw [← he, min_eq_left (Fin.isLt _).le]

def frontierAMTuple (k q L j : ℕ) (w : List Bool) (c : ℕ) : ℕ :=
  unaryVectorEntry (weightedWireField 6 w) (frontierAMEdge k q L j w c) * q ^ (L - 1) +
    ∑ i ∈ Finset.range (L - 1),
      (frontierAMSymbol k q L j w c (i + 1) + q - frontierAMSymbol k q L j w c 0) % q *
        q ^ min i L

theorem frontierAMTuple_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (k q L j : ℕ) (hq : 0 < q) {w : X → List Bool} {c : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => frontierAMTuple k q L j (w x) (c x)) enc encUnary := by
  have hright := unaryVectorEntry_computableInPolyTime
    ((weightedWireField_computableInPolyTime 6).comp hw)
    (frontierAMEdge_computableInPolyTime k q L j hw hc)
  have hx := fst enc encUnary
  have hi := snd enc encUnary
  have h0 := frontierAMSymbol_computableInPolyTime k q L j hq (hw.comp hx) (hc.comp hx) (const 0)
  have h1 := frontierAMSymbol_computableInPolyTime k q L j hq (hw.comp hx) (hc.comp hx)
    (unary_add' hi (const 1))
  have hdiff := unary_mod' (unary_sub' (unary_add' h1 (const q)) h0) (const q)
  exact unary_add' (unary_mul' hright (const (q ^ (L - 1))))
    (sumRange_computableInPolyTime (const (L - 1))
      (unary_mul' hdiff (cappedPower_computableInPolyTime q L hq hi)))

theorem frontierAMTuple_encode {k q L : ℕ} [NeZero q] [NeZero L] (Q : MultWeightedGame)
    (c : Fin (nCon k q L Q)) (j : Fin k) :
    frontierAMTuple k q L j Q.encode c = tupV L Q c j := by
  have hfield : weightedWireField 6 Q.encode = unaryVec Q.rightIdx :=
    weightedWireField_endpoint Q true
  rw [frontierAMTuple, frontierAMEdge_encode Q c j, hfield, unaryVectorEntry_unaryVec]
  unfold tupV repOf
  rw [finProdFinEquiv_apply_val, finFunctionFinEquiv_apply, Nat.mul_comm (q ^ (L - 1)),
    Nat.add_comm (∑ i : Fin (L - 1), _)]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val ≤ L := by have := i.isLt; omega
  change (frontierAMSymbol k q L j Q.encode c (succL i).val + q -
    frontierAMSymbol k q L j Q.encode c (0 : Fin L).val) % q * q ^ min i.val L = _
  rw [frontierAMSymbol_encode Q c j (succL i), frontierAMSymbol_encode Q c j 0,
    min_eq_left hi, Fin.val_sub]
  have h0 := (yv Q L (eFun Q k (cE c) j) (cZ c) j 0).isLt
  have hsub (x : ℕ) :
      x + q - (yv Q L (eFun Q k (cE c) j) (cZ c) j 0).val =
        q - (yv Q L (eFun Q k (cE c) j) (cZ c) j 0).val + x := by omega
  rw [hsub]

end Hardness.BhangaleKhot.Poly.Apps.AM
