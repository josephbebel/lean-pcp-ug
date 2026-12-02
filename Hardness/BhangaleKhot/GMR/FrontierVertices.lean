import Hardness.BhangaleKhot.GMR.FrontierWeights

namespace Hardness.BhangaleKhot.Poly.Apps.MAS

open UniqueGames.DKKMS Turing.MultiTapeTM AKS
open Turing.MultiTapeTM.ComputableInPolyTime

def frontierMASPerm (w : List Bool) (e j : ℕ) : ℕ :=
  let n := weightedWireSize 2 w
  ((List.range n).find? fun i => frontierAcc w e i j).getD n

theorem frontierMASPerm_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {e j : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (he : ComputableInPolyTime e enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => frontierMASPerm (w x) (e x) (j x)) enc encUnary := by
  have hx := fst enc encUnary
  have hn := (weightedWireSize_computableInPolyTime 2).comp hw
  have htest := frontierAcc_computableInPolyTime (hw.comp hx) (he.comp hx) (snd enc encUnary)
    (hj.comp hx)
  exact optionGetDWithInput (findWithInput (range.comp hn) htest) hn

theorem frontierMASPerm_encode (Q : MultWeightedGame) (e : Fin Q.nE) (j : ℕ) :
    frontierMASPerm Q.encode e j = permN Q e j := by
  simp only [frontierMASPerm, weightedWireSize_sA, frontierAcc_encode, permN, List.headD_eq_head?_getD]
  have h (l : List ℕ) : (l.find? fun i => accNat Q e i j) =
      (l.filter fun i => accN Q e i j).head? := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have he : accN Q e a j = accNat Q e a j := by
        unfold accN
        rw [dite_eq_left e.isLt]
      cases ha : accNat Q e a j <;> simp only [List.find?_cons, List.filter_cons, he, ha,
        Bool.false_eq_true, if_false, if_true, List.head?_cons, ih]
  rw [h]

def frontierMASEdge (C : Consts) (w : List Bool) (c s : ℕ) : ℕ :=
  let n := weightedWireSize 4 w
  if s = 1 then c / C.K % n else c / C.K / n

theorem frontierMASEdge_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (C : Consts) {w : X → List Bool} {c s : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (hc : ComputableInPolyTime c enc encUnary) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun x => frontierMASEdge C (w x) (c x) (s x)) enc encUnary := by
  have hn := (weightedWireSize_computableInPolyTime 4).comp hw
  have hq := unary_div' hc (const C.K)
  exact ite_decide (unary_eq' hs (const 1)) (unary_mod' hq hn) (unary_div' hq hn)

def frontierMASCoord (C : Consts) (w : List Bool) (c s i : ℕ) : ℕ :=
  let j := clampL C.L (frontierMASPerm w (frontierMASEdge C w c s) i)
  unaryVectorEntry (unaryVec fun k : Fin (2 * C.K * C.L) => C.zt k)
    ((2 * (c % C.K) + s) * C.L + j)

theorem frontierMASCoord_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (C : Consts) {w : X → List Bool} {c s i : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (hc : ComputableInPolyTime c enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => frontierMASCoord C (w x) (c x) (s x) (i x)) enc encUnary := by
  have hp := frontierMASPerm_computableInPolyTime hw (frontierMASEdge_computableInPolyTime C hw hc hs) hi
  have hj := ite_decide (unary_lt' hp (const C.L)) hp (const 0)
  have hr := unary_mod' hc (const C.K)
  have hindex := unary_add' (unary_mul' (unary_add' (unary_mul' (const 2) hr) hs) (const C.L)) hj
  exact unaryVectorEntry_computableInPolyTime
    (const (unaryVec fun k : Fin (2 * C.K * C.L) => C.zt k)) hindex

theorem frontierMASCoord_encode (C : Consts) (Q : MultWeightedGame) (c : Fin (nCN C Q))
    (s : Fin 2) (i : Fin C.L) : frontierMASCoord C Q.encode c s i = (coord C Q c s i).val := by
  have hK : 0 < C.K := by
    by_contra! h
    have hc := c.isLt
    simp [nCN, Nat.eq_zero_of_le_zero h] at hc
  have h₁ : c.val / C.K / Q.nE < Q.nE := by
    rw [Nat.div_lt_iff_lt_mul Q.nE_pos, Nat.div_lt_iff_lt_mul hK]
    exact c.isLt
  have he : edgeS C Q c s < Q.nE := by
    unfold edgeS e1Of e2Of
    split
    · exact Nat.mod_lt _ Q.nE_pos
    · exact h₁
  simp only [frontierMASCoord, frontierMASEdge, weightedWireSize_nE]
  change unaryVectorEntry _ ((2 * (c.val % C.K) + s.val) * C.L +
    clampL C.L (frontierMASPerm Q.encode (⟨edgeS C Q c s, he⟩ : Fin Q.nE) i)) = _
  rw [frontierMASPerm_encode]
  have hj : clampL C.L (permN Q (edgeS C Q c s) i) < C.L := by
    have hi := i.isLt
    unfold clampL
    split <;> omega
  have hr := Nat.mod_lt c.val hK
  have hs : 2 * (c.val % C.K) + s.val + 1 ≤ 2 * C.K := by
    have := s.isLt
    omega
  have hindex : (2 * (c.val % C.K) + s.val) * C.L +
      clampL C.L (permN Q (edgeS C Q c s) i) < 2 * C.K * C.L := by
    have h := Nat.mul_le_mul_right C.L hs
    rw [Nat.add_mul] at h
    omega
  exact unaryVectorEntry_unaryVec _ ⟨_, hindex⟩

def frontierMASVertex (C : Consts) (w : List Bool) (c s : ℕ) : ℕ :=
  unaryVectorEntry (weightedWireField 6 w) (frontierMASEdge C w c s) * C.m ^ C.L +
    ∑ i ∈ Finset.range C.L, frontierMASCoord C w c s i *
      unaryVectorEntry (unaryVec fun j : Fin C.L => C.m ^ j.val) i

theorem frontierMASVertex_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (C : Consts) {w : X → List Bool} {c s : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (hc : ComputableInPolyTime c enc encUnary) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun x => frontierMASVertex C (w x) (c x) (s x)) enc encUnary := by
  have he := frontierMASEdge_computableInPolyTime C hw hc hs
  have hright := unaryVectorEntry_computableInPolyTime
    ((weightedWireField_computableInPolyTime 6).comp hw) he
  have hx := fst enc encUnary
  have hi := snd enc encUnary
  have hcoord := frontierMASCoord_computableInPolyTime C (hw.comp hx) (hc.comp hx) (hs.comp hx) hi
  have hpow := unaryVectorEntry_computableInPolyTime
    (const (unaryVec fun j : Fin C.L => C.m ^ j.val)) hi
  exact unary_add' (unary_mul' hright (const (C.m ^ C.L)))
    (sumRange_computableInPolyTime (const C.L) (unary_mul' hcoord hpow))

theorem frontierMASVertex_encode (C : Consts) (Q : MultWeightedGame) (c : Fin (nCN C Q))
    (s : Fin 2) : frontierMASVertex C Q.encode c s = vert C Q c s := by
  have hK : 0 < C.K := by
    by_contra! h
    have hc := c.isLt
    simp [nCN, Nat.eq_zero_of_le_zero h] at hc
  have he : edgeS C Q c s < Q.nE := by
    unfold edgeS e1Of e2Of
    split
    · exact Nat.mod_lt _ Q.nE_pos
    · rw [Nat.div_lt_iff_lt_mul Q.nE_pos, Nat.div_lt_iff_lt_mul hK]
      exact c.isLt
  have hfield : weightedWireField 6 Q.encode = unaryVec Q.rightIdx :=
    weightedWireField_endpoint Q true
  have hedge : frontierMASEdge C Q.encode c s = edgeS C Q c s := by
    simp only [frontierMASEdge, weightedWireSize_nE, edgeS, e1Of, e2Of]
  rw [frontierMASVertex, hedge, hfield, unaryVectorEntry_unaryVec _ ⟨_, he⟩]
  unfold vert
  rw [finProdFinEquiv_apply_val, finFunctionFinEquiv_apply]
  have hright : rightN Q (edgeS C Q c s) = Q.rightIdx ⟨_, he⟩ := rightN_val ⟨_, he⟩
  simp only [hright]
  rw [Nat.mul_comm (C.m ^ C.L), Nat.add_comm (∑ i : Fin C.L, _)]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [frontierMASCoord_encode C Q c s i, unaryVectorEntry_unaryVec _ i]

end Hardness.BhangaleKhot.Poly.Apps.MAS
