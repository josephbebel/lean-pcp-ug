import Hardness.BhangaleKhot.AKS.FrontierLabels
import Hardness.BhangaleKhot.AKS.Map

namespace Hardness.BhangaleKhot.Poly.Apps.AKS

open UniqueGames.DKKMS Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators

/-- A power with a fixed exponent bound can be materialized in unary. -/
theorem cappedPower_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (base L : ℕ) (hbase : 0 < base) {f : X → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x => base ^ min (f x) L) enc encUnary := by
  have hmin := unary_min.comp (hf.prod (const L))
  have hpow := binary_pow' (const base) hmin
  exact binary_to_unary_bounded hpow (const (base ^ L))
    (fun _ => Nat.pow_le_pow_right hbase (min_le_right _ _))

theorem firstB_le_sB (Q : MultWeightedGame) (e : Fin Q.nE) (j : ℕ) :
    firstB Q e j ≤ Q.sB := by
  unfold firstB firstIn
  cases h : (List.range Q.sB).find? (accNat Q e j) with
  | none => simp
  | some b =>
    exact (List.mem_range.mp (List.mem_of_find?_eq_some h)).le

/-- Pull the two bits of the sample through the accepted labels on the specified edge. -/
def frontierVcode (L : ℕ) (s : Bool) (w : List Bool) (e zc : ℕ) : ℕ :=
  ∑ j ∈ Finset.range L,
    zBit s (zDig zc (min (frontierFirstB w e j) L)) * 2 ^ min j L

theorem frontierVcode_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (L : ℕ) (s : Bool) {w : X → List Bool} {e zc : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (he : ComputableInPolyTime e enc encUnary)
    (hz : ComputableInPolyTime zc enc encUnary) :
    ComputableInPolyTime (fun x => frontierVcode L s (w x) (e x) (zc x)) enc encUnary := by
  unfold frontierVcode
  apply sumRange_computableInPolyTime (const L)
  have hx := fst enc encUnary
  have hj := snd enc encUnary
  have hB := frontierFirstB_computableInPolyTime (hw.comp hx) (he.comp hx) hj
  have hd := unary_mod'
    (unary_div' (hz.comp hx) (cappedPower_computableInPolyTime 4 L (by decide) hB)) (const 4)
  have hwgt := cappedPower_computableInPolyTime 2 L (by decide) hj
  cases s
  · exact unary_mul' (unary_mod' hd (const 2)) hwgt
  · exact unary_mul' (unary_div' hd (const 2)) hwgt

theorem frontierVcode_encode (Q : MultWeightedGame) (L : ℕ) (hB : Q.sB = L)
    (s : Bool) (e : Fin Q.nE) (zc : ℕ) :
    frontierVcode L s Q.encode e.val zc = vcode Q L e zc s := by
  unfold frontierVcode vcode
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ L := (Finset.mem_range.mp hj).le
  have hb : firstB Q e j ≤ L := hB ▸ firstB_le_sB Q e j
  rw [frontierFirstB_encode, min_eq_left hb, min_eq_left hj']

/-- Recover the edge index for either slot of the flattened AKS constraint. -/
def frontierConstraintEdge (L : ℕ) (s : Bool) (w : List Bool) (c : ℕ) : ℕ :=
  let block := weightedWireSize 4 w * 4 ^ L
  if s then c % block / 4 ^ L else c / block

theorem frontierConstraintEdge_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (L : ℕ) (s : Bool) {w : X → List Bool} {c : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => frontierConstraintEdge L s (w x) (c x)) enc encUnary := by
  have hb := unary_mul' ((weightedWireSize_computableInPolyTime 4).comp hw) (const (4 ^ L))
  cases s
  · exact unary_div' hc hb
  · exact unary_div' (unary_mod' hc hb) (const (4 ^ L))

theorem frontierConstraintEdge_encode (Q : MultWeightedGame) (L : ℕ) (s : Bool)
    (c : Fin (nCon Q L)) :
    frontierConstraintEdge L s Q.encode c.val = (eOf Q L c s).val := by
  cases s <;>
    simp [frontierConstraintEdge, weightedWireSize, weightedWireField_nE, eOf, e1Of, e2Of]

/-- The vertex index written into one column of the binary AKS tuple. -/
def frontierTupv (L : ℕ) (s : Bool) (w : List Bool) (c : ℕ) : ℕ :=
  let e := frontierConstraintEdge L s w c
  frontierVcode L s w e (c % 4 ^ L) + 2 ^ L * unaryVectorEntry (weightedWireField 5 w) e

theorem frontierTupv_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (L : ℕ) (s : Bool) {w : X → List Bool} {c : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => frontierTupv L s (w x) (c x)) enc encUnary := by
  have he := frontierConstraintEdge_computableInPolyTime L s hw hc
  have hl := unaryVectorEntry_computableInPolyTime ((weightedWireField_computableInPolyTime 5).comp hw) he
  exact unary_add' (frontierVcode_computableInPolyTime L s hw he (unary_mod' hc (const (4 ^ L))))
    (unary_mul' (const (2 ^ L)) hl)

theorem frontierTupv_encode (Q : MultWeightedGame) (L : ℕ) (hB : Q.sB = L) (s : Bool)
    (c : Fin (nCon Q L)) :
    frontierTupv L s Q.encode c.val = tupv Q L c s := by
  have hw : weightedWireField 5 Q.encode = unaryVec Q.leftIdx :=
    weightedWireField_endpoint Q false
  simp only [frontierTupv, frontierConstraintEdge_encode, frontierVcode_encode Q L hB,
    hw, unaryVectorEntry_unaryVec, tupv, zcOf]

end Hardness.BhangaleKhot.Poly.Apps.AKS
