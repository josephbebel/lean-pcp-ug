import Hardness.BhangaleKhot.AKS.FrontierVertices

namespace Hardness.BhangaleKhot.Poly.Apps.AKS

open UniqueGames.DKKMS Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators

/-- Lookup in a fixed table of unary coefficients, indexed modulo the table size. -/
def coefficientAt {k : ℕ} (f : Fin k → ℕ) (i : ℕ) : ℕ :=
  unaryVectorEntry (unaryVec f) (i % k)

theorem coefficientAt_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {k : ℕ} (f : Fin k → ℕ) {i : X → ℕ} (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => coefficientAt f (i x)) enc encUnary :=
  unaryVectorEntry_computableInPolyTime (const (unaryVec f)) (unary_mod' hi (const k))

theorem coefficientAt_eq {k : ℕ} (f : Fin k → ℕ) (hk : 0 < k) (i : ℕ) :
    coefficientAt f i = f ⟨i % k, Nat.mod_lt i hk⟩ :=
  unaryVectorEntry_unaryVec f ⟨i % k, Nat.mod_lt i hk⟩

def frontierNCon (L : ℕ) (w : List Bool) : ℕ :=
  let n := weightedWireSize 4 w
  n * (n * 4 ^ L)

theorem frontierNCon_computableInPolyTime (L : ℕ) :
    ComputableInPolyTime (frontierNCon L) encBits encUnary :=
  let hn := weightedWireSize_computableInPolyTime 4
  unary_mul' hn (unary_mul' hn (const (4 ^ L)))

theorem frontierNCon_encode (Q : MultWeightedGame) (L : ℕ) :
    frontierNCon L Q.encode = nCon Q L := by
  simp [frontierNCon, weightedWireSize, weightedWireField_nE, nCon]

/-- Vertex multiplicity in the AKS tuple. -/
def frontierVmult (p : ℚ) (L : ℕ) (w : List Bool) (v : ℕ) : ℕ :=
  frontierMarginal false w (v / 2 ^ L) * coefficientAt (fun i : Fin (2 ^ L) => xNum p L i) v

theorem frontierVmult_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (p : ℚ) (L : ℕ) {w : X → List Bool} {v : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => frontierVmult p L (w x) (v x)) enc encUnary :=
  unary_mul' (frontierMarginal_computableInPolyTime false hw (unary_div' hv (const (2 ^ L))))
    (coefficientAt_computableInPolyTime (fun i : Fin (2 ^ L) => xNum p L i) hv)

theorem frontierVmult_encode (p : ℚ) (L : ℕ) (Q : MultWeightedGame) (v : Fin (Q.nA * 2 ^ L)) :
    frontierVmult p L Q.encode v.val = vmult Q L p v := by
  simp [frontierVmult, frontierMarginal_encode,
    coefficientAt_eq _ (show 0 < (2 : ℕ) ^ L by positivity), vmult, lm]

/-- Exact integer rounding of the mass at a flattened constraint index. -/
def frontierCmult (p η : ℚ) (L : ℕ) (w : List Bool) (c : ℕ) : ℕ :=
  let e₁ := frontierConstraintEdge L false w c
  let e₂ := frontierConstraintEdge L true w c
  let b₁ := unaryVectorEntry (weightedWireField 6 w) e₁
  let b₂ := unaryVectorEntry (weightedWireField 6 w) e₂
  let m₁ := unaryVectorEntry (weightedWireField 7 w) e₁
  let m₂ := unaryVectorEntry (weightedWireField 7 w) e₂
  let z := coefficientAt (fun i : Fin (4 ^ L) => zNum p L i) c
  let numerator := m₁ * m₂ * z * (if b₁ = b₂ then 1 else 0)
  let denominator := frontierTotalWeight w * frontierMarginal true w b₁ * pb p ^ L
  (cEta η * frontierNCon L w + 1) * numerator / denominator

theorem frontierCmult_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (p η : ℚ) (L : ℕ) {w : X → List Bool} {c : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => frontierCmult p η L (w x) (c x)) enc encUnary := by
  have he₁ := frontierConstraintEdge_computableInPolyTime L false hw hc
  have he₂ := frontierConstraintEdge_computableInPolyTime L true hw hc
  have hr := (weightedWireField_computableInPolyTime 6).comp hw
  have hm := (weightedWireField_computableInPolyTime 7).comp hw
  have hb₁ := unaryVectorEntry_computableInPolyTime hr he₁
  have hb₂ := unaryVectorEntry_computableInPolyTime hr he₂
  have hm₁ := unaryVectorEntry_computableInPolyTime hm he₁
  have hm₂ := unaryVectorEntry_computableInPolyTime hm he₂
  have hz := coefficientAt_computableInPolyTime (fun i : Fin (4 ^ L) => zNum p L i) hc
  have hnum := unary_mul' (unary_mul' (unary_mul' hm₁ hm₂) hz)
    (ite_decide (unary_eq' hb₁ hb₂) (encB := encUnary) (const 1) (const 0))
  have hden := unary_mul'
    (unary_mul' (frontierTotalWeight_computableInPolyTime.comp hw)
      (frontierMarginal_computableInPolyTime true hw hb₁)) (const (pb p ^ L))
  have hprec := unary_add' (unary_mul' (const (cEta η))
    ((frontierNCon_computableInPolyTime L).comp hw)) (const 1)
  exact unary_div' (unary_mul' hprec hnum) hden

theorem frontierCmult_encode (p η : ℚ) (L : ℕ) (Q : MultWeightedGame) (c : Fin (nCon Q L)) :
    frontierCmult p η L Q.encode c.val = cmult Q L p η c := by
  have hr : weightedWireField 6 Q.encode = unaryVec Q.rightIdx := weightedWireField_endpoint Q true
  simp only [frontierCmult, frontierConstraintEdge_encode, eOf, Bool.false_eq_true,
    ite_false, ite_true, hr, weightedWireField_mult, unaryVectorEntry_unaryVec,
    coefficientAt_eq _ (show 0 < 4 ^ L by positivity), frontierNCon_encode,
    frontierTotalWeight_encode, frontierMarginal_encode, cmult, prec, num, den, zcOf, totW, rm]

end Hardness.BhangaleKhot.Poly.Apps.AKS
