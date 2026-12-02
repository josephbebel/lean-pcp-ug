import PCP.HarshaSudan.Encoded.PrimeField.Codec
import PCP.DHK.ReedMuller.GridInterpolation
import CslibFrontier.Foundations.Data.BitString.List
import PCP.HarshaSudan.Encoded.PrimeField.Lagrange
import PCP.HarshaSudan.Encoded.PrimeField.FrontierPolynomial

/-!
# Prime-field vectors and the grid-point indicator

A vector of `(ZMod q)^m` is encoded as the concatenation of the fixed-width binary words of its
coordinates (`primeVectorBits`), and `primeCoordinateValue` reads coordinate `i` back. On top of
this, `primeGridIndicatorValue` evaluates the multivariate
Lagrange indicator `PCP.DHK.ReedMuller.LDE.gridPointIndicator` of a node of the grid
`(primeCubeGrid q k)^m` at an arbitrary point of `(ZMod q)^m`, as the product over all `m`
coordinates of the univariate Lagrange basis values `primeLagrangeValue`.
`primeGridIndicatorValue_zmod` proves that the value is exactly the field evaluation.
-/

namespace PCP.HarshaSudan
open scoped BigOperators

/-- The binary encoding of `x : Fin m → ZMod q`: the concatenation of the fixed-width words
`primeEncodeValue q (x i).val` of its coordinates. -/
def primeVectorBits {q m : ℕ} (x : Fin m → ZMod q) : List Bool :=
  (List.ofFn fun i => primeEncodeValue q (x i).val).flatten

/-- Coordinate `i` of an encoded vector: the `i`-th block of width `⌈log₂ (max 2 q)⌉` of `bits`,
decoded with `primeDecodeValue` (malformed blocks decode to `0`). -/
def primeCoordinateValue (q : ℕ) (bits : List Bool) (i : ℕ) : ℕ :=
  let width := Nat.clog 2 (max 2 q)
  primeDecodeValue q ((bits.drop (i*width)).take width)

theorem frontierPrimeCoordinateValue_eq (q : ℕ) (bits : List Bool) (i : ℕ) :
    frontierPrimeCoordinateValue q bits i = primeCoordinateValue q bits i := by
  simp only [frontierPrimeCoordinateValue, primeCoordinateValue, frontierPrimeDecodeValue,
    primeDecodeValue, Cslib.BitString.lsbValue_eq_foldr_bit]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeCoordinateValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q i : α → ℕ} {bits : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hi : ComputableInPolyTime i enc Turing.MultiTapeTM.encUnary)
    (hb : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun x => primeCoordinateValue (q x) (bits x) (i x)) enc encNat := by
  exact (frontierPrimeCoordinateValue_computableInPolyTime hq hi hb).of_enc_eq fun _ => by
    rw [frontierPrimeCoordinateValue_eq]

theorem primeCoordinateValue_encode {q m : ℕ} [Fact q.Prime]
    (x : Fin m → ZMod q) (i : Fin m) :
    primeCoordinateValue q (primeVectorBits x) i.val = (x i).val := by
  let width := Nat.clog 2 (max 2 q)
  have hlength : (primeVectorBits x).length = m * width := by
    simp [primeVectorBits, List.length_flatten, List.map_ofFn, Function.comp_def,
      primeEncodeValue_length, width]
  have hle : width ≤ ((primeVectorBits x).drop (i.val * width)).length := by
    rw [List.length_drop, hlength]
    have hi := Nat.mul_le_mul_right width (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hi
    omega
  have hblock := Cslib.BitString.listRow_flatten_ofFn (width := width)
    (fun j => primeEncodeValue q (x j).val) (fun j => primeEncodeValue_length q (x j).val) i
  change (((primeVectorBits x).drop (i.val * width)) ++
    List.replicate width false).take width = _ at hblock
  rw [List.take_append_of_le_length hle] at hblock
  change primeDecodeValue q (((primeVectorBits x).drop (i.val * width)).take width) = _
  rw [hblock, primeDecodeValue_encode]

theorem primeVectorBits_length {q m : ℕ} [Fact q.Prime] (x : Fin m → ZMod q) :
    (primeVectorBits x).length = m*Nat.clog 2 q := by
  simp only [primeVectorBits, List.length_flatten, List.map_ofFn, Function.comp_def,
    primeEncodeValue_length]
  simp [max_eq_right (Fact.out : q.Prime).two_le]

/-- The grid-point indicator as a natural number: the product, over the `m` coordinates, of the
univariate Lagrange basis value of the node's coordinate at the point's coordinate, reduced
modulo `max 2 q`. It is computed coordinate by coordinate, without listing the field or the
monomials. -/
def primeGridIndicatorValue (q k m : ℕ) (node point : List Bool) : ℕ :=
  (∏ i ∈ Finset.range m, primeLagrangeValue q k
    (primeCoordinateValue q node i) (primeCoordinateValue q point i))%(max 2 q)


/-- `primeGridIndicatorValue` is the value of the multivariate grid-point indicator
`gridPointIndicator (primeCubeGrid q k hcap) node` at an arbitrary point `x ∈ (ZMod q)^m`. -/
theorem primeGridIndicatorValue_zmod {q k m : ℕ} [Fact q.Prime] (hcap : k ≤ q)
    (node : PCP.DHK.ReedMuller.LDE.GridPoint (primeCubeGrid q k hcap) m)
    (x : Fin m → ZMod q) :
    primeGridIndicatorValue q k m (primeVectorBits node.val) (primeVectorBits x) =
      (MvPolynomial.eval x
        (PCP.DHK.ReedMuller.LDE.gridPointIndicator (primeCubeGrid q k hcap) node)).val := by
  have hfactor (i : Fin m) :
      primeLagrangeValue q k (primeCoordinateValue q (primeVectorBits node.val) i.val)
        (primeCoordinateValue q (primeVectorBits x) i.val) =
      (Polynomial.eval (x i) (Lagrange.basis (primeCubeGrid q k hcap) id (node i).val)).val := by
    rw [primeCoordinateValue_encode, primeCoordinateValue_encode]
    let a := (primeCubeGridEquiv q k hcap).symm (node i)
    have ha : a.val = (node i).val.val := rfl
    have hnode : (primeCubeGridEquiv q k hcap a).val = (node i).val :=
      congrArg Subtype.val ((primeCubeGridEquiv q k hcap).apply_symm_apply (node i))
    change primeLagrangeValue q k (node i).val.val (x i).val = _
    rw [← ha, primeLagrangeValue_zmod, hnode]
  have hc :
      (((∏ i : Fin m, primeLagrangeValue q k
        (primeCoordinateValue q (primeVectorBits node.val) i.val)
        (primeCoordinateValue q (primeVectorBits x) i.val)) : ℕ) : ZMod q) =
      MvPolynomial.eval x
        (PCP.DHK.ReedMuller.LDE.gridPointIndicator (primeCubeGrid q k hcap) node) := by
    rw [Nat.cast_prod, PCP.DHK.ReedMuller.LDE.eval_gridPointIndicator]
    apply Finset.prod_congr rfl
    intro i _
    rw [hfactor, ZMod.natCast_zmod_val]
  have hv := congrArg ZMod.val hc
  simpa only [primeGridIndicatorValue, ← Fin.prod_univ_eq_prod_range,
    max_eq_right (Fact.out : q.Prime).two_le, ZMod.val_natCast] using hv


end PCP.HarshaSudan
