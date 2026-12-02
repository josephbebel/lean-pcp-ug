import UniqueGames.KMS.Encoding.Runtime
import UniqueGames.KMS.Transitive.Encoding

/-!
# Edge-table encoding of the KMS game computed from the constraint scans

In the reduction of Khot–Minzer–Safra (KMS), *On Independent Sets, 2-to-2 Games and Grassmann
Graphs*, the target is the global block game `globalBlockGame` of a 3-Lin source. The finite
constraint scans (`globalBlockGameConstraintCodeFromScan`) compute a fixed-width `ConstraintCode`
for every ordered pair of its vertices. This file decodes those codes, lays them out as the
complete `V × V` edge table (vertices numbered by `Fintype.equivFin`, pairs by
`finProdFinEquiv`), and proves that the resulting bit string equals `TransitiveGame.encode` of
the bundled game. The last section decodes a fixed-width source table
(`decodeBundledThreeLinBits`) and emits this target string.

The raw output of the encoded reduction uses a different format, the biased-long-code (BLC)
conflict table. The results here are equalities of bit strings for each source; they do not
assert that the map is computed by a `Complexity.TM` or lies in `FP`.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open DKKMS
open DKKMS.ThreeLin
open ConstantRegime
open OuterPoints
open TransitiveGame
open SourceEncoding

noncomputable section

/-! ## Complete edge tables -/

/-- The complete edge table of the global block game: the encoded constraint
`globalBlockGameConstraint` of every ordered vertex pair, laid out along `finProdFinEquiv`. -/
def globalBlockGameEdgeTableBits
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin) (hell : 1 ≤ ell) :
    List Bool :=
  let α := GlobalBlockVertex I.inst ell k
  let e := Fintype.equivFin α
  encodeBlobs
    (List.ofFn fun i : Fin (Fintype.card α * Fintype.card α) =>
      encodeOptConstraint
        (globalBlockGameConstraint hthin hell
          (e.symm (finProdFinEquiv.symm i).1)
          (e.symm (finProdFinEquiv.symm i).2)))

/-- `globalBlockGameEdgeTableBits` is, by definition, `TransitiveGame.edgeTableBits` of the
bundled global block game. -/
theorem globalBlockGameEdgeTableBits_eq_edgeTableBits
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin) (hell : 1 ≤ ell) :
    globalBlockGameEdgeTableBits (k := k) I hthin hell =
      TransitiveGame.edgeTableBits
        (TransitiveGame.bundleGame
          (globalBlockGame (inst := I.inst) (ell := ell) (k := k) hthin hell)) := by
  rfl

/-- The edge table built from the scans: each entry is the decoded
`globalBlockGameConstraintCodeFromScan` code of the corresponding ordered vertex pair. -/
def globalBlockGameEdgeTableBitsFromScan
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin) (hell : 1 ≤ ell) :
    List Bool :=
  let α := GlobalBlockVertex I.inst ell k
  let e := Fintype.equivFin α
  encodeBlobs
    (List.ofFn fun i : Fin (Fintype.card α * Fintype.card α) =>
      encodeOptConstraint
        (constraintDecodeOption?
          (globalBlockGameConstraintCodeFromScan (k := k) I hthin hell
            (e.symm (finProdFinEquiv.symm i).1)
            (e.symm (finProdFinEquiv.symm i).2))))

/-- The scan-built edge table equals `globalBlockGameEdgeTableBits`: every scan code decodes to
`globalBlockGameConstraint` at the same ordered vertex pair. -/
theorem globalBlockGameEdgeTableBitsFromScan_eq
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin) (hell : 1 ≤ ell) :
    globalBlockGameEdgeTableBitsFromScan (k := k) I hthin hell =
      globalBlockGameEdgeTableBits (k := k) I hthin hell := by
  simp only [globalBlockGameEdgeTableBitsFromScan, globalBlockGameEdgeTableBits]
  apply congrArg encodeBlobs
  apply congrArg List.ofFn
  funext i
  rw [globalBlockGameConstraintCodeFromScan_eq_canonical]
  simp [globalBlockGameConstraintCode_decode]

/-! ## The target encoding -/

/-- The target bit string built from the scans: the vertex count, `2 ^ ell` and `2 ^ (ell - 1)` in
unary, then the scan-built edge table. -/
def globalBlockGameEncodingFromScan
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin) (hell : 1 ≤ ell) :
    List Bool :=
  let α := GlobalBlockVertex I.inst ell k
  wirePair (unary (Fintype.card α))
    (wirePair (unary (2 ^ ell))
      (wirePair (unary (2 ^ (ell - 1)))
        (globalBlockGameEdgeTableBitsFromScan (k := k) I hthin hell)))

/-- The scan-built target string equals `TransitiveGame.encode` of the bundled global block
game. -/
theorem globalBlockGameEncodingFromScan_eq_encode
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin) (hell : 1 ≤ ell) :
    globalBlockGameEncodingFromScan (k := k) I hthin hell =
      TransitiveGame.encode
        (TransitiveGame.bundleGame
          (globalBlockGame (inst := I.inst) (ell := ell) (k := k) hthin hell)) := by
  simp only [globalBlockGameEncodingFromScan, TransitiveGame.encode,
    TransitiveGame.bundleGame]
  rw [globalBlockGameEdgeTableBitsFromScan_eq]
  rfl

/-! ## From source bits to the target string -/

/-- Decode a fixed-width source table and emit the target string of its global block game.

The result keeps the decoded source `I` alongside the string, so that the vertex type of the
target game remains available. A bit string that does not decode to a valid source returns
`none`. -/
def globalBlockGameEncodingFromBits
    (n m ell k : ℕ) (hell : 1 ≤ ell)
    (bits : Fin (threeLinTableBitCount n m) → Bool) :
    Option (Σ _ : BundledThreeLin, List Bool) := by
  exact match decodeBundledThreeLinBits n m bits with
  | some I =>
      some ⟨I, globalBlockGameEncodingFromScan (k := k) I I.regular.thin hell⟩
  | none => none

/-- On the encoding of a source `I`, `globalBlockGameEncodingFromBits` returns `I` together with
`TransitiveGame.encode` of its bundled global block game. -/
@[simp] theorem globalBlockGameEncodingFromBits_encode
    (I : BundledThreeLin) (ell k : ℕ) (hell : 1 ≤ ell) :
    globalBlockGameEncodingFromBits I.n I.m ell k hell
        (encodeBundledThreeLinBits I) =
      some ⟨I,
        TransitiveGame.encode
          (TransitiveGame.bundleGame
            (globalBlockGame (inst := I.inst) (ell := ell) (k := k)
              I.regular.thin hell))⟩ := by
  unfold globalBlockGameEncodingFromBits
  simp only [decodeBundledThreeLinBits_encode]
  rw [globalBlockGameEncodingFromScan_eq_encode]

end
end ComputationalEncoding
end UniqueGames.KMS
