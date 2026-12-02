import UniqueGames.KMS.Encoding.GameOutput
import UniqueGames.KMS.Reduction

/-!
# Target encoding of the copied KMS reduction

`UniqueGames.KMS.Encoding.GameOutput` identifies the target-game encoding for one bundled 3-Lin
source. The reduction of Khot–Minzer–Safra (KMS) first takes `max k m₀` disjoint copies of the
source, so this file states the same identification for the global block game of an arbitrary
finite 3-Lin instance (`globalBlockGameEncodingOfInst`) and, in particular, for the target of
`Reduction.kmsMap_of_copyCount` (`kmsMapOfCopyCountEncoding_eq_encode`). It does not claim that
the map is computed by a fixed-control machine or lies in `FP`.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open DKKMS
open DKKMS.ThreeLin
open ConstantRegime
open OuterPoints
open TransitiveGame
open SourceBlowup
open Reduction
open Boolean

noncomputable section

/-! ## Edge tables for an arbitrary finite source instance -/

/-- The complete edge table of the KMS game attached to an arbitrary finite `3`-Lin instance. -/
def globalBlockGameEdgeTableBitsOfInst
    {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
    [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
    (inst : ThreeLin ι E) {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell) : List Bool :=
  let α := GlobalBlockVertex inst ell k
  let e := Fintype.equivFin α
  encodeBlobs
    (List.ofFn fun i : Fin (Fintype.card α * Fintype.card α) =>
      encodeOptConstraint
        (globalBlockGameConstraint hthin hell
          (e.symm (finProdFinEquiv.symm i).1)
          (e.symm (finProdFinEquiv.symm i).2)))

theorem globalBlockGameEdgeTableBitsOfInst_eq_edgeTableBits
    {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
    [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
    (inst : ThreeLin ι E) {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell) :
    globalBlockGameEdgeTableBitsOfInst (k := k) inst hthin hell =
      TransitiveGame.edgeTableBits
        (TransitiveGame.bundleGame
          (globalBlockGame (inst := inst) (ell := ell) (k := k) hthin hell)) := by
  rfl

/-- The complete target encoding for the game attached to an arbitrary finite source instance. -/
def globalBlockGameEncodingOfInst
    {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
    [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
    (inst : ThreeLin ι E) {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell) : List Bool :=
  let α := GlobalBlockVertex inst ell k
  wirePair (unary (Fintype.card α))
    (wirePair (unary (2 ^ ell))
      (wirePair (unary (2 ^ (ell - 1)))
        (globalBlockGameEdgeTableBitsOfInst (k := k) inst hthin hell)))

theorem globalBlockGameEncodingOfInst_eq_encode
    {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
    [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
    (inst : ThreeLin ι E) {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell) :
    globalBlockGameEncodingOfInst (k := k) inst hthin hell =
      TransitiveGame.encode
        (TransitiveGame.bundleGame
          (globalBlockGame (inst := inst) (ell := ell) (k := k) hthin hell)) := by
  simp only [globalBlockGameEncodingOfInst, TransitiveGame.encode,
    TransitiveGame.bundleGame]
  rw [globalBlockGameEdgeTableBitsOfInst_eq_edgeTableBits]

/-! ## The copied reduction map -/

/-- The target encoding of `kmsMap_of_copyCount`: for a regular nonempty source `I`, the encoding of
the global block game of `max k m₀` disjoint copies of `I`; otherwise the encoding of
`trivialBundledGame`. -/
def kmsMapOfCopyCountEncoding
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (I : BundledThreeLin) : List Bool :=
  let r := max k m₀
  if hI : Reduction.RegularNonempty I then
    globalBlockGameEncodingOfInst (k := k) (SourceBlowup.disjointCopy r I.inst)
      (SourceBlowup.disjointCopy_isRegular hI.1).thin hell
  else
    TransitiveGame.encode trivialBundledGame

/-- `kmsMapOfCopyCountEncoding` is `TransitiveGame.encode` of `Reduction.kmsMap_of_copyCount`. -/
theorem kmsMapOfCopyCountEncoding_eq_encode
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (I : BundledThreeLin) :
    kmsMapOfCopyCountEncoding (m₀ := m₀) (ell := ell) (k := k) hell I =
      TransitiveGame.encode (Reduction.kmsMap_of_copyCount m₀ ell k hell I) := by
  simp only [kmsMapOfCopyCountEncoding, Reduction.kmsMap_of_copyCount]
  split
  · next hI =>
      rw [globalBlockGameEncodingOfInst_eq_encode]
  · next hI =>
      rfl

end
end ComputationalEncoding
end UniqueGames.KMS
