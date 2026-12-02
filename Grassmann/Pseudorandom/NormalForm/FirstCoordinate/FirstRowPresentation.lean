import Grassmann.Pseudorandom.NormalForm.FirstCoordinate.FirstRowRankCoordinates

/-!
# The block-ordered physical first row

The physical M1 basis is presented on the paper's `Fin i` source in the order
used by Lemma 3.20: translated prefix, static tail, shared block, and private
block.  This is a genuine presentation of the physical M1 rowspace, not an
abstract cardinality-only reindexing of its semantic blocks.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
variable (construction : CompleteBasis26 A)
variable (hnormal : ∀ missing,
  (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)

/-- One block-ordered M1 basis vector in simultaneous basis-(26) coordinates. -/
noncomputable def CompleteBasis26.orderedFirstRowVector
    (index : construction.FirstLemma320Index hnormal) :
    construction.AmbientIndex → F2 :=
  construction.ambientCoordinateEquiv
    (construction.firstLemma320Basis hnormal index : GeneratedAmbient A)

/-- The physical M1 row on the paper source, with its four semantic blocks preserved. -/
noncomputable def CompleteBasis26.orderedFirstFinRow :
    FullRowRankMap (Fin i) construction.AmbientIndex :=
  FullRowRankMap.ofRows
    (fun row => construction.orderedFirstRowVector hnormal
      ((construction.firstLemma320SourceEquiv hnormal).symm row))
    (((construction.firstLemma320Basis hnormal).linearIndependent.map'
        (Assembly.generatedFactorRowSpace A 0).subtype (Submodule.ker_subtype _)).map'
      construction.ambientCoordinateEquiv.toLinearMap (by simp) |>.comp
        (construction.firstLemma320SourceEquiv hnormal).symm
        (construction.firstLemma320SourceEquiv hnormal).symm.injective)

end

end Grassmann.Pseudorandom.NormalForm.Generated
