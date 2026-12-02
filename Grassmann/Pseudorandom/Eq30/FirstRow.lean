import Grassmann.Pseudorandom.Basis26.FirstRow.Normalization
import Grassmann.Pseudorandom.Eq30.BasisCoordinates

/-!
# First-row representative for equation (29)

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), §7. The first row `M₁`, written in the common
ambient coordinates of basis (26) (`data.paperRows hnormal 0`), can be replaced, without changing
its row space, by a representative whose live coefficient map (its coefficients on the live
coordinates, the `K` variables that are Fourier-expanded) is the paper's `K₁` map composed with
the first-row source map.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

namespace MainTheorem.Eq30

/-- Equation (29), first row: in the simultaneous paper basis there is a full-row-rank map `C1`
with the same row space as `data.paperRows hnormal 0` whose live map is
`(Basis26.FirstRow.k1Map data).comp (Basis26.FirstRow.sourceMap data)`. -/
theorem exists_firstRowRepresentative
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ C1 : FullRowRankMap (Fin idx.1) (Fin data.paperDimension),
      C1.rowSpace = (data.paperRows hnormal 0).rowSpace ∧
        data.paperLiveMap C1 =
          (Basis26.FirstRow.k1Map data).comp (Basis26.FirstRow.sourceMap data) := by
  rcases Basis26.FirstRow.exists_normalized data hnormal with
    ⟨C1, hC1Row, hC1Live⟩
  refine ⟨data.paperRow hnormal C1, ?_, ?_⟩
  · change (data.paperRow hnormal C1).rowSpace =
      (data.paperRow hnormal (data.HN.normalForm.C 0)).rowSpace
    rw [data.paperRow_rowSpace, data.paperRow_rowSpace]
    rw [hC1Row, data.HN.normalForm.rowSpace_eq]
  · apply LinearMap.ext
    intro x
    funext live
    rw [data.paperLiveMap_paperRow_apply]
    unfold Basis26.NormalForm.physicalLiveMap
    exact congrFun (LinearMap.congr_fun hC1Live x) live

end MainTheorem.Eq30

end Grassmann.Pseudorandom
