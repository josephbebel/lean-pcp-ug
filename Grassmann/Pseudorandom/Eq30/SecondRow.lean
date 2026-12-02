import Grassmann.Pseudorandom.Basis26.SecondRow.Normalization
import Grassmann.Pseudorandom.Eq30.BasisCoordinates

/-!
# The second-row representative in equation (29)

For equation (29) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006): the second common-ambient row `M₂` can be replaced,
without changing its rowspace, by a representative whose live part
(`Basis26.NormalForm.paperLiveMap`, its coordinates on the variables of `K₁, …, K₄`) is exactly
the paper's map for `K₂ = (q_{Δ₀∪Δ₁}, z_{Ψ₁}, z_{Ψ₃}, z_{Ψ₅}, z_{Ψ₇a})`, with the `σ(·)` terms
removed, composed with the source map.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

namespace MainTheorem.Eq30

/-- Equation (29), second row: in the simultaneous paper basis there is a row `C2` with the same
rowspace as the second paper row whose live map is `Basis26.SecondRow.k2Map` composed with
`Basis26.SecondRow.sourceMap`. -/
theorem exists_secondRowRepresentative
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ C2 : FullRowRankMap (Fin idx.1) (Fin data.paperDimension),
      C2.rowSpace = (data.paperRows hnormal 1).rowSpace ∧
        data.paperLiveMap C2 =
          (Basis26.SecondRow.k2Map data).comp
            (Basis26.SecondRow.sourceMap data hnormal) := by
  rcases Basis26.SecondRow.exists_normalized data hnormal with
    ⟨C2, hC2Row, hC2Live⟩
  refine ⟨data.paperRow hnormal C2, ?_, ?_⟩
  · change (data.paperRow hnormal C2).rowSpace =
      (data.paperRow hnormal (data.HN.normalForm.C 1)).rowSpace
    rw [data.paperRow_rowSpace, data.paperRow_rowSpace]
    rw [hC2Row, data.HN.normalForm.rowSpace_eq]
  · apply LinearMap.ext
    intro x
    funext live
    rw [data.paperLiveMap_paperRow_apply]
    unfold Basis26.NormalForm.physicalLiveMap
    exact congrFun (LinearMap.congr_fun hC2Live x) live

end MainTheorem.Eq30

end Grassmann.Pseudorandom
