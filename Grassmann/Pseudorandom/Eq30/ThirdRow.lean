import Grassmann.Pseudorandom.Basis26.ThirdRow.Normalization
import Grassmann.Pseudorandom.Eq30.BasisCoordinates

/-!
# Equation (29) third-row representative

In the change of variables of equation (29) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), the third row `M₃` of the common-ambient
correlation may be replaced by a full-row-rank map with the same rowspace whose live coordinates
are the `K₃` map `Basis26.ThirdRow.k3Map` read on the `K₃` source rows. Here
`K₃ = (a, (p+q)_{Δ₀∪Δ₁})` is the §7 set of variables in which `λ₃` is Fourier-expanded. This file
states that representative in the paper coordinates (`exists_thirdRowRepresentative`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

namespace MainTheorem.Eq30

/-- There is a full-row-rank map `C3` with the same rowspace as the third paper row whose live map
`data.paperLiveMap C3` is the `K₃` map composed with the restriction to the `K₃` source rows
(`Basis26.ThirdRow.sourceMap`). -/
theorem exists_thirdRowRepresentative
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ C3 : FullRowRankMap (Fin idx.1) (Fin data.paperDimension),
      C3.rowSpace = (data.paperRows hnormal 2).rowSpace ∧
        data.paperLiveMap C3 =
          (Basis26.ThirdRow.k3Map data).comp
            (Basis26.ThirdRow.sourceMap data hnormal) := by
  rcases Basis26.ThirdRow.exists_normalized data hnormal with
    ⟨C3, hC3Row, hC3Live⟩
  refine ⟨data.paperRow hnormal C3, ?_, ?_⟩
  · change (data.paperRow hnormal C3).rowSpace =
      (data.paperRow hnormal (data.HN.normalForm.C 2)).rowSpace
    rw [data.paperRow_rowSpace, data.paperRow_rowSpace]
    rw [hC3Row, data.HN.normalForm.rowSpace_eq]
  · apply LinearMap.ext
    intro x
    funext live
    rw [data.paperLiveMap_paperRow_apply]
    unfold Basis26.NormalForm.physicalLiveMap
    exact congrFun (LinearMap.congr_fun hC3Live x) live

end MainTheorem.Eq30

end Grassmann.Pseudorandom
