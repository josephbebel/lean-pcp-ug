import Grassmann.Pseudorandom.Basis26.StaticLive
import Grassmann.Pseudorandom.Basis26.FirstRow.TargetRange

/-!
# Live coordinates of the second rowspace of basis (26)

TR18-006 (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion*), §7. This file defines the map taking a vector of the second rowspace
`rowspan(M₂)` (the rowspace of `FullRowRankMap.fourRowSpaceFactorMap A 1`) to its live
basis-(26) coefficients, those on the variables of the `K_s`, and shows that the range of the
equation-(29) map of `K₂ = (q_{Δ₀∪Δ₁}, z_{Ψ₁}, z_{Ψ₃}, z_{Ψ₅}, z_{Ψ₇a})` is the coordinate
subspace supported on its seven target blocks (`mem_range_eq29ClearedK2Map_iff`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The live basis-(26) coefficient map restricted to the second rowspace, the rowspace of
`FullRowRankMap.fourRowSpaceFactorMap A 1`. -/
noncomputable def Basis26.Source.basis26SecondRowLiveMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis) :
    (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace →ₗ[F2]
      (source.simultaneousLiveIndex → F2) :=
  (source.basis26LiveCoordinateMap A hnormal hUsup).domRestrict
    (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace

/-- A vector lies in the range of the `K₂` map if and only if it vanishes off the seven target
blocks of `K₂` (the image of `eq29ClearedK2Target`). -/
theorem mem_range_eq29ClearedK2Map_iff
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (x : CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1 → F2) :
    x ∈ LinearMap.range
        (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1) ↔
      ∀ c, (∀ k, eq29ClearedK2Target
        (sigma2 := sigma2) (sigma4 := sigma4) (phi6 := phi6) k ≠ c) →
        x c = 0 := by
  classical
  apply mem_range_of_coordinateReadback_iff
  · intro w k
    calc
      _ = dualFrequencyAction
          (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
            psi7a d0Right delta1) w
          (eq29ClearedK2Target
            (sigma2 := sigma2) (sigma4 := sigma4) (phi6 := phi6) k) :=
        congrFun (dualFrequencyAction_eq_linearMap_apply _ w).symm _
      _ = w k :=
        dualFrequencyAction_eq29ClearedK2Map_target
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 w k
  · intro w c hc
    calc
      _ = dualFrequencyAction
          (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
            psi7a d0Right delta1) w c :=
        congrFun (dualFrequencyAction_eq_linearMap_apply _ w).symm c
      _ = 0 :=
        dualFrequencyAction_eq29ClearedK2Map_eq_zero_of_not_target
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 w c hc

end Grassmann.Pseudorandom
