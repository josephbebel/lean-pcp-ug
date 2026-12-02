import Grassmann.Pseudorandom.Basis26.SecondRowSupport.Basic

/-!
# Second-row form-(18) live coordinates

This module defines the live coordinates (the variables of the `K` blocks that are Fourier-expanded
in §7, indexed by `CleanKVariableIndex`) of the second coefficient map `data.reprCoeffMapFun 1` (the
map of `M₂`) in the form-(18) basis, used in the equation-(30) argument of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion*, and computes their dual
frequency action. The basis-(26) counterpart is `Basis26.NormalForm.secondRowLiveCoordinates`.
-/

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

/-- The live coordinates of the second coefficient map `data.reprCoeffMapFun 1`, read in the
form-(18) basis through `data.blockSplitEquiv`. -/
noncomputable def Basis26.NormalForm.secondForm18LiveCoordinates
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin i → F2) →ₗ[F2]
      (CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 → F2) :=
  (LinearMap.funLeft F2 F2
    (fun live => data.blockSplitEquiv.symm (Sum.inr live))).comp
    (data.reprCoeffMapFun 1)

/-- The dual frequency action of the second-row form-(18) live coordinates at `live` is that of
the second coefficient map at the form-(18) coordinate
`data.blockSplitEquiv.symm (Sum.inr live)`. -/
theorem Basis26.NormalForm.dualFrequencyAction_secondForm18LiveCoordinates
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (T : Fin i → V)
    (live : CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
      data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1) :
    dualFrequencyAction data.secondForm18LiveCoordinates T live =
      dualFrequencyAction (data.reprCoeffMapFun 1) T
        (data.blockSplitEquiv.symm (Sum.inr live)) := by
  classical
  let :=
    NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype A data.U
  rw [Basis26.NormalForm.secondForm18LiveCoordinates,
    ← dualFrequencyAction_comp, dualFrequencyAction_funLeft_apply]

end

end Grassmann.Pseudorandom
