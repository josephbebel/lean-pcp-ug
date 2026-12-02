import Grassmann.Pseudorandom.FinePartition.FullA2.Coordinates

/-!
# Decomposition of the full coefficient space for Lemma A.2

In Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006), §5.3, Lemma A.2 of Appendix A is applied to the `a`, `y`, `z` coordinates of form
(18). The full form-(18) coefficient space splits into its core coordinates `v, p, u, q, w` and
these three blocks. This file shows that the reassociation `fullVariableCoreThreeWayEquiv` used
by the Lemma A.2 basis is the core projection together with the three-way `a, y, z` projection.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The reassociation `fullVariableCoreThreeWayEquiv` is the core projection together
with the three-way `a, y, z` projection. -/
theorem FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv_apply
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv A U x =
      (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U x,
        NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x)) := by
  apply Prod.ext
  · ext j
    simp [FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv,
      Basis26.reassociateCoreThreeWayFinsuppEquiv,
      NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection]
  · apply Prod.ext
    · apply Prod.ext
      · ext j
        rw [NormalForm.Assembly.generatedFactor_firstThreeA2CoordinateEquiv_apply_a,
          NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_a]
        simp [FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv,
          Basis26.reassociateCoreThreeWayFinsuppEquiv]
      · ext j
        rw [NormalForm.Assembly.generatedFactor_firstThreeA2CoordinateEquiv_apply_y,
          NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_tail]
        simp [FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv,
          Basis26.reassociateCoreThreeWayFinsuppEquiv]
    · ext j
      rw [NormalForm.Assembly.generatedFactor_firstThreeA2CoordinateEquiv_apply_z,
        NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_tail]
      simp [FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv,
        Basis26.reassociateCoreThreeWayFinsuppEquiv]

end Grassmann.Pseudorandom
