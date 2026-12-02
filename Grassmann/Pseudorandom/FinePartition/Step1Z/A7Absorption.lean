import Grassmann.Pseudorandom.FinePartition.Step1Z.PivotAbsorption
import Grassmann.Pseudorandom.Basis26.FourthRowA7.Residual

/-!
# TR18-006 §5.5 Step 1: `A₇` after the `z`-pivot absorption

The module `Grassmann.Pseudorandom.FinePartition.Step1Z.PivotAbsorption` clears the core-`q`
readout of the chosen A.2 lift of every `z`-pivot column. The seventh of those columns is the
paper's `A₇`, and `Basis26.FourthRow.a7CoefficientLift` is by construction
(`Basis26.FourthRow.a7CoefficientLift_apply_basis`) the linear extension of exactly
those `ι₇` lifts along `S.z7CoordinateBasis`.

This file proves the paper's seventh line after Step 1,

  `A₇ = {z_k + σ(p, u) | k ∈ Ψ₇}`   (TR18-006 §5.5, after Step 1),

in the form: the whole `A₇` submodule becomes `q`-free after the
`z`-shear, `coreQProj (Φ_Z (a7AmbientLift z)) = 0` for every `z ∈ Z₇`. This is
the sentence with which TR18-006 §5.5 Step 2 opens
("Consider `A₇` and its vectors `{z_k + σ(p,u) | k ∈ Ψ₇}`"). The module
`Grassmann.Pseudorandom.Eq30.FourthSource.LiveImageVanishing` uses it at its `Ψ7b`
`Q`-head target: the `Q`-head readouts of an `A₇` lift are `H.qBasis` coefficients of
its core-`q` projection (`fullA2FineMatchedCoordinateEquiv_apply_qCoordinate`), so a
`q`-free lift has none.

The analogous statement for the `p` side is false: the `A₇`
rows keep their `σ(p, u)`, which is what makes the `Ψ7a` graph
`{z_k + p_s}` of Step 2 nontrivial. Accordingly
`FinePartition.Step1.corePProj_step1ZAmbientShear` says the `z`-shear does not
change the core-`p` readout at all.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

section

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
variable {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
variable {hPairDis :
  Disjoint
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
variable (S : FinePartition.SevenBlockData A hPairDis)
variable (H : Basis26.FinePartition A hPairDis)

/-- **TR18-006 §5.5, `A₇` after Step 1: `A₇ = {z_k + σ(p, u)}`.**

The Step-1 `z`-pivot shear makes the seventh-block lift `q`-free. Its
`Ψ7a`/`Ψ7b` split, its `σ(p)` graph and its `A₈`-normalised `p_{Δ₁}` pivot are
unchanged (`FinePartition.Step1.corePProj_step1ZAmbientShear`), so this is
exactly the paper's simplification of the `σ(·)` form on the `z`-pivot block. -/
theorem Basis26.FourthRow.coreQProj_step1ZAmbientShear_a7AmbientLift
    (z : S.z7Submodule) :
    NormalForm.BlockCount.coreQProj A U
        (FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection S H)
          (Basis26.FourthRow.a7AmbientLift A S H z)) = 0 := by
  let readout : S.z7Submodule →ₗ[F2] NormalForm.BlockCount.CoreQ A :=
    (NormalForm.BlockCount.coreQProj A U).comp
      ((FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection S H)).toLinearMap.comp
        (Basis26.FourthRow.a7AmbientLift A S H))
  have hreadout : readout = 0 := by
    apply S.z7CoordinateBasis.ext
    intro k
    simp only [readout, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.zero_apply]
    have hlift :
        Basis26.FourthRow.a7AmbientLift A S H (S.z7CoordinateBasis k) =
          ((S.a2CoefficientLift H
              (FinePartition.Step1.zPivotColumn S (Sum.inr k)) :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U
              →₀ F2) := by
      change
        ((Basis26.FourthRow.a7CoefficientLift A S H
            (S.z7CoordinateBasis k) :
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
            hPairDis) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U
            →₀ F2) = _
      rw [Basis26.FourthRow.a7CoefficientLift_apply_basis]
      rfl
    rw [hlift]
    exact FinePartition.Step1.coreQProj_step1ZAmbientShear_coefficientLift_eq_zero
      S H (Sum.inr k)
  exact LinearMap.congr_fun hreadout z

end

end Grassmann.Pseudorandom
