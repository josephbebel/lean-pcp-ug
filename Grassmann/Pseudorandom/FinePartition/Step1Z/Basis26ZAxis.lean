import Grassmann.Pseudorandom.FinePartition.Step1Z.AxisReadouts
import Grassmann.Pseudorandom.Basis26.SecondRowZ.Axis
import Grassmann.Pseudorandom.Basis26.SecondRow.QRange

/-!
# Step 1 of §5.5: the `y`- and `z`-pivot shears commute

The basis-(26) coordinate map `FinePartition.SevenBlockData.fullBasis26CoordinateEquiv` applies
both the `y`- and the `z`-pivot shear of Step 1 of §5.5 of Khot–Minzer–Safra, *Pseudorandom
sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006).
`step1YAmbientShear_step1ZAmbientShear_comm` says that the two shears commute,
because each writes into the core sub-block the other's readout ignores and neither
disturbs the A.2 projection they both read.  So the two shears may be listed in either order.

By the axis lemmas collected in `Grassmann.Pseudorandom.FinePartition.Step1Z.AxisReadouts`,
the `z`-shear fixes every form-(18) axis except the `z` axis, so the readout laws on those
axes are the same as without it.  The corrected law on the `z` axis,

  `z_Ψ  ↦  a7ZFullCoordinateMap z  +  a7QFullCoordinateMap (σ z)`,

is `FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_zAxis`: the second row's
`z`-block basis-(26) readout acquires the `q` term that the paper's substitution
`z_k ↦ z_k + σ_k(q)` puts there.  This is the whole effect of the `z`-shear on the
equation-(29) `K` maps.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

namespace FinePartition.Step1

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}

/-- **The `y`- and `z`-pivot shears of Step 1 commute.**

`Φ_Y` reads the A.2 projection and writes into the core `p` block; `Φ_Z` reads
the same A.2 projection and writes into the core `q` block.  Neither write is
visible to the A.2 projection (`a2Projection_corePAxisMap`,
`a2Projection_coreQAxisMap`), so the two nilpotents annihilate each other and
both composites are `id + N_Y + N_Z`. -/
theorem step1YAmbientShear_step1ZAmbientShear_comm
    (TY :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A)
    (TZ :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    step1YAmbientShear A U TY (step1ZAmbientShear A U TZ x) =
      step1ZAmbientShear A U TZ (step1YAmbientShear A U TY x) := by
  have hY :
      step1YAmbientShear A U TY (step1ZAmbientShear A U TZ x) =
        x + step1ZAmbientNilpotent A U TZ x + step1YAmbientNilpotent A U TY x := by
    change (x + step1ZAmbientNilpotent A U TZ x) +
        step1YAmbientNilpotent A U TY (x + step1ZAmbientNilpotent A U TZ x) = _
    rw [map_add]
    have hcross :
        step1YAmbientNilpotent A U TY (step1ZAmbientNilpotent A U TZ x) = 0 := by
      simp only [step1YAmbientNilpotent, step1ZAmbientNilpotent,
        LinearMap.comp_apply]
      rw [a2Projection_coreQAxisMap]
      simp
    rw [hcross, add_zero]
  have hZ :
      step1ZAmbientShear A U TZ (step1YAmbientShear A U TY x) =
        x + step1YAmbientNilpotent A U TY x + step1ZAmbientNilpotent A U TZ x := by
    change (x + step1YAmbientNilpotent A U TY x) +
        step1ZAmbientNilpotent A U TZ (x + step1YAmbientNilpotent A U TY x) = _
    rw [map_add]
    have hcross :
        step1ZAmbientNilpotent A U TZ (step1YAmbientNilpotent A U TY x) = 0 := by
      simp only [step1YAmbientNilpotent, step1ZAmbientNilpotent,
        LinearMap.comp_apply]
      rw [a2Projection_corePAxisMap]
      simp
    rw [hcross, add_zero]
  rw [hY, hZ]
  abel

end FinePartition.Step1

end Grassmann.Pseudorandom
