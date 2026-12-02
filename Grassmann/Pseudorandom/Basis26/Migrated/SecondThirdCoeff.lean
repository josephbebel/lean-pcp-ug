import Grassmann.Pseudorandom.Basis26.Slot.M2Containment
import Grassmann.Pseudorandom.Basis26.Slot.M3Containment
import Grassmann.Pseudorandom.Basis26.Migrated.FirstCoeff

/-!
# `M₂` and `M₃` coefficient support for basis (26) on form-(18) indices

This file is part of the construction of basis (26) in Appendix A of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006). It gives the
`M₂`/`M₃` counterparts of `Grassmann.Pseudorandom.Basis26.Migrated.FirstCoeff`, for
`migratedForm18Basis` (basis (26) reindexed by the form-(18) variable names). The coordinate
transports use `Grassmann.Pseudorandom.Eq29.Routing.SecondRow` and
`Grassmann.Pseudorandom.Eq29.Routing.ThirdRow` to preserve each row's equation-(26) support
block.

For each of `M₂`, `M₃` the file proves the same statements as for `M₁`:

1. `…ambientBasis_secondCoeff_support_subset` / `…thirdCoeff_…`: the form-(18) support fact
   with the structure's own `hnormal` field, which is the `hy` premise of
   `Basis26.NormalForm.migratedForm18Basis_repr_support_subset`;
2. `…migratedSecondCoeff_support_subset` / `…migratedThirdCoeff_…`: the support fact for
   `migratedForm18Basis`, without a basis-equality hypothesis;
3. `…secondCoeff_support_subset_migrated` / `…thirdCoeff_…`: the same under
   `hb : data.form18Basis = data.migratedForm18Basis`;
4. `Basis26.readsM2Block_of_migrated` / `…M3…`: the reading properties
   `Basis26.NormalForm.ReadsM2Block` / `…ReadsM3Block`.

Together with `readsM1Block_of_migrated`, these give `ReadsMⱼBlock` for the three rows when
`form18Basis = migratedForm18Basis`. The equality is used only to transfer support from
`migratedForm18Basis` to the structure's chosen basis.
-/

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-! ### `M₂` -/

/-- The `M₂` support fact for the form-(18) ambient basis, stated with the structure's own
`hnormal` field: `Basis26.secondCoeff_support_subset` with the external `hnormal` replaced by the
`Basis26.NormalForm.hnormal` field and without the hypothesis `hb`. In this form it is the `hy`
premise of `Basis26.NormalForm.migratedForm18Basis_repr_support_subset_M2`. -/
theorem Basis26.NormalForm.ambientBasis_secondCoeff_support_subset
    (data : Basis26.NormalForm A) (x : Fin i → F2) :
    ↑(((NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup).repr
        (data.HN.coeffMap 1 x)).support) ⊆ data.M2Block := by
  rw [← Module.Basis.mem_span_image]
  rw [Basis26.NormalForm.M2Block]
  exact Basis26.secondRowSpace_le_span_secondRowBlock A data.hnormal
    (U := data.U) data.hPairDis data.hUsup
    (Basis26.secondCoeff_mem_rowSpace A data x)

/-- The `M₂` support theorem for `migratedForm18Basis`: the support of the coefficient vector
`coeffMap 1 x` lies inside the eq.-(26) `M₂` block. The renaming half is the structure field
`m2SemanticSlotsAreM2` and the coordinate half is
`Basis26.NormalForm.m2_blockTransport_subset_sourceSlots`. -/
theorem Basis26.NormalForm.migratedSecondCoeff_support_subset
    (data : Basis26.NormalForm A) (x : Fin i → F2) :
    ↑((data.migratedForm18Basis.repr (data.HN.coeffMap 1 x)).support) ⊆
      data.M2Block :=
  data.migratedForm18Basis_repr_support_subset_M2 _
    (data.ambientBasis_secondCoeff_support_subset x)

/-- `Basis26.secondCoeff_support_subset` under
`hb : data.form18Basis = data.migratedForm18Basis`. -/
theorem Basis26.secondCoeff_support_subset_migrated
    (data : Basis26.NormalForm A)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (x : Fin i → F2) :
    ↑((data.form18Basis.repr (data.HN.coeffMap 1 x)).support) ⊆ data.M2Block := by
  rw [hb]
  exact data.migratedSecondCoeff_support_subset x

/-- The `M₂` reading property `Basis26.NormalForm.ReadsM2Block` under
`hb : data.form18Basis = data.migratedForm18Basis`. -/
theorem Basis26.readsM2Block_of_migrated
    (data : Basis26.NormalForm A)
    (hb : data.form18Basis = data.migratedForm18Basis) :
    data.ReadsM2Block :=
  fun x => Basis26.secondCoeff_support_subset_migrated data hb x

/-! ### `M₃` -/

/-- The `M₃` support fact for the form-(18) ambient basis, stated with the structure's own
`hnormal` field and without the hypothesis `hb`. -/
theorem Basis26.NormalForm.ambientBasis_thirdCoeff_support_subset
    (data : Basis26.NormalForm A) (x : Fin i → F2) :
    ↑(((NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup).repr
        (data.HN.coeffMap 2 x)).support) ⊆ data.M3Block := by
  rw [← Module.Basis.mem_span_image]
  rw [Basis26.NormalForm.M3Block]
  exact Basis26.thirdRowSpace_le_span_thirdRowBlock A data.hnormal
    (U := data.U) data.hPairDis data.hUsup
    (Basis26.thirdCoeff_mem_rowSpace A data x)

/-- The `M₃` support theorem for `migratedForm18Basis`: the support of the coefficient vector
`coeffMap 2 x` lies inside the eq.-(26) `M₃` block. -/
theorem Basis26.NormalForm.migratedThirdCoeff_support_subset
    (data : Basis26.NormalForm A) (x : Fin i → F2) :
    ↑((data.migratedForm18Basis.repr (data.HN.coeffMap 2 x)).support) ⊆
      data.M3Block :=
  data.migratedForm18Basis_repr_support_subset_M3 _
    (data.ambientBasis_thirdCoeff_support_subset x)

/-- `Basis26.thirdCoeff_support_subset` under `hb : data.form18Basis = data.migratedForm18Basis`. -/
theorem Basis26.thirdCoeff_support_subset_migrated
    (data : Basis26.NormalForm A)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (x : Fin i → F2) :
    ↑((data.form18Basis.repr (data.HN.coeffMap 2 x)).support) ⊆ data.M3Block := by
  rw [hb]
  exact data.migratedThirdCoeff_support_subset x

/-- The `M₃` reading property `Basis26.NormalForm.ReadsM3Block` under
`hb : data.form18Basis = data.migratedForm18Basis`. -/
theorem Basis26.readsM3Block_of_migrated
    (data : Basis26.NormalForm A)
    (hb : data.form18Basis = data.migratedForm18Basis) :
    data.ReadsM3Block :=
  fun x => Basis26.thirdCoeff_support_subset_migrated data hb x

end

end Grassmann.Pseudorandom
