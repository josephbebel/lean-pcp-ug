import Grassmann.Pseudorandom.Basis26.Slot.M1Containment
import Grassmann.Pseudorandom.Basis26.FirstRowSupport.Basic

/-!
# `M₁` support facts for basis (26) on form-(18) indices

This file is part of the construction of basis (26) in Appendix A of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006).

`Basis26.NormalForm.migratedForm18Basis` is basis (26) reindexed by the form-(18) variable
names. This file states the `M₁` support of the first-row coefficient map in that basis:

1. `Basis26.NormalForm.ambientBasis_firstCoeff_support_subset`: the form-(18) support fact
   stated with the structure's own `hnormal` field instead of an external `hnormal` hypothesis.
   This is the `hy` premise of `Basis26.NormalForm.migratedForm18Basis_repr_support_subset`.
2. `Basis26.NormalForm.migratedFirstCoeff_support_subset`: the `M₁` support fact for
   `migratedForm18Basis`, with no `hb`, no `hnormal` and no set-containment side condition.
3. `Basis26.firstCoeff_support_subset_migrated`: the conclusion of
   `Basis26.firstCoeff_support_subset` under `hb : data.form18Basis = data.migratedForm18Basis`
   instead of `hb : data.form18Basis = NormalForm.ambientBasis …`.
4. `Basis26.readsM1Block_of_migrated`: the reading property `Basis26.NormalForm.ReadsM1Block`
   under the same hypothesis.

The record built in `Grassmann.Pseudorandom.Basis26.Construction` sets
`form18Basis := migratedForm18Basis`, so for it the hypothesis of (3) and (4) holds by `rfl`.
-/

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- The `M₁` support fact for the form-(18) ambient basis, stated with the structure's own
`hnormal` field.

This is `Basis26.firstCoeff_support_subset` with the external `hnormal` hypothesis replaced by
the `Basis26.NormalForm.hnormal` field and without the hypothesis `hb`: it is about
`NormalForm.ambientBasis` directly rather than about `data.form18Basis`. In this form it is the
`hy` premise of `Basis26.NormalForm.migratedForm18Basis_repr_support_subset`. -/
theorem Basis26.NormalForm.ambientBasis_firstCoeff_support_subset
    (data : Basis26.NormalForm A) (x : Fin i → F2) :
    ↑(((NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup).repr
        (data.HN.coeffMap 0 x)).support) ⊆ data.M1Block := by
  rw [← Module.Basis.mem_span_image]
  rw [Basis26.NormalForm.M1Block]
  exact Basis26.firstRowSpace_le_span_firstRowBlock A data.hnormal
    (U := data.U) data.hPairDis data.hUsup
    (Basis26.firstCoeff_mem_rowSpace A data x)

/-- The `M₁` support theorem for `migratedForm18Basis`: in basis (26) on form-(18) indices,
the support of the `M₁` coefficient vector `coeffMap 0 x` lies inside the eq. (26) `M₁` block.
No `hb`, `hnormal` or index-containment hypothesis is needed: the renaming half is the
structure field `firstRowSemanticTargetsAreM1` and the coordinate half is
`Basis26.NormalForm.m1_blockTransport_subset_slots`. -/
theorem Basis26.NormalForm.migratedFirstCoeff_support_subset
    (data : Basis26.NormalForm A) (x : Fin i → F2) :
    ↑((data.migratedForm18Basis.repr (data.HN.coeffMap 0 x)).support) ⊆
      data.M1Block :=
  data.migratedForm18Basis_repr_support_subset_M1' _
    (data.ambientBasis_firstCoeff_support_subset x)

/-- `Basis26.firstCoeff_support_subset` under `hb : data.form18Basis = data.migratedForm18Basis`.
For the record built in `Grassmann.Pseudorandom.Basis26.Construction` this hypothesis holds by
`rfl`. -/
theorem Basis26.firstCoeff_support_subset_migrated
    (data : Basis26.NormalForm A)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (x : Fin i → F2) :
    ↑((data.form18Basis.repr (data.HN.coeffMap 0 x)).support) ⊆ data.M1Block := by
  rw [hb]
  exact data.migratedFirstCoeff_support_subset x

/-- The `M₁` reading property `Basis26.NormalForm.ReadsM1Block` under
`hb : data.form18Basis = data.migratedForm18Basis`. -/
theorem Basis26.readsM1Block_of_migrated
    (data : Basis26.NormalForm A)
    (hb : data.form18Basis = data.migratedForm18Basis) :
    data.ReadsM1Block :=
  fun x => Basis26.firstCoeff_support_subset_migrated data hb x

end

end Grassmann.Pseudorandom
