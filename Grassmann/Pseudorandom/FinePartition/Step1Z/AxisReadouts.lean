import Grassmann.Pseudorandom.FinePartition.Step1Z.PivotAbsorption
import Grassmann.Pseudorandom.Basis26.ThirdRow.ACoordinates
import Grassmann.Pseudorandom.Basis26.FirstRow.YRange
import Grassmann.Pseudorandom.Basis26.FirstRow.PrivateRange
import Grassmann.Pseudorandom.Basis26.FirstRow.PureLeftCoordinates
import Grassmann.Pseudorandom.Basis26.SecondRow.QCoordinates
import Grassmann.Pseudorandom.Basis26.SecondRowZ.Coordinates
import Grassmann.Pseudorandom.Basis26.SecondRowZ.Axis
import Grassmann.Pseudorandom.Basis26.SecondRow.PureRightA2

/-!
# Step 1 of §5.5: the `z`-pivot shear on the form-(18) coordinate axes

This module imports the lemmas computing the Step-1 `z`-pivot shear of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), §5.5, on
each form-(18) coordinate axis; it contains no declarations of its own.

The shear `Φ_Z = id + coreQAxisMap ∘ T ∘ a2Projection` reads
only the `Z` tail coordinate of the A.2 projection and writes only into the core
`q` block.  Consequently, of the form-(18) coordinate axes it moves only the `z` axis:

| axis | `Φ_Z` |
|---|---|
| `a` (`Basis26.fullAAxisMap`) | fixed: no `Z` coordinate |
| `y` (`Basis26.fullYAxisMap`) | fixed: no `Z` coordinate |
| pure-right `w` | fixed: no `Z` coordinate |
| `p`, `q`, `u`, `v` (core), pure-left | fixed: zero A.2 projection |
| `z` (`Basis26.fullZAxisMap`) | `z ↦ z + fullQAxisMap (T z)` |

The entries (other than `v`, which has no lemma of its own) are the lemmas
`FinePartition.Step1.step1ZAmbientShear_apply_aAxis`,
`…_apply_yAxis`, `…_apply_pureRightAxis`, `…_apply_pAxis`, `…_apply_qAxis`,
`…_apply_pureLeftAxis` and `…_apply_zAxis`.  So every basis-(26) readout law proved by
decomposing along these axes is unchanged except the one for the `z` axis, which is the second
row's `z_Ψ` block.  The `y`-pivot shear behaves in the same way, with only
`Basis26.fullYAxisMap` moving
(`FinePartition.Step1.step1YAmbientShear_apply_pureLeftAxis`,
`…_apply_aAxis`, `…_apply_pureRightAxis` and the `y`-axis computation in the module
`Grassmann.Pseudorandom.Basis26.FirstRowSupport.K1Support`).
-/
