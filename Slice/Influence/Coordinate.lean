import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Slice.Basic
import Slice.Influence.Pairwise

/-!
# Slice influence of a coordinate

The slice influence of coordinate `i`, the average of the pairwise influences
`Inf^s_{ij}` over `j`, following Filmus and Mossel, *Harmonicity and invariance on slices of the
Boolean cube* (CCC 2016).
-/

namespace Slice


open scoped BigOperators

/-- The slice influence of coordinate `i`: `Inf^s_i[f] = (1/n) ∑_j Inf^s_{ij}[f]`
(Filmus–Mossel, CCC 2016). -/
noncomputable def sliceInfluence (f : Slice n r → ℝ) (i : Fin n) : ℝ :=
  (1 / n) * ∑ j : Fin n, pairwiseSliceInfluence f i j
end Slice
