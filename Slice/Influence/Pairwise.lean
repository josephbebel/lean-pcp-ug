import Slice.Basic
import Probability.Average.Basic

/-!
# Pairwise slice influence

The pairwise influence `Inf^s_{ij}[f] = E[(f - f^(ij))²]` of a function on the slice, where
`f^(ij)` swaps coordinates `i` and `j`, following Filmus and Mossel, *Harmonicity and invariance
on slices of the Boolean cube* (CCC 2016).
-/

namespace Slice


/-- The pairwise slice influence `Inf^s_{ij}[f] = E[(f - f^(ij))²]` (Filmus–Mossel, CCC 2016),
where `f^(ij)` swaps coordinates `i` and `j`; the summand is `0` when `i` and `j` are both in or
both out of `S`, since then the swap fixes `S`. -/
noncomputable def pairwiseSliceInfluence (f : Slice n r → ℝ) (i j : Fin n) : ℝ :=
  Probability.avg fun S =>
    if h : i ∈ S.val ∧ j ∉ S.val then
      (f S - f (Slice.swap S i h.1 j h.2))^2
    else if h : j ∈ S.val ∧ i ∉ S.val then
      (f S - f (Slice.swap S j h.1 i h.2))^2
    else
      0  
end Slice
