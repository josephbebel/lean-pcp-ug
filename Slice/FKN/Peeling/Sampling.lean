import Probability.FDist.Pi.Coordinatewise
import Probability.FDist.UniformProduct
import Slice.FKN.Peeling.Core

/-!
# Uniform sampling by removing a colour

The last-colour positions of a uniform multislice word form a uniform subset
of the prescribed size. After renumbering the complement, its remaining
colours are independent of that subset and uniform on the smaller multislice.
-/

noncomputable section

open scoped BigOperators
open Probability

namespace Slice.FKN

/-- A uniform multislice decomposes as the product of the uniform last-colour
positions and the uniform smaller multislice. -/
theorem uniform_multislice_peel {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m) :
    letI := Multislice.nonempty hsum
    letI := Multislice.nonempty (lowerColorWeights_sum hsum)
    letI := multislicePeelSet_nonempty hsum
    (FDist.uniform (Multislice m (c + 1) κ)).map (multislicePeelEquiv hsum).symm =
      (FDist.uniform (peelSetType (ι := Fin m) (α := Fin (c + 1)) (a := Fin.last c) κ)).prod
        (FDist.uniform (Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ))) := by
  let _ := Multislice.nonempty hsum
  let _ := Multislice.nonempty (lowerColorWeights_sum hsum)
  let _ := multislicePeelSet_nonempty hsum
  rw [FDist.uniform_prod]
  exact FDist.uniform_map_equiv (multislicePeelEquiv hsum).symm

/-- The last colour of a uniform multislice occupies a uniform set of the
prescribed size. -/
theorem uniform_multislice_map_lastColorSet {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m) :
    letI := Multislice.nonempty hsum
    letI := multislicePeelSet_nonempty hsum
    (FDist.uniform (Multislice m (c + 1) κ)).map multisliceLastColorSet =
      FDist.uniform (peelSetType (ι := Fin m) (α := Fin (c + 1)) (a := Fin.last c) κ) := by
  let _ := Multislice.nonempty hsum
  let _ := multislicePeelSet_nonempty hsum
  have hfirst : (fun u => ((multislicePeelEquiv hsum).symm u).1) = multisliceLastColorSet := by
    funext u
    obtain ⟨p, rfl⟩ := (multislicePeelEquiv hsum).surjective u
    simp
  rw [← hfirst, ← FDist.map_map, uniform_multislice_peel hsum, FDist.prod_map_fst]

end Slice.FKN
