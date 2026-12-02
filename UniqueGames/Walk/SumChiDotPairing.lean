import Boolean.FiniteGroup.Cayley
import UniqueGames.Walk.DotPairingNondegenerate

import Mathlib.Data.Fintype.Pi

/-!
# Character sum for the dot-product pairing

The generic character-sum lemma `sum_chi` specialized to the dot-product pairing `dotPairing` on a
finite function space `ι → F2`, with the nondegeneracy hypothesis discharged by
`dotPairing_flip_nondegenerate`.
-/

namespace UniqueGames
section
open Boolean

open scoped BigOperators

noncomputable section

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthogonality of characters for the dot-product pairing: the sum over `r : ι → F2` of
`chi dotPairing r z` is `|ι → F2|` when `z = 0` and `0` otherwise. -/
lemma sum_chi_dotPairing (z : ι → F2) :
    (∑ r : (ι → F2), chi (dotPairing (ι := ι)) r z)
      =
    if z = 0 then (Fintype.card (ι → F2) : ℝ) else 0 := by
  classical
  simpa using
    (sum_chi (B := dotPairing (ι := ι)) (G := (ι → F2))
      (hB := dotPairing_flip_nondegenerate (ι := ι)) z)

end

end

end
end UniqueGames
