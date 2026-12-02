import Grassmann.Pseudorandom.NormalForm.Blocks.Count

/-!
# Matched core-coordinate spaces

The two coordinate factors `CoreP A` and `CoreQ A` of the core block in TR18-006 §5.5 are
definitionally the same finitely supported function space.  This file records their common
dimension and their finite-dimensional instances.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The matched core coordinate factors have the same dimension. -/
theorem FinePartition.Wiring.finrank_CoreP_eq_CoreQ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2 (NormalForm.BlockCount.CoreP A) =
      Module.finrank F2 (NormalForm.BlockCount.CoreQ A) :=
  rfl

/-- The core P-coordinate space is finite-dimensional. -/
instance FinePartition.Wiring.finiteDimensional_CoreP
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    FiniteDimensional F2 (NormalForm.BlockCount.CoreP A) :=
  Module.Finite.of_basis
    (Finsupp.basisSingleOne
      (R := F2) (ι := NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A))

/-- The core Q-coordinate space is finite-dimensional. -/
instance FinePartition.Wiring.finiteDimensional_CoreQ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    FiniteDimensional F2 (NormalForm.BlockCount.CoreQ A) :=
  Module.Finite.of_basis
    (Finsupp.basisSingleOne
      (R := F2) (ι := NormalForm.BlockCount.CoreQIndex A))

end Grassmann.Pseudorandom
