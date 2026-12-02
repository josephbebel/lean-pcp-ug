import Slice.Basic
import Slice.Walk
import Slice.Compression.StepEnergy
import Slice.Colex.Basic
import Slice.BlockBump.AvgMinTail
import Slice.BlockBump

/-!
# Colex compression: imports only

This module contains no declarations. It imports the slice, walk, compression-energy, colex
and block-bump modules of the `Slice` toolkit and opens an empty section over them.
-/

open scoped Classical
open Finset

namespace Slice

section

variable {n r : ℕ} [DecidableEq (Fin n)]

end

end Slice
