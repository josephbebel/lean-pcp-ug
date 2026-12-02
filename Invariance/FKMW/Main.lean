import Invariance.FKMW.Cutoff.Core
import Invariance.FKMW.Lipschitz.Endgame
import Invariance.FKMW.ParameterChoice.Basic
import Invariance.FKMW.ParameterChoice.Endgame
import Invariance.FKMW.Centering.Endgame
import Invariance.FKMW.Theorem.Tex

/-!
# Main slice invariance theorem: assembly

The import point for the main invariance theorem (Theorem 5.8) of Filmus, Kindler, Mossel and
Wimmer, *Invariance principle on the slice*.

The proof is split across the imported modules:
- `Invariance.FKMW.Cutoff.Core`: Gaussian factorization and the abstract cutoff inequality.
- `Invariance.FKMW.Lipschitz.Endgame`: the final estimates for Lipschitz test functions under
  slice-influence bounds.
- `Invariance.FKMW.ParameterChoice.Basic`: smoothing indices, radius bounds, and kernel
  estimates.
- `Invariance.FKMW.ParameterChoice.Endgame`: choice of the truncation height and the remaining
  parameters.
- `Invariance.FKMW.Centering.Endgame`: the reduction to `avg f = 0` by centering `f`.
- `Invariance.FKMW.Theorem.Tex`: states `Invariance.FKMW.thm_invariance`.
-/
