import Games.Fortification.ConcatRobust
import Games.Fortification.Concatenation
import Games.Fortification.Corollary
import Games.Fortification.Descend
import Games.Fortification.EdgeGame
import Games.Fortification.EdgeRectangle
import Games.Fortification.Fortifier
import Games.Fortification.IncidenceKernel
import Games.Fortification.NearUniform
import Games.Fortification.ParallelRepeatBridge
import Games.Fortification.PartitionBound
import Games.Fortification.Projection
import Games.Fortification.TensorPower
import Games.Fortification.TensorRecursion
import Games.Fortification.ValueStability

/-!
# Bhangale–Saptharishi–Varma–Venkat, On fortification of projection games (arXiv:1504.05556)

Imports every module of the `Games/Fortification` component, which formalizes the fortification
argument of Bhangale–Saptharishi–Varma–Venkat (BSVV): expanders are fortifiers (Lemma 2.8),
concatenating a bi-regular game with fortifiers yields a robust game (Theorem 1.6,
`isRobust_concatGame`), and robust bi-regular games satisfy the parallel-repetition bound
`val(G^k) ≤ (val(G) + ε)^k + k · ε` (after Moshkovitz, *Parallel Repetition from Fortification*).
The Lean form `value_parallelRepeat_le`, for `Game.parallelRepeat`, has `k · d` in place of
`k · ε`, where `d` bounds the per-step error `δ · |A|^j · |B|^j`.
-/
