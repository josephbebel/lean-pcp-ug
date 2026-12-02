import Slice.YoungBasis.Basic
import Invariance.FKMW.Influence.Coeff.Basic
import Slice.Harmonic.Dunkl.LastTwoCoeff
import Slice.PermAction
import Slice.Influence.Coordinate
import Slice.Influence.Pairwise
open Slice.MultilinearPoly
open Finset

/-!
# Swap differences on the slice

For a multilinear polynomial `p` in `n + 2` variables, `swapDiffLastTwo p` is the function on
`Slice n (r - 1)` sending `T` to `p(1_{T ∪ {secondLast}}) - p(1_{T ∪ {last}})`, the change of
`restrictSlice p` under swapping the last two coordinates. It equals `-bcLastTwo p` evaluated at
`1_T` (`swapDiffLastTwo_eq_bcLastTwo_eval`). It is used in
`Invariance.FKMW.Influence.PairwiseLastTwoBridge` to express pairwise slice influences through
`bcLastTwo`, part of the coefficient bounds for Lemma 5.4 of Filmus–Kindler–Mossel–Wimmer.
-/

namespace Invariance.FKMW
open Boolean Slice

open BigOperators

section LastTwo

variable {n r : ℕ} [DecidableEq (Fin (n + 2))]

/-! ### Swap‑difference on the last two coordinates -/

/-- The swap difference on the last two coordinates: for `T : Slice n (r - 1)`, the value of
`restrictSlice p` at `T ∪ {secondLast n}` minus its value at `T ∪ {last n}`. -/
noncomputable def swapDiffLastTwo (p : MultilinearPoly (n + 2)) (hr : 0 < r) :
    Slice n (r - 1) → ℝ :=
  fun T =>
    restrictSlice (n := n + 2) (r := r) p (liftSliceSecondLast (n := n) (r := r) hr T) -
      restrictSlice (n := n + 2) (r := r) p (liftSliceLast (n := n) (r := r) hr T)

lemma swapDiffLastTwo_eq_bcLastTwo_eval (p : MultilinearPoly (n + 2)) (hr : 0 < r)
    (T : Slice n (r - 1)) :
    swapDiffLastTwo (n := n) (r := r) p hr T =
      - (bcLastTwo n p).eval (indicatorVec T.1) := by
  classical
  simp [swapDiffLastTwo, restrictSlice, liftSliceSecondLast, liftSliceLast,
    bcLastTwo_eval_indicatorVec, sub_eq_add_neg, add_comm]

end LastTwo

end Invariance.FKMW
