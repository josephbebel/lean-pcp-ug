import Slice.Harmonic.Dunkl.LastTwoCoeff
import Slice.Harmonic.Dunkl.FilmusUniqueness
import Boolean.Polynomial.Permute
import Slice.Basic
open Slice.MultilinearPoly
open Finset

namespace Invariance.FKMW
open Slice Boolean

open BigOperators
open FilmusUniqueness

variable {m : ℕ}

/-!
# Coefficient-difference polynomials for a pair of coordinates

For a multilinear polynomial `p` in `m + 2` variables and coordinates `i ≠ j`, `bcTwo p i j` is the
polynomial in `m` variables whose coefficient at `T` is `p̂(T ∪ {j}) - p̂(T ∪ {i})`, the remaining
`m` coordinates being relabelled by `permToLastTwo i j`. It is `bcLastTwo` applied after moving `i`
and `j` to the last two positions.
-/

section BcTwo

variable [DecidableEq (Fin (m + 2))]

/-- A permutation of `Fin (m + 2)` sending `i` to `secondLast m` and `j` to `last m` (for `i ≠ j`;
see `permToLastTwo_apply_left` and `permToLastTwo_apply_right`). -/
noncomputable def permToLastTwo (i j : Fin (m + 2)) : Equiv.Perm (Fin (m + 2)) := by
  classical
  exact FilmusUniqueness.sendPairToLastTwo m i j

/-- The coefficient-difference polynomial for coordinates `i, j`: `bcLastTwo` of `p` after
permuting by `permToLastTwo i j`, so its coefficient at `T` is the coefficient of `p` at
`T ∪ {j}` minus that at `T ∪ {i}` (see `bcTwo_coeff`). -/
noncomputable def bcTwo (p : MultilinearPoly (m + 2)) (i j : Fin (m + 2)) :
    MultilinearPoly m := by
  classical
  exact bcLastTwo m (MultilinearPoly.permute (permToLastTwo (m := m) i j) p)

lemma permToLastTwo_apply_left (i j : Fin (m + 2)) (hij : i ≠ j) :
    permToLastTwo (m := m) i j i = secondLast m := by
  classical
  simpa [permToLastTwo] using
    (FilmusUniqueness.sendPairToLastTwo_apply_left (n := m) i j hij)

lemma permToLastTwo_apply_right (i j : Fin (m + 2)) (hij : i ≠ j) :
    permToLastTwo (m := m) i j j = last m := by
  classical
  simpa [permToLastTwo] using
    (FilmusUniqueness.sendPairToLastTwo_apply_right (n := m) i j hij)

/-- `bcTwo p i j` evaluated at the indicator vector of `T` is the difference of the evaluations of
the permuted polynomial at the indicator vectors of `T ∪ {last m}` and `T ∪ {secondLast m}`. -/
lemma bcTwo_eval_indicatorVec (p : MultilinearPoly (m + 2))
    (i j : Fin (m + 2)) (T : Finset (Fin m)) :
    (bcTwo (p := p) i j).eval (indicatorVec T) =
      (MultilinearPoly.permute (permToLastTwo (m := m) i j) p).eval
          (indicatorVec (insert (last m) (castSucc2Finset m T))) -
        (MultilinearPoly.permute (permToLastTwo (m := m) i j) p).eval
          (indicatorVec (insert (secondLast m) (castSucc2Finset m T))) := by
  classical
  simpa [bcTwo] using
    (bcLastTwo_eval_indicatorVec (n := m) (p := MultilinearPoly.permute
      (permToLastTwo (m := m) i j) p) (T := T))

@[simp] lemma bcTwo_coeff (p : MultilinearPoly (m + 2))
    (i j : Fin (m + 2)) (S : Finset (Fin m)) :
    (bcTwo (p := p) i j).coeff S =
      (MultilinearPoly.permute (permToLastTwo (m := m) i j) p).coeff
        (insert (last m) (castSucc2Finset m S)) -
      (MultilinearPoly.permute (permToLastTwo (m := m) i j) p).coeff
        (insert (secondLast m) (castSucc2Finset m S)) := by
  classical
  simp [bcTwo]

end BcTwo

end Invariance.FKMW
