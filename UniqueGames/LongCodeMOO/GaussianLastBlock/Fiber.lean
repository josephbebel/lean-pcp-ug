import UniqueGames.LongCodeMOO.GaussianLastBlock.Core
import UniqueGames.LongCodeMOO.MixedPrefix.Chain

/-!
# Update invariance of Gaussian last-support blocks

Each Gaussian coordinate of the canonical witness belongs to one frequency, and each frequency
to exactly one last-support block. Updating a Gaussian coordinate whose frequency lies in the
last-support block at `i` therefore leaves the last-support block at every `j ≠ i` unchanged.
This is the update invariance used by the mixed-prefix replacement chain.
-/

namespace UniqueGames
section
open Gaussian

open scoped BigOperators
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical

noncomputable section

/-- Updating the Gaussian coordinate of a frequency `v` in the last-support block at `i` does
not change the Gaussian last-support block at any `j ≠ i`. -/
theorem longCodeCanonicalGaussianLastCoordBlock_update_of_ne_lastCoord
    {q R : ℕ} [NeZero q] (d : ℕ)
    (i j : Fin R) (hij : j ≠ i)
    (h : LongCodeRealFunc q R)
    (v : longCodeCanonicalGaussianIndex (q := q) (R := R) d)
    (hvi : longCodeLastCoordBlockPred (q := q) d i v.1.1)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) (t : ℝ) :
    longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d j h
      (Function.update z (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v) t)
      =
    longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d j h z := by
  unfold longCodeCanonicalGaussianLastCoordBlock
  refine Finset.sum_congr rfl ?_
  intro u hu
  cases u with
  | none =>
      exact False.elim (by
        simpa using (Finset.mem_filter.mp hu).2)
  | some u =>
      have huj : longCodeLastCoordBlockPred (q := q) d j u.1.1 := by
        simpa using (Finset.mem_filter.mp hu).2
      have huv : u ≠ v := by
        intro huvEq
        subst huvEq
        exact hij <| longCodeLastCoordBlockPred_unique (q := q) huj hvi
      have hcoord :
          longCodeCanonicalGaussianEquiv (q := q) (R := R) d u
            ≠ longCodeCanonicalGaussianEquiv (q := q) (R := R) d v := by
        exact fun hEq =>
          huv <| (longCodeCanonicalGaussianEquiv (q := q) (R := R) d).injective hEq
      have hherm :
          hermiteNormalizedMulti
              (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some u))
              (Function.update z (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v) t)
            =
          hermiteNormalizedMulti
              (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some u)) z := by
        unfold longCodeCanonicalGaussianMultiIndex
        unfold hermiteNormalizedMulti hermiteMulti mooSingleCoordMultiIndex
        refine congrArg (fun r =>
          r / ∏ x : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d),
            Real.sqrt
              (((if x = longCodeCanonicalGaussianEquiv (q := q) (R := R) d u then
                  longCodeDegree (q := q) (R := R) (u.1.1.1 : LongCodePoint q R)
                else 0)).factorial : ℝ)) ?_
        refine Finset.prod_congr rfl ?_
        intro x hx
        by_cases hxu : x = longCodeCanonicalGaussianEquiv (q := q) (R := R) d u
        · subst hxu
          simp [Function.update, hcoord]
        · simp [hxu, Function.update]
      simpa using congrArg
        (fun r =>
          longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some u) * r)
        hherm

end

end
end UniqueGames
