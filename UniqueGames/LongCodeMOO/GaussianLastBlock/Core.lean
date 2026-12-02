import UniqueGames.LongCodeMOO.MixedPrefix.Blocks
import UniqueGames.LongCodeMOO.GaussianCoordinate.Block

/-!
# The Gaussian last-support block

Gaussian counterpart of the discrete last-support blocks of
`UniqueGames.LongCodeMOO.MixedPrefix.Blocks`: the part of the canonical Gaussian polynomial
`longCodeCanonicalGaussianPoly d h` made of the Hermite terms whose Fourier frequency has last
nonzero coordinate `i`. The selecting predicate `longCodeLastCoordBlockPred` is defined on the
discrete side.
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

/-- The Gaussian last-support block at `i`: the sum of the Hermite terms of the canonical
Gaussian polynomial whose frequency `α` satisfies `longCodeLastCoordBlockPred d i α`, i.e.
`α i ≠ 0`, `α` has degree at most `d`, and `α j = 0` for all `j > i`. -/
def longCodeCanonicalGaussianLastCoordBlock
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    (Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) → ℝ :=
  fun z =>
    Finset.sum
      (Finset.univ.filter
        (fun u : Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d) =>
          match u with
          | none => False
          | some v => longCodeLastCoordBlockPred (q := q) d i v.1.1))
      (fun u =>
        longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h u *
        hermiteNormalizedMulti (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d u) z)

end

end
end UniqueGames
