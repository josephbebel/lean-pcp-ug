import Grassmann.Pseudorandom.Eq29.Routing.RowCounts

/-!
# Removed-row dimension splits

The dimension identities of §5.1 of Khot–Minzer–Safra (ECCC TR18-006) for removing the
fourwise-intersection (`H4`) and first-three-intersection (`H3`) rows from each of the four
input rows: for rows `0, 1, 2` the dimensions `g + r + dim(reduced row space)` add up to `i`,
and for the fourth row `g + dim(reduced row space) = i`.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/--
**§5.1 removed-row dimension split (rows `0,1,2`).**

For an input row `s ∈ {0,1,2}` of full row rank `i`, removing the fourwise-intersection block
(`g` rows, the `H4` rows, killed at `E₀ → E₁`) and then the first-three-intersection block
(`r` rows, the `H3` rows, killed at `E₁ → E₂`) leaves the reduced `s`-th row space
`NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A s`, so that
`g + r + dim = i`, where

* `g = Module.finrank F2 (generatedFactorFourwiseIntersection A)` and
* `r = Module.finrank F2 (generatedFactorFirstThreeIntersection A)`.

In the paper the two removed blocks "come into play at the very end" as pulled-back original
rows. The identity is read off from `NormalForm.Assembly.firstThreeQuotient_finrank_splits`.
-/
theorem Eq29.firstThreeRemovedRowSplit {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) (hs : s.val < 3) :
    Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A) +
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A s) =
      i := by
  obtain ⟨h0, h1, h2, _⟩ :=
    NormalForm.Assembly.firstThreeQuotient_finrank_splits
      A
  -- Read off the conjunct of `firstThreeQuotient_finrank_splits` for row `s`.
  interval_cases h : s.val
  · have : s = 0 := by ext; simp [h]
    subst this; omega
  · have : s = 1 := by ext; simp [h]
    subst this; omega
  · have : s = 2 := by ext; simp [h]
    subst this; omega

/--
The fourth-row (`s = 3`) removed-row dimension split.

Quotienting by the common four-wise block leaves
`NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3`
without a further first-three-intersection summand.  Unlike rows `0,1,2`,
the fourth row loses no dimension in that further quotient, by
`NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_fourth_finrank_eq`.
This is the fourth conjunct of
`NormalForm.Assembly.firstThreeQuotient_finrank_splits`. -/
theorem Eq29.fourthRemovedRowSplit {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A) +
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) =
      i := by
  have h3 :=
    (NormalForm.Assembly.firstThreeQuotient_finrank_splits
      A).2.2.2
  omega


end

end Grassmann.Pseudorandom
