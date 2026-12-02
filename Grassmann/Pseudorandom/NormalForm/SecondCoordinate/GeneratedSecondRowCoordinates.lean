import Grassmann.Pseudorandom.NormalForm.CoordinateBases.CompleteBasis26
import Grassmann.Pseudorandom.NormalForm.SecondCoordinate.GeneratedSecondRow

/-!
# Second-row coordinates in the complete generated basis

The exact second-row span theorem is converted here into the coefficient-zero
law required by the Term2 static-frequency split.
-/

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

/-- Every physical M2 row has zero coefficient outside the exact semantic M2
support of the complete basis (26). -/
theorem CompleteBasis26.secondRow_coordinate_zero {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (construction : CompleteBasis26 A)
    (x : GeneratedAmbient A) (hx : x ∈ Assembly.generatedFactorRowSpace A 1)
    (coordinate :
      CompleteBasis26Index A construction.removedBlock construction.complement)
    (hcoordinate : ¬completeBasis26IsSecondRow A construction.removedBlock
      construction.complement coordinate) :
    construction.ambientBasis.repr x coordinate = 0 := by
  classical
  let selected := {coordinate | completeBasis26IsSecondRow
    A construction.removedBlock construction.complement coordinate}
  have hxSpan : x ∈ Submodule.span F2 (construction.ambientBasis '' selected) := by
    rw [completeBasis26SecondRow_span_eq A construction.removedBlock
      construction.presentInRow construction.omittedDisjoint
      (firstThree_completeThreeWiseQuotient_eq_bot A construction.removedBlock
        construction.tripleIntersectionVanishes)
      construction.complement construction.complement_le construction.ambientBasis
      construction.form18Quotient construction.removedQuotient construction.form18RowLaws
      construction.commonRows]
    exact hx
  have hsupp := Module.Basis.repr_support_subset_of_mem_span
    construction.ambientBasis selected hxSpan
  apply Finsupp.notMem_support_iff.mp
  intro hmem
  exact hcoordinate (hsupp hmem)

end Grassmann.Pseudorandom.NormalForm.Generated
