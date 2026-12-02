import UniqueGames.ConstantRegime.CompressedQary.Incidence.RawFoldedDecoder

/-!
# Size bounds for native folded incidence table labels

The folded raw table alphabet is a subtype of the incidence sampler's native table-label space, so
it inherits the same cardinality upper bound.
-/

namespace UniqueGames.ConstantRegime
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- Folded raw incidence table labels are no larger than the raw incidence table alphabet. -/
theorem foldedIncidenceTableLabel_card_le_raw
    (ιA : SmallLabelSpace q r ≃ Fin R) :
    Fintype.card (FoldedIncidenceTableLabel (q := q) (r := r) ιA) ≤
      Fintype.card (AffineProjectionIncidenceTableLabel q r) := by
  exact Fintype.card_subtype_le _

/-- Polynomial/exponential form of the folded raw incidence table-label bound. -/
theorem foldedIncidenceTableLabel_card_le
    (ιA : SmallLabelSpace q r ≃ Fin R) :
    Fintype.card (FoldedIncidenceTableLabel (q := q) (r := r) ιA) ≤
      q ^ (q ^ (q ^ r)) := by
  calc
    Fintype.card (FoldedIncidenceTableLabel (q := q) (r := r) ιA) ≤
        Fintype.card (AffineProjectionIncidenceTableLabel q r) :=
      foldedIncidenceTableLabel_card_le_raw (q := q) (r := r) ιA
    _ = q ^ (q ^ (q ^ r)) := incidenceTableLabel_card q r

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
