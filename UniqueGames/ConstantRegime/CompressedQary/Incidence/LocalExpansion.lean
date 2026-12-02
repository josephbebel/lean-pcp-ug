import UniqueGames.ConstantRegime.CompressedQary.Local.CrossExpansion
import UniqueGames.ConstantRegime.CompressedQary.Incidence.RawFoldedDecoder

/-!
# Incidence local cross expansion

This specializes the exact noisy two-query expansion of local cross acceptance to the route-2
incidence local value, both for folded long-code tables and for native folded raw incidence
table labels.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- Folded incidence local value as an explicit noisy equality expectation. -/
theorem incidenceFoldedCrossLocalValue_eq_avg_kernel_eqIndicator
    (ιA : SmallLabelSpace q r ≃ Fin R) (ρ : ℝ)
    (e : AffineProjectionIncidenceCompressedEdge G r)
    (t0 t1 : FoldedLongCodeTable q R) :
    incidenceFoldedCrossLocalValue (G := G) (r := r) ιA ρ e t0 t1 =
      Probability.avg (fun x : LongCodePoint q R =>
        ∑ y : LongCodePoint q R,
          longCodeKernel (q := q) (R := R) ρ x y *
            if t0.1 x =
                localQuotientTransportTable
                  (q := q) ιA (Equiv.refl (SmallLabelSpace q r)) t1.1 y
              then (1 : ℝ) else 0) := by
  unfold incidenceFoldedCrossLocalValue
  exact localQuotientCrossAcceptance_eq_avg_kernel_eqIndicator
    (q := q) (R := R) ιA (Equiv.refl (SmallLabelSpace q r)) ρ t0.1 t1.1

/-- Native folded raw incidence local value as an explicit noisy equality expectation. -/
theorem incidenceRawFoldedCrossLocalValue_eq_avg_kernel_eqIndicator
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    (e : AffineProjectionIncidenceCompressedEdge G r)
    (t0 t1 : FoldedIncidenceTableLabel (q := q) (r := r) ιA) :
    (incidenceRawFoldedCrossPairListDecoder
        (G := G) (r := r) ιA hρ0 hρ1 Dcross).localValue e t0 t1 =
      Probability.avg (fun x : LongCodePoint q R =>
        ∑ y : LongCodePoint q R,
          longCodeKernel (q := q) (R := R) ρ x y *
            if (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA t0.1) x =
                localQuotientTransportTable
                  (q := q) ιA (Equiv.refl (SmallLabelSpace q r))
                  (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA t1.1) y
              then (1 : ℝ) else 0) := by
  rw [show
      (incidenceRawFoldedCrossPairListDecoder
          (G := G) (r := r) ιA hρ0 hρ1 Dcross).localValue e t0 t1 =
        incidenceFoldedCrossLocalValue (G := G) (r := r) ιA ρ e
          (foldedIncidenceTableLabelEquiv (q := q) (r := r) ιA t0)
          (foldedIncidenceTableLabelEquiv (q := q) (r := r) ιA t1) from rfl]
  exact incidenceFoldedCrossLocalValue_eq_avg_kernel_eqIndicator
    (G := G) (r := r) ιA ρ e
    (foldedIncidenceTableLabelEquiv (q := q) (r := r) ιA t0)
    (foldedIncidenceTableLabelEquiv (q := q) (r := r) ιA t1)

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
