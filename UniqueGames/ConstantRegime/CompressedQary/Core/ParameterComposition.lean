import UniqueGames.ConstantRegime.CompressedQary.Incidence.TwoSidedStitching

/-!
# Parameter composition for the compressed q-ary verifier

This file contains the arithmetic layer used by the final compressed route: an ordinary outer
soundness target of order `δ / N^2` closes the two-sided incidence decoder budget.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/--
If an ordinary outer soundness parameter is at most `δ / (4 N^2)`, then the two-sided stitching
outer contribution `N^2 * s` fits in the `δ / 4` budget.
-/
theorem square_outerSound_budget_of_le_div
    {N : ℕ} {s δ : ℝ}
    (hN : 0 < N)
    (hs_le : s ≤ δ / (4 * (N : ℝ)^2)) :
    (N : ℝ)^2 * s ≤ δ / 4 := by
  have hN_pos : 0 < (N : ℝ) := by
    exact_mod_cast hN
  have hN_sq_pos : 0 < (N : ℝ)^2 := by
    positivity
  have hmul :
      (N : ℝ)^2 * s ≤
        (N : ℝ)^2 * (δ / (4 * (N : ℝ)^2)) :=
    mul_le_mul_of_nonneg_left hs_le (le_of_lt hN_sq_pos)
  have hright :
      (N : ℝ)^2 * (δ / (4 * (N : ℝ)^2)) = δ / 4 := by
    field_simp [ne_of_gt hN_sq_pos]
  exact hmul.trans_eq hright

/--
Task-IV parameter-choice form of the two-sided incidence soundness theorem.

The outer reduction only needs to provide ordinary soundness
`s ≤ δ / (4 * N^2)`, where
`N = ceil (1 / (incidenceExplainerDensity * η)) + 1` is the one-sided stitching list
size.  This theorem converts that ordinary bound into the `N^2 * s ≤ δ/4` budget used by
`incidencePairDecoder_value_le_delta_twoSided_budget`.
-/
theorem incidencePairDecoder_value_le_delta_twoSided_of_outerSound_le_div_square
    {Table Patch : Type*}
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        Table
        (AffineProjectionIncidenceCompressedEdge G r))
    (left right : AffineProjectionIncidenceCompressedEdge G r → Patch)
    (ℓ : Patch → Table)
    {η s δ : ℝ}
    (hη0 : 0 < η)
    (hτδ : Dloc.tau ≤ δ / 4)
    (hηδ : η ≤ δ / 4)
    (hs0 : 0 ≤ s)
    (hOuterSmall :
      s ≤
        δ /
          (4 *
            ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2))
    (hOuter :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    [Nonempty (QuotientPatch q G.b r)]
    [Nonempty (AffineProjectionIncidenceCompressedEdge G r)] :
    Dloc.compressedValue
      (uniformWeight (G := G) (r := r))
      left right ℓ ≤ δ := by
  let N : ℕ := Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1
  have hN_pos : 0 < N := by
    dsimp [N]
    exact Nat.succ_pos _
  have houterBudget :
      ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s ≤
        δ / 4 := by
    simpa [N] using
      square_outerSound_budget_of_le_div (N := N) (s := s) (δ := δ) hN_pos hOuterSmall
  exact incidencePairDecoder_value_le_delta_twoSided_budget
    (G := G) Dloc left right ℓ hη0 hτδ hηδ hs0 houterBudget hOuter

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
