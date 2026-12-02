import Grassmann.BilinearForms.Characters
import Grassmann.BilinearForms.RankOne.Reindex

/-!
# Exact ruling marginals

This file proves the Fourier regrouping identity of Lemma 2.1 (Exact ruling marginals) of
"Dimension-Free Stability of Boolean Degree One on Binary Bilinear Forms Graphs": the
rank-at-most-one Fourier projection of `f` is `E f + ∑_{u ≠ 0} a_u(uᵀT)`. The nonzero rank-one
frequencies are reindexed by their unique factorization `u wᵀ` with `u`, `w` nonzero, then grouped
by the row direction `u`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators


/-- The rank-at-most-one Fourier projection `P_{≤1} f`: the Fourier expansion of `f` restricted to
the zero frequency and the nonzero rank-one frequencies. -/
def rankAtMostOneProjection {p q : ℕ} (f : MatrixSpace p q → ℝ) (T : MatrixSpace p q) : ℝ :=
  matrixFourierCoeff f 0 +
    ∑ A : NonzeroRankOneMatrix p q, matrixFourierCoeff f A.1 * matrixCharacter A.1 T

/-- The row-ruling marginal `a_u` of `f` for a nonzero row direction `u`, as a function of the row
readout `z = uᵀT`: the sum of the Fourier terms of `f` at the frequencies `u wᵀ`, `w ≠ 0`. -/
def rowRulingMarginal {p q : ℕ} (f : MatrixSpace p q → ℝ) (u : NonzeroVector p)
    (z : Fin q → F2) : ℝ :=
  ∑ w : NonzeroVector q,
    matrixFourierCoeff f (outerProduct u.1 w.1) * f2Sign (dotProduct w.1 z)

/-- The Fourier coefficient at the zero matrix is the uniform mean. -/
theorem matrixFourierCoeff_zero {p q : ℕ} (f : MatrixSpace p q → ℝ) :
    matrixFourierCoeff f 0 = Probability.avg f := by
  unfold matrixFourierCoeff
  apply Probability.avg_eq_of_const
  intro T
  simp

/--
The ruling-marginal identity of Lemma 2.1 of the stability paper: the rank-at-most-one projection
is the mean plus the sum over all nonzero row directions `u` of the marginals `a_u(uᵀT)`.
-/
theorem rankAtMostOneProjection_eq_avg_add_sum_rowRulingMarginal {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (T : MatrixSpace p q) :
    rankAtMostOneProjection f T =
      Probability.avg f +
        ∑ u : NonzeroVector p, rowRulingMarginal f u (rowReadout u.1 T) := by
  rw [rankAtMostOneProjection, matrixFourierCoeff_zero]
  congr 1
  let e := nonzeroOuterEquivRankOne p q
  calc
    (∑ A : NonzeroRankOneMatrix p q,
        matrixFourierCoeff f A.1 * matrixCharacter A.1 T) =
        ∑ pair : NonzeroVector p × NonzeroVector q,
          matrixFourierCoeff f (e pair).1 * matrixCharacter (e pair).1 T := by
      exact (Equiv.sum_comp e
        (fun A : NonzeroRankOneMatrix p q =>
          matrixFourierCoeff f A.1 * matrixCharacter A.1 T)).symm
    _ = ∑ pair : NonzeroVector p × NonzeroVector q,
        matrixFourierCoeff f (outerProduct pair.1.1 pair.2.1) *
          matrixCharacter (outerProduct pair.1.1 pair.2.1) T := by
      apply Finset.sum_congr rfl
      intro pair _
      rfl
    _ = ∑ pair : NonzeroVector p × NonzeroVector q,
        matrixFourierCoeff f (outerProduct pair.1.1 pair.2.1) *
          f2Sign (dotProduct pair.2.1 (rowReadout pair.1.1 T)) := by
      apply Finset.sum_congr rfl
      intro pair _
      rw [matrixCharacter_outerProduct]
    _ = ∑ u : NonzeroVector p, rowRulingMarginal f u (rowReadout u.1 T) := by
      rw [Fintype.sum_prod_type]
      rfl

end
end Grassmann.BilinearForms
