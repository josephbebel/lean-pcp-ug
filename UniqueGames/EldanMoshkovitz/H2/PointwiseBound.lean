import UniqueGames.EldanMoshkovitz.H1.PointwiseBound
import UniqueGames.EldanMoshkovitz.ProjectedHermite.CanonicalPolynomial

/-!
# Dimension-uniform pointwise bound for the canonical `h₂` polynomial

The one-slab term `h₂` of Proposition 6.2.1 of Eldan–Moshkovitz (*Reduction From Non-Unique
Games To Boolean Unique Games*) is governed by `canonicalH2Polynomial`, an equatorial average of
the full projected Hermite kernel. The bound `exists_abs_projectedHermiteKernel_le` (symmetric
idempotent contraction and finite-sum Cauchy–Schwarz), applied for each equatorial direction,
bounds it without expanding the polynomial's coefficients.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators Finset MeasureTheory Matrix
open Gaussian.Hermite

noncomputable section

/-- The evaluation of `canonicalH2Polynomial l m` at `(a, b, c)`, for distinct axes `l ≠ m`, is
bounded by `C · ((a² + N + 1)^k)^{1/2} · ((b² + c² + N + 1)^k)^{1/2}` for every `N > 0`, with
`C > 0` depending only on `k`. -/
theorem exists_abs_eval_canonicalH2Polynomial_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N →
      ∀ (l m : Fin (N + 1)), l ≠ m → ∀ a b c : ℝ,
      |MvPolynomial.eval (canonicalCoordinates a b c)
          (canonicalH2Polynomial (k := k) l m)| ≤
        C * Real.sqrt ((a ^ 2 + (N + 1 : ℕ)) ^ k) *
          Real.sqrt (((b ^ 2 + c ^ 2) + (N + 1 : ℕ)) ^ k) := by
  obtain ⟨C, hC, hkernel⟩ := exists_abs_projectedHermiteKernel_le k
  refine ⟨C, hC, ?_⟩
  intro N hN l m hlm a b c
  let X : ℝ := (a ^ 2 + (N + 1 : ℕ)) ^ k
  let Y : ℝ := ((b ^ 2 + c ^ 2) + (N + 1 : ℕ)) ^ k
  have hpoint (θ : Fin (N + 1) → ℝ) (hθ : θ ⬝ᵥ θ = 1) :
      |∑ I : Fin k → Fin (N + 1),
          applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (canonicalAxisVector l a)) I *
            applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (canonicalPlaneVector l m b c)) I| ≤
        C * Real.sqrt X * Real.sqrt Y := by
    have h := hkernel (projPerpMatrix θ)
      (canonicalAxisVector l a) (canonicalPlaneVector l m b c)
      (transpose_projPerpMatrix θ) (projPerpMatrix_mul_self hθ)
    have haxis :
        (∑ i : Fin (N + 1), canonicalAxisVector l a i ^ 2) = a ^ 2 :=
      sum_sq_canonicalAxisVector l a
    have hplane :
        (∑ i : Fin (N + 1), canonicalPlaneVector l m b c i ^ 2) =
          b ^ 2 + c ^ 2 :=
      sum_sq_canonicalPlaneVector l m hlm b c
    simpa [X, Y, haxis, hplane] using h
  rw [eval_canonicalH2Polynomial hN l m hlm]
  have hbound : ∀ᵐ θ ∂(equatorialLaw N l),
      ‖∑ I : Fin k → Fin (N + 1),
          applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (canonicalAxisVector l a)) I *
            applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (canonicalPlaneVector l m b c)) I‖ ≤
        C * Real.sqrt X * Real.sqrt Y := by
    filter_upwards [ae_equatorialLaw_dotProduct_self N hN l] with θ hθ
    simpa [Real.norm_eq_abs] using hpoint θ hθ
  have hint := norm_integral_le_of_norm_le_const hbound
  simpa [Real.norm_eq_abs, X, Y] using hint

end

end UniqueGames.EldanMoshkovitz
