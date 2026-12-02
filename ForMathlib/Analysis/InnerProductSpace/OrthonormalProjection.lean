import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Projection onto the span of a finite orthonormal family

For a finite orthonormal family `e : ι → E` in a real inner product space, the orthogonal
projection onto its span is the explicit finite sum `P f = ∑ᵢ ⟪eᵢ, f⟫ • eᵢ` (`orthoProj`). Because
the family is finite, no completeness and no `Submodule.starProjection` are needed: each result is
a short computation from `Orthonormal.inner_right_fintype`.

The main result is the Pythagorean splitting `norm_sq_eq_orthoProj_add`,

  `‖f‖² = ‖P f‖² + ‖f − P f‖²`,

together with Parseval for the projection (`‖P f‖² = ∑ᵢ ⟪eᵢ, f⟫²`), Bessel's inequality and the
residual norm in terms of the coefficients. On the Boolean cube the same splitting is
`UniqueGames.KhotODonnell.ipV_self_eq_add`, proved directly because there the inner product is a
finite average; this file is used where the inner product is an integral, e.g. for the level-1
projection in `L²(γⁿ)` in the module `Gaussian.Hermite.Multi.Level1Projection`.
-/

namespace ForMathlib

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- The sum `∑ᵢ ⟪eᵢ, f⟫ • eᵢ`. When `e` is orthonormal (a hypothesis of every lemma below) this is
the orthogonal projection of `f` onto the span of `e`. -/
def orthoProj (e : ι → E) (f : E) : E := ∑ i, (inner ℝ (e i) f : ℝ) • e i

variable {e : ι → E}

/-- The projection has the same coefficients against the family as `f` does. -/
lemma inner_orthoProj (he : Orthonormal ℝ e) (f : E) (j : ι) :
    (inner ℝ (e j) (orthoProj e f) : ℝ) = inner ℝ (e j) f :=
  he.inner_right_fintype _ j

/-- `⟪P f, f⟫ = ∑ᵢ ⟪eᵢ, f⟫²`. This holds for every family `e`, by bilinearity alone. -/
lemma inner_orthoProj_left (f : E) :
    (inner ℝ (orthoProj e f) f : ℝ) = ∑ i, (inner ℝ (e i) f : ℝ) ^ 2 := by
  rw [orthoProj, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left]
  ring

/-- **Parseval for the projection**: `‖P f‖² = ∑ᵢ ⟪eᵢ, f⟫²`. -/
lemma norm_sq_orthoProj (he : Orthonormal ℝ e) (f : E) :
    ‖orthoProj e f‖ ^ 2 = ∑ i, (inner ℝ (e i) f : ℝ) ^ 2 := by
  have h : (inner ℝ (orthoProj e f) (orthoProj e f) : ℝ)
      = ∑ i, (inner ℝ (e i) f : ℝ) ^ 2 := by
    nth_rewrite 1 [orthoProj]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, inner_orthoProj he]
    ring
  rw [← real_inner_self_eq_norm_sq, h]

/-- The residual is orthogonal to the projection. -/
lemma inner_orthoProj_sub (he : Orthonormal ℝ e) (f : E) :
    (inner ℝ (orthoProj e f) (f - orthoProj e f) : ℝ) = 0 := by
  rw [inner_sub_right, inner_orthoProj_left]
  have h := norm_sq_orthoProj he f
  rw [← real_inner_self_eq_norm_sq] at h
  rw [h]
  ring

/-- **Pythagorean splitting**: for an orthonormal family, `‖f‖² = ‖P f‖² + ‖f − P f‖²`. -/
theorem norm_sq_eq_orthoProj_add (he : Orthonormal ℝ e) (f : E) :
    ‖f‖ ^ 2 = ‖orthoProj e f‖ ^ 2 + ‖f - orthoProj e f‖ ^ 2 := by
  have hxy : orthoProj e f + (f - orthoProj e f) = f := by abel
  calc ‖f‖ ^ 2 = ‖orthoProj e f + (f - orthoProj e f)‖ ^ 2 := by rw [hxy]
    _ = ‖orthoProj e f‖ ^ 2
          + 2 * (inner ℝ (orthoProj e f) (f - orthoProj e f) : ℝ)
          + ‖f - orthoProj e f‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖orthoProj e f‖ ^ 2 + ‖f - orthoProj e f‖ ^ 2 := by
        rw [inner_orthoProj_sub he]; ring

/-- **Bessel's inequality**: `‖P f‖² ≤ ‖f‖²`, from the Pythagorean splitting. -/
theorem norm_sq_orthoProj_le (he : Orthonormal ℝ e) (f : E) :
    ‖orthoProj e f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have h := norm_sq_eq_orthoProj_add he f
  nlinarith [sq_nonneg ‖f - orthoProj e f‖]

/-- The residual norm in terms of the coefficients: `‖f − P f‖² = ‖f‖² − ∑ᵢ ⟪eᵢ, f⟫²`. -/
theorem norm_sq_sub_orthoProj (he : Orthonormal ℝ e) (f : E) :
    ‖f - orthoProj e f‖ ^ 2 = ‖f‖ ^ 2 - ∑ i, (inner ℝ (e i) f : ℝ) ^ 2 := by
  have h := norm_sq_eq_orthoProj_add he f
  rw [norm_sq_orthoProj he] at h
  linarith

end

end ForMathlib
