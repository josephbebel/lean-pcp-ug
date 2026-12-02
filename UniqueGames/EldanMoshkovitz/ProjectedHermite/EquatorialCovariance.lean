import UniqueGames.EldanMoshkovitz.ProjectedHermite.CanonicalDoublePolynomial

/-!
# Orthogonal invariance of the equatorial projected-Hermite averages

For the `h₁` and `h₂` terms of Proposition 6.2.1 of Eldan–Moshkovitz, *Reduction From Non-Unique
Games To Boolean Unique Games* (ECCC TR20-093), the slab limits produce an average over an
equator of the contracted projected Hermite tensors
`∑_I (P_{θ^⊥} H^{(k)}(a))_I (P_{θ^⊥} H^{(k)}(b))_I`, in a rotated frame.  This file shows that the
contracted sum is invariant under applying one orthogonal matrix `Q` to `a`, `b` and `θ`
(`sum_projectedHermiteKernel_integrand_mulVec_invariant`).  The invariance holds for the sum over
the full tensor index, not for individual entries.  Consequently the rotated equatorial averages
equal the evaluations of the canonical polynomials `canonicalH2Polynomial` and
`canonicalH1Polynomial`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

noncomputable section

/-! ## Orthogonal invariance of the contracted sum -/

/-- For an orthogonal `Q`, the contracted projected Hermite tensors are invariant:
`∑_I (P_{(Qθ)^⊥} H^{(k)}(Q a))_I (P_{(Qθ)^⊥} H^{(k)}(Q b))_I = ∑_I (P_{θ^⊥} H^{(k)}(a))_I
(P_{θ^⊥} H^{(k)}(b))_I`.  Only the summed expression is invariant, not the individual entries. -/
lemma sum_projectedHermiteKernel_integrand_mulVec_invariant
    {n k : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q)
    (a b θ : Fin n → ℝ) :
    (∑ I : Fin k → Fin n,
      applyTensor (projPerpMatrix (Q *ᵥ θ))
          (hermiteTensorEntry (k := k) (Q *ᵥ a)) I *
        applyTensor (projPerpMatrix (Q *ᵥ θ))
          (hermiteTensorEntry (k := k) (Q *ᵥ b)) I) =
      ∑ I : Fin k → Fin n,
        applyTensor (projPerpMatrix θ)
            (hermiteTensorEntry (k := k) a) I *
          applyTensor (projPerpMatrix θ)
            (hermiteTensorEntry (k := k) b) I := by
  have hconj :
      Q * projPerpMatrix θ * Q.transpose =
        projPerpMatrix (Q *ᵥ θ) := by
    simpa [Matrix.transpose_transpose] using
      (transpose_mul_projPerpMatrix_mul
        (Q := Q.transpose) (isCoIsometry_transpose hQ) θ)
  have hmat :
      Q.transpose * projPerpMatrix (Q *ᵥ θ) =
        projPerpMatrix θ * Q.transpose := by
    calc
      Q.transpose * projPerpMatrix (Q *ᵥ θ) =
          Q.transpose * (Q * projPerpMatrix θ * Q.transpose) := by rw [hconj]
      _ = (Q.transpose * Q) * projPerpMatrix θ * Q.transpose := by
        simp only [Matrix.mul_assoc]
      _ = projPerpMatrix θ * Q.transpose := by
        rw [mul_eq_one_comm.1 hQ, Matrix.one_mul]
  have hH (x : Fin n → ℝ) :
      hermiteTensorEntry (k := k) (Q *ᵥ x) =
        applyTensor Q.transpose (hermiteTensorEntry (k := k) x) :=
    hermiteTensorEntry_mulVec_transpose hQ x
  have hproject (x : Fin n → ℝ) :
      applyTensor (projPerpMatrix (Q *ᵥ θ))
          (hermiteTensorEntry (k := k) (Q *ᵥ x)) =
        applyTensor Q.transpose
          (applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x)) := by
    rw [hH]
    rw [applyTensor_comp]
    rw [hmat]
    rw [← applyTensor_comp]
  calc
    (∑ I : Fin k → Fin n,
      applyTensor (projPerpMatrix (Q *ᵥ θ))
          (hermiteTensorEntry (k := k) (Q *ᵥ a)) I *
        applyTensor (projPerpMatrix (Q *ᵥ θ))
          (hermiteTensorEntry (k := k) (Q *ᵥ b)) I) =
      ∑ I : Fin k → Fin n,
        applyTensor Q.transpose
            (applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (k := k) a)) I *
          applyTensor Q.transpose
            (applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (k := k) b)) I := by
      apply Finset.sum_congr rfl
      intro I hI
      rw [hproject a, hproject b]
    _ = ∑ I : Fin k → Fin n,
        applyTensor (projPerpMatrix θ)
            (hermiteTensorEntry (k := k) a) I *
          applyTensor (projPerpMatrix θ)
            (hermiteTensorEntry (k := k) b) I := by
      exact sum_mul_applyTensor_transpose_coisometry hQ _ _

/-- Integral form of `sum_projectedHermiteKernel_integrand_mulVec_invariant`, for any measure `μ` on
the normal `θ`. -/
lemma integral_projectedHermiteKernel_integrand_mulVec_invariant
    {n k : ℕ} (μ : Measure (Fin n → ℝ))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q)
    (a b : Fin n → ℝ) :
    (∫ θ : Fin n → ℝ,
      ∑ I : Fin k → Fin n,
        applyTensor (projPerpMatrix (Q *ᵥ θ))
            (hermiteTensorEntry (k := k) (Q *ᵥ a)) I *
          applyTensor (projPerpMatrix (Q *ᵥ θ))
            (hermiteTensorEntry (k := k) (Q *ᵥ b)) I ∂μ) =
      ∫ θ : Fin n → ℝ,
        ∑ I : Fin k → Fin n,
          applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (k := k) a) I *
            applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (k := k) b) I ∂μ := by
  apply integral_congr_ae
  filter_upwards [] with θ
  exact sum_projectedHermiteKernel_integrand_mulVec_invariant hQ a b θ

/-! ## The two canonical sections -/

/-- The `h₂` equatorial average in the frame `Q`: for orthogonal `Q` and `l ≠ m`, the average over
`θ` uniform on the equator `e_l^⊥` of the contracted tensors `P_{(Qθ)^⊥} H^{(k)}` at `Q (a e_l)` and
`Q (b e_l + c e_m)` is `canonicalH2Polynomial l m` evaluated at `(a, b, c)`. -/
theorem integral_projectedHermiteKernel_one_slab_frame_eq_canonicalH2Polynomial
    {N k : ℕ} (hN : 0 < N)
    (l m : Fin (N + 1)) (hm : l ≠ m)
    (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hQ : IsCoIsometry Q) (a b c : ℝ) :
    (∫ θ : Fin (N + 1) → ℝ,
      ∑ I : Fin k → Fin (N + 1),
        applyTensor (projPerpMatrix (Q *ᵥ θ))
            (hermiteTensorEntry (k := k)
              (Q *ᵥ canonicalAxisVector l a)) I *
          applyTensor (projPerpMatrix (Q *ᵥ θ))
            (hermiteTensorEntry (k := k)
              (Q *ᵥ canonicalPlaneVector l m b c)) I
      ∂(equatorialLaw N l)) =
      MvPolynomial.eval (canonicalCoordinates a b c)
        (canonicalH2Polynomial (k := k) l m) := by
  calc
    _ = ∫ θ : Fin (N + 1) → ℝ,
        ∑ I : Fin k → Fin (N + 1),
          applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (k := k) (canonicalAxisVector l a)) I *
            applyTensor (projPerpMatrix θ)
                (hermiteTensorEntry (k := k)
                  (canonicalPlaneVector l m b c)) I
        ∂(equatorialLaw N l) :=
      integral_projectedHermiteKernel_integrand_mulVec_invariant
        (equatorialLaw N l) hQ _ _
    _ = _ := (eval_canonicalH2Polynomial hN l m hm a b c).symm

/-- The `h₁` equatorial average in the frame `Q`: for orthogonal `Q`, the average over `θ` uniform
on the codimension-two coordinate equator of the contracted tensors `P_{(Qθ)^⊥} H^{(k)}` at the
rotated canonical axis and plane vectors is `canonicalH1Polynomial` evaluated at `(a, b, c)`. -/
theorem integral_projectedHermiteKernel_two_slab_frame_eq_canonicalH1Polynomial
    {N k : ℕ} (hN : 0 < N)
    (Q : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ)
    (hQ : IsCoIsometry Q) (a b c : ℝ) :
    (∫ θ : Fin (N + 2) → ℝ,
      ∑ I : Fin k → Fin (N + 2),
        applyTensor (projPerpMatrix (Q *ᵥ θ))
            (hermiteTensorEntry (k := k)
              (Q *ᵥ canonicalAxisVector (canonicalDoubleAxisIndex N) a)) I *
          applyTensor (projPerpMatrix (Q *ᵥ θ))
            (hermiteTensorEntry (k := k)
              (Q *ᵥ canonicalPlaneVector (canonicalDoubleAxisIndex N)
                (canonicalDoublePlaneIndex N) b c)) I
      ∂(equatorialLaw2 N)) =
      MvPolynomial.eval (canonicalCoordinates a b c)
        (canonicalH1Polynomial (N := N) (k := k)) := by
  calc
    _ = ∫ θ : Fin (N + 2) → ℝ,
        ∑ I : Fin k → Fin (N + 2),
          applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (k := k)
                (canonicalAxisVector (canonicalDoubleAxisIndex N) a)) I *
            applyTensor (projPerpMatrix θ)
                (hermiteTensorEntry (k := k)
                  (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                    (canonicalDoublePlaneIndex N) b c)) I
        ∂(equatorialLaw2 N) :=
      integral_projectedHermiteKernel_integrand_mulVec_invariant
        (equatorialLaw2 N) hQ _ _
    _ = _ := (eval_canonicalH1Polynomial hN a b c).symm

end
end UniqueGames.EldanMoshkovitz
