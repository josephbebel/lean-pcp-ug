import UniqueGames.EldanMoshkovitz.HermiteTensor.PointwiseBound
import UniqueGames.EldanMoshkovitz.ProjectedHermite.CanonicalDoublePolynomial
import UniqueGames.EldanMoshkovitz.LowerLeakage.General

/-!
# Dimension-uniform pointwise bound for the canonical `h₁` polynomial

The finite-`ε` quadratic form of Proposition 6.2.1 of Eldan–Moshkovitz (*Reduction From
Non-Unique Games To Boolean Unique Games*) has a term `h₁`, whose integrand is the polynomial
`canonicalH1Polynomial` evaluated at canonical coordinates. This file bounds that evaluation by
`C · ((a² + N + 2)^k)^{1/2} · ((b² + c² + N + 2)^k)^{1/2}` with `C` depending only on `k`
(`exists_abs_eval_canonicalH1Polynomial_le`). The bound is used for the singular angular
remainder. The proof works with the full projected Hermite tensor: finite-sum Cauchy–Schwarz,
and the fact that contraction with a symmetric idempotent matrix does not increase the tensor
norm, reduce it to the dimension-uniform Hermite tensor norm bound
(`exists_abs_projectedHermiteKernel_le`).
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators Finset MeasureTheory Matrix
open Gaussian.Hermite

noncomputable section

/-- For a symmetric idempotent `Pm`, the contraction `∑_I (Pm·H(x))_I (Pm·H(y))_I` of the
projected degree-`k` Hermite tensors is bounded by
`C · ((‖x‖² + n)^k)^{1/2} · ((‖y‖² + n)^k)^{1/2}`, where `C > 0` depends only on `k`, not on the
dimension `n`. -/
theorem exists_abs_projectedHermiteKernel_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}
      (Pm : Matrix (Fin n) (Fin n) ℝ)
      (x y : Fin n → ℝ),
      Pm.transpose = Pm → Pm * Pm = Pm →
      |∑ I : Fin k → Fin n,
          applyTensor Pm (hermiteTensorEntry x) I *
            applyTensor Pm (hermiteTensorEntry y) I| ≤
        C * Real.sqrt (((∑ i : Fin n, x i ^ 2) + n) ^ k) *
          Real.sqrt (((∑ i : Fin n, y i ^ 2) + n) ^ k) := by
  obtain ⟨C, hC, hhs⟩ := exists_sum_hermiteTensorEntry_sq_le k
  refine ⟨C, hC, ?_⟩
  intro n Pm x y hPsym hPid
  let X : ℝ := ((∑ i : Fin n, x i ^ 2) + n) ^ k
  let Y : ℝ := ((∑ i : Fin n, y i ^ 2) + n) ^ k
  have hX : 0 ≤ X := by
    dsimp [X]
    positivity
  have hY : 0 ≤ Y := by
    dsimp [Y]
    positivity
  have hxraw :
      (∑ I : Fin k → Fin n, hermiteTensorEntry x I ^ 2) ≤ C * X := by
    simpa [X] using hhs x
  have hyraw :
      (∑ I : Fin k → Fin n, hermiteTensorEntry y I ^ 2) ≤ C * Y := by
    simpa [Y] using hhs y
  have hxproj :
      (∑ I : Fin k → Fin n, (applyTensor Pm (hermiteTensorEntry x) I) ^ 2) ≤
        C * X :=
    le_trans (sum_sq_applyTensor_le_of_symmetric_idempotent
      Pm hPsym hPid (hermiteTensorEntry x)) hxraw
  have hyproj :
      (∑ I : Fin k → Fin n, (applyTensor Pm (hermiteTensorEntry y) I) ^ 2) ≤
        C * Y :=
    le_trans (sum_sq_applyTensor_le_of_symmetric_idempotent
      Pm hPsym hPid (hermiteTensorEntry y)) hyraw
  let A : (Fin k → Fin n) → ℝ :=
    fun I => applyTensor Pm (hermiteTensorEntry x) I
  let B : (Fin k → Fin n) → ℝ :=
    fun I => applyTensor Pm (hermiteTensorEntry y) I
  have hcs :
      |∑ I : Fin k → Fin n, A I * B I| ≤
        Real.sqrt (∑ I : Fin k → Fin n, A I ^ 2) *
          Real.sqrt (∑ I : Fin k → Fin n, B I ^ 2) := by
    calc
      |∑ I : Fin k → Fin n, A I * B I| ≤
          ∑ I : Fin k → Fin n, |A I * B I| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ I : Fin k → Fin n, |A I| * |B I| := by
        simp only [abs_mul]
      _ ≤ Real.sqrt (∑ I : Fin k → Fin n, |A I| ^ 2) *
          Real.sqrt (∑ I : Fin k → Fin n, |B I| ^ 2) := by
        simpa using Real.sum_mul_le_sqrt_mul_sqrt
          (Finset.univ : Finset (Fin k → Fin n)) (fun I => |A I|) (fun I => |B I|)
      _ = Real.sqrt (∑ I : Fin k → Fin n, A I ^ 2) *
          Real.sqrt (∑ I : Fin k → Fin n, B I ^ 2) := by
        simp only [sq_abs]
  change |∑ I : Fin k → Fin n, A I * B I| ≤ _
  change (∑ I : Fin k → Fin n, A I ^ 2) ≤ C * X at hxproj
  change (∑ I : Fin k → Fin n, B I ^ 2) ≤ C * Y at hyproj
  calc
    |∑ I : Fin k → Fin n, A I * B I| ≤
        Real.sqrt (∑ I : Fin k → Fin n, A I ^ 2) *
          Real.sqrt (∑ I : Fin k → Fin n, B I ^ 2) := hcs
    _ ≤ Real.sqrt (C * X) * Real.sqrt (C * Y) := by
      exact mul_le_mul (Real.sqrt_le_sqrt hxproj) (Real.sqrt_le_sqrt hyproj)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = C * Real.sqrt X * Real.sqrt Y := by
      rw [Real.sqrt_mul hC.le, Real.sqrt_mul hC.le]
      calc
        (Real.sqrt C * Real.sqrt X) * (Real.sqrt C * Real.sqrt Y) =
            (Real.sqrt C * Real.sqrt C) * Real.sqrt X * Real.sqrt Y := by ring
        _ = C * Real.sqrt X * Real.sqrt Y := by rw [Real.mul_self_sqrt hC.le]
    _ = C * Real.sqrt (((∑ i : Fin n, x i ^ 2) + n) ^ k) *
          Real.sqrt (((∑ i : Fin n, y i ^ 2) + n) ^ k) := by rfl

lemma sum_sq_canonicalAxisVector {N : ℕ} (l : Fin (N + 1)) (a : ℝ) :
    (∑ i : Fin (N + 1), canonicalAxisVector l a i ^ 2) = a ^ 2 := by
  classical
  simp [canonicalAxisVector]

lemma sum_sq_canonicalPlaneVector {N : ℕ} (l m : Fin (N + 1)) (h : l ≠ m)
    (b c : ℝ) :
    (∑ i : Fin (N + 1), canonicalPlaneVector l m b c i ^ 2) = b ^ 2 + c ^ 2 := by
  classical
  have hpoint (i : Fin (N + 1)) :
      canonicalPlaneVector l m b c i ^ 2 =
        (if l = i then b ^ 2 else 0) + (if m = i then c ^ 2 else 0) := by
    by_cases hil : i = l
    · subst i
      simp [canonicalPlaneVector, h.symm]
    · by_cases him : i = m
      · subst i
        simp [canonicalPlaneVector, h, h.symm]
      · simp [canonicalPlaneVector, hil, him, Ne.symm hil, Ne.symm him]
  simp_rw [hpoint, Finset.sum_add_distrib]
  simp

/-- The evaluation of `canonicalH1Polynomial` at `(a, b, c)` is bounded by
`C · ((a² + N + 2)^k)^{1/2} · ((b² + c² + N + 2)^k)^{1/2}` for every `N > 0`, with `C > 0`
depending only on `k`. -/
theorem exists_abs_eval_canonicalH1Polynomial_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ a b c : ℝ,
      |MvPolynomial.eval (canonicalCoordinates a b c)
          (canonicalH1Polynomial (N := N) (k := k))| ≤
        C * Real.sqrt ((a ^ 2 + (N + 2 : ℕ)) ^ k) *
          Real.sqrt (((b ^ 2 + c ^ 2) + (N + 2 : ℕ)) ^ k) := by
  obtain ⟨C, hC, hkernel⟩ := exists_abs_projectedHermiteKernel_le k
  refine ⟨C, hC, ?_⟩
  intro N hN a b c
  let X : ℝ := (a ^ 2 + (N + 2 : ℕ)) ^ k
  let Y : ℝ := ((b ^ 2 + c ^ 2) + (N + 2 : ℕ)) ^ k
  have hpoint (θ : Fin (N + 2) → ℝ) (hθ : θ ⬝ᵥ θ = 1) :
      |∑ I : Fin k → Fin (N + 2),
          applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry
                (canonicalAxisVector (canonicalDoubleAxisIndex N) a)) I *
            applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry
                (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                  (canonicalDoublePlaneIndex N) b c)) I| ≤
        C * Real.sqrt X * Real.sqrt Y := by
    have h := hkernel (projPerpMatrix θ)
      (canonicalAxisVector (canonicalDoubleAxisIndex N) a)
      (canonicalPlaneVector (canonicalDoubleAxisIndex N)
        (canonicalDoublePlaneIndex N) b c)
      (transpose_projPerpMatrix θ) (projPerpMatrix_mul_self hθ)
    have haxis :
        (∑ i : Fin (N + 2),
          canonicalAxisVector (canonicalDoubleAxisIndex N) a i ^ 2) = a ^ 2 :=
      sum_sq_canonicalAxisVector _ _
    have hplane :
        (∑ i : Fin (N + 2),
          canonicalPlaneVector (canonicalDoubleAxisIndex N)
            (canonicalDoublePlaneIndex N) b c i ^ 2) = b ^ 2 + c ^ 2 :=
      sum_sq_canonicalPlaneVector _ _
        (canonicalDoubleAxisIndex_ne_planeIndex N) b c
    simpa [X, Y, haxis, hplane] using h
  rw [eval_canonicalH1Polynomial hN]
  have hbound : ∀ᵐ θ ∂(equatorialLaw2 N),
      ‖∑ I : Fin k → Fin (N + 2),
          applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry
                (canonicalAxisVector (canonicalDoubleAxisIndex N) a)) I *
            applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry
                (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                  (canonicalDoublePlaneIndex N) b c)) I‖ ≤
        C * Real.sqrt X * Real.sqrt Y := by
    filter_upwards [ae_equatorialLaw2_dotProduct_self N hN] with θ hθ
    simpa [Real.norm_eq_abs] using hpoint θ hθ
  have hint := norm_integral_le_of_norm_le_const hbound
  simpa [Real.norm_eq_abs, X, Y] using hint

end

end UniqueGames.EldanMoshkovitz
