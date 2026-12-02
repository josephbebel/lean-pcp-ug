import UniqueGames.EldanMoshkovitz.H1.PointwiseBound
import UniqueGames.EldanMoshkovitz.Radial.InverseEven
import UniqueGames.EldanMoshkovitz.Taylor.GaussianSource
import UniqueGames.EldanMoshkovitz.Residual.Heat

/-!
# Radial moments for the canonical `h₁` remainder

Gaussian moment bounds for two radial weights that arise in the `h₁` remainder of
Proposition 6.2.1 of Eldan–Moshkovitz (*Reduction From Non-Unique Games To Boolean Unique
Games*), with `r = ‖x‖` and `x` standard Gaussian in `ℝⁿ`, `n ≥ 5`:

* `integral_sq_one_add_radialNorm_pow_div_le`: the square of the weight `(1 + r)^(2k) / r`,
  which follows the angular Taylor remainder, has Gaussian mean `O_k(n^(2k-1))`. The weight is
  squared before Cauchy–Schwarz is applied, so only the moments `r^(-2)` and `r^(4k-2)` enter.
* `integral_pow_sq_add_dim_div_radialNorm_sq_le`: the weight `(r² + n)^k / r²` from the bound
  `exists_abs_eval_canonicalH1Polynomial_le` is integrable with mean `O_k(n^(k-1))`.

The second bound enters `canonicalH1_radial_prefactor_le`, and through it the
`O_k((N + 2)⁻²)` bound `exists_canonicalH1_polynomialized_remainder_lintegral_le_nsq`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

noncomputable section

lemma radialNorm_eq_euclideanNorm {n : ℕ} (x : Fin n → ℝ) :
    radialNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [radialNorm, dotProduct, pow_two]

/-- For `r > 0` and `k ≥ 1`, `((1 + r)^(2k) / r)² ≤ 2^(4k) (r^(-2) + r^(4k-2))`. -/
lemma sq_one_add_radial_pow_div_le {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    (((1 + r) ^ (2 * k)) / r) ^ 2 ≤
      (2 : ℝ) ^ (4 * k) *
        (r ^ (-(2 : ℝ)) + r ^ (4 * k - 2)) := by
  have hpow := one_add_pow_le_two_pow_mul r hr.le (4 * k)
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  calc
    (((1 + r) ^ (2 * k)) / r) ^ 2 =
        (1 + r) ^ (4 * k) / r ^ 2 := by
      rw [div_pow]
      congr 1
      rw [← pow_mul]
      congr 1
      omega
    _ ≤ ((2 : ℝ) ^ (4 * k) * (1 + r ^ (4 * k))) / r ^ 2 :=
      div_le_div_of_nonneg_right hpow hr2.le
    _ = (2 : ℝ) ^ (4 * k) *
        (r ^ (-(2 : ℝ)) + r ^ (4 * k - 2)) := by
      rw [Real.rpow_neg hr.le, Real.rpow_two]
      have hrne : r ≠ 0 := ne_of_gt hr
      field_simp
      have hsub : 2 + (4 * k - 2) = 4 * k := by omega
      rw [← pow_add, hsub]

/-- For `k ≥ 1` and `n ≥ 5`, the Gaussian mean of `((1 + ‖x‖)^(2k) / ‖x‖)²` is at most
`2^(4k) (2/n + 4 (4k-2)! n^(2k-1))`, which is `O_k(n^(2k-1))`. -/
theorem integral_sq_one_add_radialNorm_pow_div_le
    {n k : ℕ} (hk : 1 ≤ k) (hn : 5 ≤ n) :
    ∫ x : Fin n → ℝ,
        (((1 + radialNorm x) ^ (2 * k)) / radialNorm x) ^ 2
      ∂(gaussianPi n) ≤
      (2 : ℝ) ^ (4 * k) *
        ((2 / (n : ℝ)) +
          (n : ℝ) ^ (2 * k - 1) * (4 * ((4 * k - 2).factorial : ℝ))) := by
  let F : (Fin n → ℝ) → ℝ := fun x =>
    (((1 + radialNorm x) ^ (2 * k)) / radialNorm x) ^ 2
  let G : (Fin n → ℝ) → ℝ := fun x =>
    (2 : ℝ) ^ (4 * k) *
      (radialNorm x ^ (-(2 : ℝ)) + radialNorm x ^ (4 * k - 2))
  have hinvInt : Integrable (fun x : Fin n → ℝ => radialNorm x ^ (-(2 : ℝ)))
      (gaussianPi n) := by
    simpa [radialNorm_eq_euclideanNorm] using
      (integrable_inv_natPow_gaussianPi (n := n) (q := 2) (by omega))
  have hposInt : Integrable (fun x : Fin n → ℝ => radialNorm x ^ (4 * k - 2))
      (gaussianPi n) :=
    integrable_radialNorm_pow_gaussianPi
  have hGint : Integrable G (gaussianPi n) := by
    dsimp [G]
    exact (hinvInt.add hposInt).const_mul ((2 : ℝ) ^ (4 * k))
  have hFmeas : AEStronglyMeasurable F (gaussianPi n) := by
    dsimp [F]
    exact ((((measurable_const.add measurable_radialNorm).pow_const _).div
      measurable_radialNorm).pow_const _).aestronglyMeasurable
  have hmajor : ∀ᵐ x ∂(gaussianPi n), ‖F x‖ ≤ G x := by
    filter_upwards [ae_ne_zero_gaussianPi (n := n) (by omega)] with x hx
    have hr : 0 < radialNorm x := by
      rw [radialNorm_eq_euclideanNorm]
      exact norm_pos_iff.mpr (by simpa using hx)
    have h := sq_one_add_radial_pow_div_le hk hr
    have hFnon : 0 ≤ F x := by
      dsimp [F]
      positivity
    rw [Real.norm_of_nonneg hFnon]
    exact h
  have hFint : Integrable F (gaussianPi n) :=
    hGint.mono' hFmeas hmajor
  have hmono : (∫ x, F x ∂(gaussianPi n)) ≤ ∫ x, G x ∂(gaussianPi n) := by
    apply integral_mono_ae hFint hGint
    filter_upwards [hmajor] with x hx
    have hFnon : 0 ≤ F x := by
      dsimp [F]
      positivity
    simpa [Real.norm_of_nonneg hFnon] using hx
  have hinv :
      (∫ x : Fin n → ℝ, radialNorm x ^ (-(2 : ℝ)) ∂(gaussianPi n)) ≤
        2 / (n : ℝ) := by
    simpa [radialNorm_eq_euclideanNorm] using
      (integral_inv_even_gaussianPi_le (n := n) (j := 1) (by omega))
  have hq : 0 < 2 * k - 1 := by omega
  have hpos :
      (∫ x : Fin n → ℝ, radialNorm x ^ (4 * k - 2) ∂(gaussianPi n)) ≤
        (n : ℝ) ^ (2 * k - 1) * (4 * ((4 * k - 2).factorial : ℝ)) := by
    have h := integral_radialNorm_even_pow_le (n := n) (q := 2 * k - 1) hq
    have hexp : 2 * (2 * k - 1) = 4 * k - 2 := by omega
    simpa [hexp] using h
  change (∫ x, F x ∂(gaussianPi n)) ≤ _
  calc
    (∫ x, F x ∂(gaussianPi n)) ≤ ∫ x, G x ∂(gaussianPi n) := hmono
    _ = (2 : ℝ) ^ (4 * k) *
        ((∫ x, radialNorm x ^ (-(2 : ℝ)) ∂(gaussianPi n)) +
          ∫ x, radialNorm x ^ (4 * k - 2) ∂(gaussianPi n)) := by
      dsimp [G]
      rw [integral_const_mul, integral_add hinvInt hposInt]
    _ ≤ (2 : ℝ) ^ (4 * k) *
        ((2 / (n : ℝ)) +
          (n : ℝ) ^ (2 * k - 1) * (4 * ((4 * k - 2).factorial : ℝ))) := by
      gcongr

/-- For `r > 0` and `k ≥ 1`, `(r² + n)^k / r² ≤ 2^(k-1) (n^k r^(-2) + r^(2k-2))`. -/
lemma pow_sq_add_dim_div_sq_le {n k : ℕ} (hk : 1 ≤ k)
    {r : ℝ} (hr : 0 < r) :
    (r ^ 2 + (n : ℝ)) ^ k / r ^ 2 ≤
      (2 : ℝ) ^ (k - 1) *
        ((n : ℝ) ^ k * r ^ (-(2 : ℝ)) + r ^ (2 * k - 2)) := by
  have hpow := add_pow_le (sq_nonneg r) (Nat.cast_nonneg n : (0 : ℝ) ≤ n) k
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  calc
    (r ^ 2 + (n : ℝ)) ^ k / r ^ 2 ≤
        ((2 : ℝ) ^ (k - 1) * ((r ^ 2) ^ k + (n : ℝ) ^ k)) / r ^ 2 :=
      div_le_div_of_nonneg_right hpow hr2.le
    _ = (2 : ℝ) ^ (k - 1) *
        ((n : ℝ) ^ k * r ^ (-(2 : ℝ)) + r ^ (2 * k - 2)) := by
      rw [Real.rpow_neg hr.le, Real.rpow_two, ← pow_mul]
      have hrne : r ≠ 0 := ne_of_gt hr
      field_simp
      have hsub : 2 + (2 * k - 2) = 2 * k := by omega
      rw [← pow_add, hsub]
      ring

/-- For `k ≥ 1` and `n ≥ 5`, `(‖x‖² + n)^k / ‖x‖²` is integrable against the standard Gaussian. -/
theorem integrable_pow_sq_add_dim_div_radialNorm_sq
    {n k : ℕ} (hk : 1 ≤ k) (hn : 5 ≤ n) :
    Integrable
      (fun x : Fin n → ℝ =>
        (radialNorm x ^ 2 + (n : ℝ)) ^ k / radialNorm x ^ 2)
      (gaussianPi n) := by
  let F : (Fin n → ℝ) → ℝ := fun x =>
    (radialNorm x ^ 2 + (n : ℝ)) ^ k / radialNorm x ^ 2
  let G : (Fin n → ℝ) → ℝ := fun x =>
    (2 : ℝ) ^ (k - 1) *
      ((n : ℝ) ^ k * radialNorm x ^ (-(2 : ℝ)) +
        radialNorm x ^ (2 * k - 2))
  have hinvInt : Integrable
      (fun x : Fin n → ℝ => radialNorm x ^ (-(2 : ℝ)))
      (gaussianPi n) := by
    simpa [radialNorm_eq_euclideanNorm] using
      (integrable_inv_natPow_gaussianPi (n := n) (q := 2) (by omega))
  have hscaledInv : Integrable
      (fun x : Fin n → ℝ => (n : ℝ) ^ k * radialNorm x ^ (-(2 : ℝ)))
      (gaussianPi n) :=
    hinvInt.const_mul ((n : ℝ) ^ k)
  have hposInt : Integrable
      (fun x : Fin n → ℝ => radialNorm x ^ (2 * k - 2))
      (gaussianPi n) :=
    integrable_radialNorm_pow_gaussianPi
  have hGint : Integrable G (gaussianPi n) := by
    dsimp [G]
    exact (hscaledInv.add hposInt).const_mul ((2 : ℝ) ^ (k - 1))
  have hFmeas : AEStronglyMeasurable F (gaussianPi n) := by
    dsimp [F]
    exact (((measurable_radialNorm.pow_const _).add measurable_const).pow_const _).div
      (measurable_radialNorm.pow_const _) |>.aestronglyMeasurable
  have hmajor : ∀ᵐ x ∂(gaussianPi n), ‖F x‖ ≤ G x := by
    filter_upwards [ae_ne_zero_gaussianPi (n := n) (by omega)] with x hx
    have hr : 0 < radialNorm x := by
      rw [radialNorm_eq_euclideanNorm]
      exact norm_pos_iff.mpr (by simpa using hx)
    have h := pow_sq_add_dim_div_sq_le (n := n) (k := k) (by omega) hr
    have hFnon : 0 ≤ F x := by
      dsimp [F]
      positivity
    rw [Real.norm_of_nonneg hFnon]
    exact h
  exact hGint.mono' hFmeas hmajor

/-- For `k ≥ 1` and `n ≥ 5`, the Gaussian mean of `(‖x‖² + n)^k / ‖x‖²`, the squared radial
factor of `exists_abs_eval_canonicalH1Polynomial_le`, is at most
`2^(k-1) (2 n^(k-1) + 4 (2k-2)! n^(k-1))`, which is `O_k(n^(k-1))`. -/
theorem integral_pow_sq_add_dim_div_radialNorm_sq_le
    {n k : ℕ} (hk : 1 ≤ k) (hn : 5 ≤ n) :
    ∫ x : Fin n → ℝ,
        (radialNorm x ^ 2 + (n : ℝ)) ^ k / radialNorm x ^ 2
      ∂(gaussianPi n) ≤
      (2 : ℝ) ^ (k - 1) *
        ((n : ℝ) ^ k * (2 / (n : ℝ)) +
          (n : ℝ) ^ (k - 1) * (4 * ((2 * k - 2).factorial : ℝ))) := by
  let F : (Fin n → ℝ) → ℝ := fun x =>
    (radialNorm x ^ 2 + (n : ℝ)) ^ k / radialNorm x ^ 2
  let G : (Fin n → ℝ) → ℝ := fun x =>
    (2 : ℝ) ^ (k - 1) *
      ((n : ℝ) ^ k * radialNorm x ^ (-(2 : ℝ)) +
        radialNorm x ^ (2 * k - 2))
  have hinvInt : Integrable (fun x : Fin n → ℝ => radialNorm x ^ (-(2 : ℝ)))
      (gaussianPi n) := by
    simpa [radialNorm_eq_euclideanNorm] using
      (integrable_inv_natPow_gaussianPi (n := n) (q := 2) (by omega))
  have hscaledInv : Integrable
      (fun x : Fin n → ℝ => (n : ℝ) ^ k * radialNorm x ^ (-(2 : ℝ)))
      (gaussianPi n) :=
    hinvInt.const_mul ((n : ℝ) ^ k)
  have hposInt : Integrable (fun x : Fin n → ℝ => radialNorm x ^ (2 * k - 2))
      (gaussianPi n) :=
    integrable_radialNorm_pow_gaussianPi
  have hGint : Integrable G (gaussianPi n) := by
    dsimp [G]
    exact (hscaledInv.add hposInt).const_mul ((2 : ℝ) ^ (k - 1))
  have hFmeas : AEStronglyMeasurable F (gaussianPi n) := by
    dsimp [F]
    exact (((measurable_radialNorm.pow_const _).add measurable_const).pow_const _).div
      (measurable_radialNorm.pow_const _) |>.aestronglyMeasurable
  have hmajor : ∀ᵐ x ∂(gaussianPi n), ‖F x‖ ≤ G x := by
    filter_upwards [ae_ne_zero_gaussianPi (n := n) (by omega)] with x hx
    have hr : 0 < radialNorm x := by
      rw [radialNorm_eq_euclideanNorm]
      exact norm_pos_iff.mpr (by simpa using hx)
    have h := pow_sq_add_dim_div_sq_le (n := n) (k := k) (by omega) hr
    have hFnon : 0 ≤ F x := by
      dsimp [F]
      positivity
    rw [Real.norm_of_nonneg hFnon]
    exact h
  have hFint : Integrable F (gaussianPi n) :=
    hGint.mono' hFmeas hmajor
  have hmono : (∫ x, F x ∂(gaussianPi n)) ≤ ∫ x, G x ∂(gaussianPi n) := by
    apply integral_mono_ae hFint hGint
    filter_upwards [hmajor] with x hx
    have hFnon : 0 ≤ F x := by
      dsimp [F]
      positivity
    simpa [Real.norm_of_nonneg hFnon] using hx
  have hinv :
      (∫ x : Fin n → ℝ, radialNorm x ^ (-(2 : ℝ)) ∂(gaussianPi n)) ≤
        2 / (n : ℝ) := by
    simpa [radialNorm_eq_euclideanNorm] using
      (integral_inv_even_gaussianPi_le (n := n) (j := 1) (by omega))
  have hpos :
      (∫ x : Fin n → ℝ, radialNorm x ^ (2 * k - 2) ∂(gaussianPi n)) ≤
        (n : ℝ) ^ (k - 1) * (4 * ((2 * k - 2).factorial : ℝ)) := by
    by_cases hk1 : k = 1
    · subst k
      norm_num
    · have hq : 0 < k - 1 := by omega
      have h := integral_radialNorm_even_pow_le (n := n) (q := k - 1) hq
      have hexp : 2 * (k - 1) = 2 * k - 2 := by omega
      simpa [hexp] using h
  change (∫ x, F x ∂(gaussianPi n)) ≤ _
  calc
    (∫ x, F x ∂(gaussianPi n)) ≤ ∫ x, G x ∂(gaussianPi n) := hmono
    _ = (2 : ℝ) ^ (k - 1) *
        ((n : ℝ) ^ k *
            (∫ x, radialNorm x ^ (-(2 : ℝ)) ∂(gaussianPi n)) +
          ∫ x, radialNorm x ^ (2 * k - 2) ∂(gaussianPi n)) := by
      dsimp [G]
      rw [integral_const_mul, integral_add hscaledInv hposInt, integral_const_mul]
    _ ≤ (2 : ℝ) ^ (k - 1) *
        ((n : ℝ) ^ k * (2 / (n : ℝ)) +
          (n : ℝ) ^ (k - 1) * (4 * ((2 * k - 2).factorial : ℝ))) := by
      gcongr

end

end UniqueGames.EldanMoshkovitz
