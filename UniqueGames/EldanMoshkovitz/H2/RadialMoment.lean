import UniqueGames.EldanMoshkovitz.H1.RadialMoment

/-!
# Radial moments for the canonical `h₂` remainder

In the `h₂` term of Proposition 6.2.1 of Eldan–Moshkovitz (*Reduction From Non-Unique Games To
Boolean Unique Games*), the second Gaussian source carries no radial denominator. Squaring its
Hermite bound gives the weight `(‖x‖² + n)^k`, which this file shows is Gaussian-integrable with
mean `O_k(n^k)`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

noncomputable section

/-- `(r² + n)^k ≤ 2^(k-1) (r^(2k) + n^k)`. -/
lemma pow_sq_add_dim_le {n k : ℕ} (r : ℝ) :
    (r ^ 2 + (n : ℝ)) ^ k ≤
      (2 : ℝ) ^ (k - 1) * (r ^ (2 * k) + (n : ℝ) ^ k) := by
  have h := add_pow_le (sq_nonneg r) (Nat.cast_nonneg n : (0 : ℝ) ≤ n) k
  simpa [pow_mul] using h

/-- `(‖x‖² + n)^k` is integrable against the standard Gaussian on `ℝⁿ`. -/
theorem integrable_pow_sq_add_dim
    {n k : ℕ} :
    Integrable
      (fun x : Fin n → ℝ => (radialNorm x ^ 2 + (n : ℝ)) ^ k)
      (gaussianPi n) := by
  let F : (Fin n → ℝ) → ℝ := fun x =>
    (radialNorm x ^ 2 + (n : ℝ)) ^ k
  let G : (Fin n → ℝ) → ℝ := fun x =>
    (2 : ℝ) ^ (k - 1) *
      (radialNorm x ^ (2 * k) + (n : ℝ) ^ k)
  have hrad : Integrable
      (fun x : Fin n → ℝ => radialNorm x ^ (2 * k))
      (gaussianPi n) := integrable_radialNorm_pow_gaussianPi
  have hconst : Integrable (fun _x : Fin n → ℝ => (n : ℝ) ^ k)
      (gaussianPi n) := integrable_const _
  have hG : Integrable G (gaussianPi n) := by
    dsimp [G]
    exact (hrad.add hconst).const_mul ((2 : ℝ) ^ (k - 1))
  have hFmeas : AEStronglyMeasurable F (gaussianPi n) := by
    dsimp [F]
    exact (((measurable_radialNorm.pow_const 2).add measurable_const).pow_const k)
      |>.aestronglyMeasurable
  apply hG.mono' hFmeas
  filter_upwards [] with x
  have hFnon : 0 ≤ F x := by dsimp [F]; positivity
  rw [Real.norm_of_nonneg hFnon]
  exact pow_sq_add_dim_le (radialNorm x)

/-- For `k ≥ 1`, the Gaussian mean of `(‖x‖² + n)^k` is at most
`2^(k-1) (4 (2k)! n^k + n^k)`, which is `O_k(n^k)`. -/
theorem integral_pow_sq_add_dim_le
    {n k : ℕ} (hk : 1 ≤ k) :
    ∫ x : Fin n → ℝ, (radialNorm x ^ 2 + (n : ℝ)) ^ k
      ∂(gaussianPi n) ≤
      (2 : ℝ) ^ (k - 1) *
        ((n : ℝ) ^ k * (4 * ((2 * k).factorial : ℝ)) +
          (n : ℝ) ^ k) := by
  let F : (Fin n → ℝ) → ℝ := fun x =>
    (radialNorm x ^ 2 + (n : ℝ)) ^ k
  let G : (Fin n → ℝ) → ℝ := fun x =>
    (2 : ℝ) ^ (k - 1) *
      (radialNorm x ^ (2 * k) + (n : ℝ) ^ k)
  have hF : Integrable F (gaussianPi n) := by
    simpa [F] using integrable_pow_sq_add_dim (n := n)
  have hrad : Integrable
      (fun x : Fin n → ℝ => radialNorm x ^ (2 * k))
      (gaussianPi n) := integrable_radialNorm_pow_gaussianPi
  have hconst : Integrable (fun _x : Fin n → ℝ => (n : ℝ) ^ k)
      (gaussianPi n) := integrable_const _
  have hG : Integrable G (gaussianPi n) := by
    dsimp [G]
    exact (hrad.add hconst).const_mul ((2 : ℝ) ^ (k - 1))
  have hmono : (∫ x, F x ∂(gaussianPi n)) ≤ ∫ x, G x ∂(gaussianPi n) := by
    apply integral_mono hF hG
    intro x
    exact pow_sq_add_dim_le (radialNorm x)
  have hradle := integral_radialNorm_even_pow_le (n := n) (q := k) (by omega)
  change (∫ x, F x ∂(gaussianPi n)) ≤ _
  calc
    (∫ x, F x ∂(gaussianPi n)) ≤ ∫ x, G x ∂(gaussianPi n) := hmono
    _ = (2 : ℝ) ^ (k - 1) *
        ((∫ x, radialNorm x ^ (2 * k) ∂(gaussianPi n)) +
          (n : ℝ) ^ k) := by
      dsimp [G]
      rw [integral_const_mul, integral_add hrad hconst]
      simp
    _ ≤ (2 : ℝ) ^ (k - 1) *
        ((n : ℝ) ^ k * (4 * ((2 * k).factorial : ℝ)) +
          (n : ℝ) ^ k) := by
      gcongr

end

end UniqueGames.EldanMoshkovitz
