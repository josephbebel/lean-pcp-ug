import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Sharp
import Gaussian.RobustBorell.CdfAffine.ConstShift

/-!
# Lipschitz dependence on the halfspace threshold after OU smoothing

At positive time `t > 0` the Ornstein–Uhlenbeck (OU) smoothing `P_t 1_B` of a halfspace
indicator is `stdNormalCDF` of an affine function, hence Lipschitz in the threshold. This file
bounds the Gaussian `L²` distance between the smoothings of two parallel halfspaces
`{∑ i, a i * y i ≥ b₁}` and `{∑ i, a i * y i ≥ b₂}` linearly in `|b₁ - b₂|`, first for a unit
normal `a` and then for a general nonzero `a`. The paper's argument uses this when it adjusts a
halfspace threshold to match volume.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-- For a unit normal `a` and `t > 0`, the Gaussian `L²` distance between the OU smoothings
`P_t` of the halfspaces `{⟪a, y⟫ ≥ b₁}` and `{⟪a, y⟫ ≥ b₂}` is at most
`(2π)^{-1/2} (1 - e^{-2t})^{-1/2} |b₁ - b₂|`. -/
lemma gaussianL2Distance'_ornsteinUhlenbeck'_halfspace_threshold_le_of_normalized
    (a : Fin n → ℝ) (ha_norm : ∑ i, (a i) ^ 2 = 1)
    (t : ℝ) (ht : 0 < t) (b₁ b₂ : ℝ) :
    gaussianL2Distance' n
        (ornsteinUhlenbeck' n t (gaussianIndicator {y | ∑ i, a i * y i ≥ b₁}))
        (ornsteinUhlenbeck' n t (gaussianIndicator {y | ∑ i, a i * y i ≥ b₂})) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (1 / Real.sqrt (1 - Real.exp (-2 * t))) * |b₁ - b₂| := by
  classical
  -- Rewrite both smoothed indicators as `stdNormalCDF` of affine functions with the same slope.
  have hPt₁ :
      (ornsteinUhlenbeck' n t (gaussianIndicator {y | ∑ i, a i * y i ≥ b₁})) =
        fun x =>
          stdNormalCDF
            (k_t t * Gaussian.linearFunctional a x + (-(b₁ * (1 / Real.sqrt (1 - Real.exp (-2 * t)))))) := by
    funext x
    have := ornsteinUhlenbeck'_halfspace_eq_stdNormalCDF (n := n) a ha_norm b₁ t ht x
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, mul_assoc] using this
  have hPt₂ :
      (ornsteinUhlenbeck' n t (gaussianIndicator {y | ∑ i, a i * y i ≥ b₂})) =
        fun x =>
          stdNormalCDF
            (k_t t * Gaussian.linearFunctional a x + (-(b₂ * (1 / Real.sqrt (1 - Real.exp (-2 * t)))))) := by
    funext x
    have := ornsteinUhlenbeck'_halfspace_eq_stdNormalCDF (n := n) a ha_norm b₂ t ht x
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, mul_assoc] using this
  -- Apply the constant-shift `stdNormalCDF` Lipschitz bound in Gaussian `L²`.
  have hu_meas : Measurable fun x : Fin n → ℝ => k_t t * Gaussian.linearFunctional a x := by
    change Measurable
      ((fun _ : Fin n → ℝ => k_t t) * fun x => Gaussian.linearFunctional a x)
    exact measurable_const.mul (Gaussian.linearFunctional_measurable a)
  have hL2 :=
    gaussianL2Distance'_stdNormalCDF_add_const_le (n := n)
      (u := fun x : Fin n → ℝ => k_t t * Gaussian.linearFunctional a x)
      hu_meas
      (c₁ := (-(b₁ * (1 / Real.sqrt (1 - Real.exp (-2 * t))))))
      (c₂ := (-(b₂ * (1 / Real.sqrt (1 - Real.exp (-2 * t))))))
  set c : ℝ := (1 / Real.sqrt (1 - Real.exp (-2 * t)))
  have hc : 0 ≤ c := by
    exact one_div_nonneg.2 (Real.sqrt_nonneg _)
  have habs :
      |-(b₁ * c) + b₂ * c| = c * |b₁ - b₂| := by
    have hrew : (-(b₁ * c) + b₂ * c) = (b₂ - b₁) * c := by
      ring
    calc
      |-(b₁ * c) + b₂ * c| = |(b₂ - b₁) * c| := by simp [hrew]
      _ = |b₂ - b₁| * |c| := by simp [abs_mul]
      _ = c * |b₁ - b₂| := by simp [abs_of_nonneg hc, abs_sub_comm, mul_comm]
  have hL2' :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t (gaussianIndicator {y | ∑ i, a i * y i ≥ b₁}))
          (ornsteinUhlenbeck' n t (gaussianIndicator {y | ∑ i, a i * y i ≥ b₂})) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (c * |b₁ - b₂|) := by
    have hL2'' :
        gaussianL2Distance' n
            (ornsteinUhlenbeck' n t (gaussianIndicator {y | ∑ i, a i * y i ≥ b₁}))
            (ornsteinUhlenbeck' n t (gaussianIndicator {y | ∑ i, a i * y i ≥ b₂})) ≤
          (Real.sqrt (2 * Real.pi))⁻¹ * |(-(b₁ * c)) - (-(b₂ * c))| := by
      simpa [hPt₁, hPt₂, c] using hL2
    have habs' : |(-(b₁ * c)) - (-(b₂ * c))| = c * |b₁ - b₂| := by
      simpa [sub_eq_add_neg] using habs
    have :
        (Real.sqrt (2 * Real.pi))⁻¹ * |(-(b₁ * c)) - (-(b₂ * c))| =
          (Real.sqrt (2 * Real.pi))⁻¹ * (c * |b₁ - b₂|) := by
      rw [habs']
    exact this ▸ hL2''
  simpa [c, mul_assoc, mul_left_comm, mul_comm] using hL2'

/-!
## Non-normalized normals

The same bound for a general linear form `x ↦ ∑ i, a i * x i`, with the threshold difference
divided by `σ = √(∑ i, (a i)^2)`.
-/

/-- For a nonzero normal `a` and `t > 0`, the Gaussian `L²` distance between the OU smoothings
`P_t` of the halfspaces `{∑ i, a i * y i ≥ b₁}` and `{∑ i, a i * y i ≥ b₂}` is at most
`(2π)^{-1/2} (1 - e^{-2t})^{-1/2} |b₁ - b₂| / σ`, where `σ = √(∑ i, (a i)^2)`. The proof
normalizes `a` and applies
`gaussianL2Distance'_ornsteinUhlenbeck'_halfspace_threshold_le_of_normalized`. -/
lemma gaussianL2Distance'_ornsteinUhlenbeck'_halfspace_threshold_le
    (a : Fin n → ℝ) (hσ_pos : 0 < ∑ i, (a i) ^ 2)
    (t : ℝ) (ht : 0 < t) (b₁ b₂ : ℝ) :
    gaussianL2Distance' n
        (ornsteinUhlenbeck' n t (gaussianIndicator {y | ∑ i, a i * y i ≥ b₁}))
        (ornsteinUhlenbeck' n t (gaussianIndicator {y | ∑ i, a i * y i ≥ b₂})) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (1 / Real.sqrt (1 - Real.exp (-2 * t))) *
        (|b₁ - b₂| / Real.sqrt (∑ i, (a i) ^ 2)) := by
  classical
  set σ : ℝ := Real.sqrt (∑ i : Fin n, (a i) ^ 2)
  have hσ : 0 < σ := by simpa [σ] using Real.sqrt_pos_of_pos hσ_pos
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  -- Normalize `a`.
  let aN : Fin n → ℝ := fun i => a i / σ
  have haN_norm : (∑ i : Fin n, (aN i) ^ 2) = 1 := by
    have hsum_nonneg : 0 ≤ (∑ i : Fin n, (a i) ^ 2) :=
      Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
    have hσ_sq : σ ^ 2 = (∑ i : Fin n, (a i) ^ 2) := by
      simpa [σ, pow_two] using (Real.sq_sqrt hsum_nonneg)
    calc
      (∑ i : Fin n, (aN i) ^ 2) =
          (∑ i : Fin n, (a i) ^ 2) * (σ⁻¹) ^ 2 := by
            classical
            simp [aN, div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm, Finset.sum_mul]
      _ = σ ^ 2 * (σ⁻¹) ^ 2 := by simp [hσ_sq]
      _ = 1 := by
            simp [pow_two, hσ_ne, mul_assoc]
  -- Rewrite both halfspaces using the normalization.
  have hset₁ :
      ({y : Fin n → ℝ | ∑ i : Fin n, a i * y i ≥ b₁} : Set (Fin n → ℝ)) =
        {y : Fin n → ℝ | ∑ i : Fin n, aN i * y i ≥ b₁ / σ} := by
    ext y
    constructor
    · intro hy
      have hy' : b₁ * σ⁻¹ ≤ (∑ i : Fin n, a i * y i) * σ⁻¹ := by
        exact mul_le_mul_of_nonneg_right hy (inv_nonneg.2 hσ.le)
      have hlin : (∑ i : Fin n, y i * aN i) = (∑ i : Fin n, a i * y i) * σ⁻¹ := by
        classical
        simp [aN, div_eq_mul_inv, mul_assoc, mul_left_comm, Finset.sum_mul]
      have : b₁ / σ ≤ ∑ i : Fin n, y i * aN i := by
        simpa [hlin, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hy'
      simpa [ge_iff_le, mul_comm, mul_left_comm, mul_assoc] using this
    · intro hy
      have hy' : (b₁ / σ) * σ ≤ (∑ i : Fin n, aN i * y i) * σ := by
        exact mul_le_mul_of_nonneg_right hy hσ.le
      have hb : (b₁ / σ) * σ = b₁ := by field_simp [hσ_ne]
      have hlin : (∑ i : Fin n, aN i * y i) * σ = ∑ i : Fin n, a i * y i := by
        classical
        have hlin' : (∑ i : Fin n, aN i * y i) = (∑ i : Fin n, a i * y i) * σ⁻¹ := by
          classical
          simp [aN, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, Finset.sum_mul]
        simp [hlin', hσ_ne]
      simpa [hb, hlin] using hy'
  have hset₂ :
      ({y : Fin n → ℝ | ∑ i : Fin n, a i * y i ≥ b₂} : Set (Fin n → ℝ)) =
        {y : Fin n → ℝ | ∑ i : Fin n, aN i * y i ≥ b₂ / σ} := by
    ext y
    constructor
    · intro hy
      have hy' : b₂ * σ⁻¹ ≤ (∑ i : Fin n, a i * y i) * σ⁻¹ := by
        exact mul_le_mul_of_nonneg_right hy (inv_nonneg.2 hσ.le)
      have hlin : (∑ i : Fin n, y i * aN i) = (∑ i : Fin n, a i * y i) * σ⁻¹ := by
        classical
        simp [aN, div_eq_mul_inv, mul_assoc, mul_left_comm, Finset.sum_mul]
      have : b₂ / σ ≤ ∑ i : Fin n, y i * aN i := by
        simpa [hlin, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hy'
      simpa [ge_iff_le, mul_comm, mul_left_comm, mul_assoc] using this
    · intro hy
      have hy' : (b₂ / σ) * σ ≤ (∑ i : Fin n, aN i * y i) * σ := by
        exact mul_le_mul_of_nonneg_right hy hσ.le
      have hb : (b₂ / σ) * σ = b₂ := by field_simp [hσ_ne]
      have hlin : (∑ i : Fin n, aN i * y i) * σ = ∑ i : Fin n, a i * y i := by
        classical
        have hlin' : (∑ i : Fin n, aN i * y i) = (∑ i : Fin n, a i * y i) * σ⁻¹ := by
          classical
          simp [aN, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, Finset.sum_mul]
        simp [hlin', hσ_ne]
      simpa [hb, hlin] using hy'
  have hnorm :=
    gaussianL2Distance'_ornsteinUhlenbeck'_halfspace_threshold_le_of_normalized (n := n)
      aN haN_norm t ht (b₁ / σ) (b₂ / σ)
  have hdiv :
      |b₁ / σ - b₂ / σ| = |b₁ - b₂| / σ := by
    have hsub : b₁ / σ - b₂ / σ = (b₁ - b₂) / σ := by ring
    calc
      |b₁ / σ - b₂ / σ| = |(b₁ - b₂) / σ| := by simp [hsub]
      _ = |b₁ - b₂| / |σ| := by simp [abs_div]
      _ = |b₁ - b₂| / σ := by simp [abs_of_pos hσ]
  set c : ℝ :=
    (Real.sqrt (2 * Real.pi))⁻¹ * (1 / Real.sqrt (1 - Real.exp (-2 * t)))
  have hnorm' :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t (gaussianIndicator {y | ∑ i : Fin n, a i * y i ≥ b₁}))
          (ornsteinUhlenbeck' n t (gaussianIndicator {y | ∑ i : Fin n, a i * y i ≥ b₂})) ≤
        c * |b₁ / σ - b₂ / σ| := by
    simpa [c, hset₁, hset₂, mul_assoc, mul_left_comm, mul_comm] using hnorm
  have hnorm'' :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t (gaussianIndicator {y | ∑ i : Fin n, a i * y i ≥ b₁}))
          (ornsteinUhlenbeck' n t (gaussianIndicator {y | ∑ i : Fin n, a i * y i ≥ b₂})) ≤
        c * (|b₁ - b₂| / σ) := by
    simpa [hdiv, c] using hnorm'
  simpa [c, σ, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using hnorm''

end

end Gaussian.RobustBorell
