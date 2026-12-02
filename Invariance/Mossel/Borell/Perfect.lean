import Invariance.Mossel.Borell.Diagonal.Factorization
import Invariance.Mossel.GaussianThreshold.Perfect

/-!
# Perfect-correlation endpoint for Mossel's Borell theorem

This file proves the `ρ = 1` endpoint of Theorem 5.1 of Mossel, *Gaussian bounds for noise
correlation of functions*. At perfect correlation the diagonal Gaussian noise operator is the
identity, so product stability is the single Gaussian expectation `E[f(X) g(X)]`. The endpoint
bounds are the Fréchet inequalities `max 0 (μ + ν - 1) ≤ E[f g] ≤ min μ ν`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

/-- At diagonal correlation `θᵢ = 1`, the diagonal Gaussian noise operator is the identity. -/
theorem diagonalGaussianNoiseOp_one_eq
    (n : ℕ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    diagonalGaussianNoiseOp n (fun _ : Fin n => (1 : ℝ)) g x = g x := by
  unfold diagonalGaussianNoiseOp
  have hconst :
      (fun z : Fin n → ℝ =>
          g (fun i : Fin n =>
            (1 : ℝ) * x i + Real.sqrt (1 - (1 : ℝ) ^ 2) * z i)) =
        fun _ : Fin n → ℝ => g x := by
    funext z
    congr 1
    funext i
    simp
  rw [hconst, integral_const]
  simp [gaussianPi, MeasureTheory.probReal_univ]

/--
At diagonal correlation `θᵢ = 1`, diagonal product stability is the same-point
Gaussian expectation `E[f(X) g(X)]`.
-/
theorem diagonalGaussianProductStability_one_eq_gaussianMean_mul
    (n : ℕ) (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    diagonalGaussianProductStability n (fun _ : Fin n => (1 : ℝ)) f g =
      gaussianMean n (fun x => f x * g x) := by
  rw [diagonalGaussianProductStability_eq_mean_mul_diagonalNoise
    (n := n) (θ := fun _ : Fin n => (1 : ℝ))
    (f := f) (g := g) hf_meas hg_meas hf_range hg_range]
  exact Gaussian.gaussianMean_eq_of_pointwise fun x => by
    rw [diagonalGaussianNoiseOp_one_eq]

/--
At perfect scalar correlation, Mossel's product stability is the same-point
Gaussian expectation `E[f(X) g(X)]`.
-/
theorem gaussianProductStability_one_eq_gaussianMean_mul
    (n : ℕ) (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    gaussianProductStability n 1 f g = gaussianMean n (fun x => f x * g x) := by
  change diagonalGaussianProductStability n (fun _ : Fin n => (1 : ℝ)) f g =
    gaussianMean n (fun x => f x * g x)
  exact diagonalGaussianProductStability_one_eq_gaussianMean_mul
    n f g hf_meas hg_meas hf_range hg_range

/-- The Gaussian expectation of a nonnegative pointwise product is nonnegative. -/
lemma gaussianMean_mul_nonneg_of_range01
    (n : ℕ) (f g : (Fin n → ℝ) → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    0 ≤ gaussianMean n (fun x => f x * g x) := by
  unfold gaussianMean
  apply integral_nonneg
  intro x
  exact mul_nonneg (hf_range x).1 (hg_range x).1

/-- For `[0,1]`-valued functions, `E[f g] ≤ E[f]`. -/
lemma gaussianMean_mul_le_left_of_range01
    (n : ℕ) (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    gaussianMean n (fun x => f x * g x) ≤ gaussianMean n f := by
  let γn : Measure (Fin n → ℝ) := gaussianPi n
  have hf_int : Integrable f γn :=
    Gaussian.integrable_of_measurable_range01 (n := n) (f := f) hf_meas hf_range
  have hfg_meas : Measurable (fun x => f x * g x) := hf_meas.mul hg_meas
  have hfg_range : ∀ x, 0 ≤ f x * g x ∧ f x * g x ≤ 1 := by
    intro x
    constructor
    · exact mul_nonneg (hf_range x).1 (hg_range x).1
    · calc
        f x * g x ≤ (1 : ℝ) * 1 :=
          mul_le_mul (hf_range x).2 (hg_range x).2 (hg_range x).1
            (by norm_num : (0 : ℝ) ≤ 1)
        _ = 1 := by ring
  have hfg_int : Integrable (fun x => f x * g x) γn :=
    Gaussian.integrable_of_measurable_range01 (n := n) (f := fun x => f x * g x)
      hfg_meas hfg_range
  have hpoint : (fun x => f x * g x) ≤ f := by
    intro x
    calc
      f x * g x ≤ f x * 1 := mul_le_mul_of_nonneg_left (hg_range x).2 (hf_range x).1
      _ = f x := by ring
  simpa [gaussianMean, γn, gaussianPi] using integral_mono hfg_int hf_int hpoint

/-- For `[0,1]`-valued functions, `E[f g] ≤ E[g]`. -/
lemma gaussianMean_mul_le_right_of_range01
    (n : ℕ) (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    gaussianMean n (fun x => f x * g x) ≤ gaussianMean n g := by
  have h := gaussianMean_mul_le_left_of_range01
    (n := n) (f := g) (g := f) hg_meas hf_meas hg_range hf_range
  simpa [mul_comm] using h

/-- Fréchet lower bound for same-point products of `[0,1]`-valued functions. -/
lemma gaussianMean_add_sub_one_le_mul_of_range01
    (n : ℕ) (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    gaussianMean n f + gaussianMean n g - 1 ≤
      gaussianMean n (fun x => f x * g x) := by
  let γn : Measure (Fin n → ℝ) := gaussianPi n
  have hf_int : Integrable f γn :=
    Gaussian.integrable_of_measurable_range01 (n := n) (f := f) hf_meas hf_range
  have hg_int : Integrable g γn :=
    Gaussian.integrable_of_measurable_range01 (n := n) (f := g) hg_meas hg_range
  have hsum_int : Integrable (fun x => f x + g x - 1) γn :=
    (hf_int.add hg_int).sub (integrable_const 1)
  have hfg_meas : Measurable (fun x => f x * g x) := hf_meas.mul hg_meas
  have hfg_range : ∀ x, 0 ≤ f x * g x ∧ f x * g x ≤ 1 := by
    intro x
    constructor
    · exact mul_nonneg (hf_range x).1 (hg_range x).1
    · calc
        f x * g x ≤ (1 : ℝ) * 1 :=
          mul_le_mul (hf_range x).2 (hg_range x).2 (hg_range x).1
            (by norm_num : (0 : ℝ) ≤ 1)
        _ = 1 := by ring
  have hfg_int : Integrable (fun x => f x * g x) γn :=
    Gaussian.integrable_of_measurable_range01 (n := n) (f := fun x => f x * g x)
      hfg_meas hfg_range
  have hpoint : (fun x => f x + g x - 1) ≤ fun x => f x * g x := by
    intro x
    have hprod_nonneg : 0 ≤ (1 - f x) * (1 - g x) :=
      mul_nonneg (by linarith [(hf_range x).2]) (by linarith [(hg_range x).2])
    nlinarith
  have hmono :
      (∫ x : Fin n → ℝ, f x + g x - 1 ∂γn) ≤
        ∫ x : Fin n → ℝ, f x * g x ∂γn :=
    integral_mono hsum_int hfg_int hpoint
  have hsum :
      (∫ x : Fin n → ℝ, f x + g x - 1 ∂γn) =
        gaussianMean n f + gaussianMean n g - 1 := by
    have hsub :
        (∫ x : Fin n → ℝ, f x + g x - 1 ∂γn) =
          (∫ x : Fin n → ℝ, f x + g x ∂γn) -
            ∫ _x : Fin n → ℝ, (1 : ℝ) ∂γn := by
      simpa using
        (integral_sub (μ := γn) (f := fun x : Fin n → ℝ => f x + g x)
          (g := fun _x : Fin n → ℝ => (1 : ℝ))
          (hf_int.add hg_int) (integrable_const 1))
    calc
      (∫ x : Fin n → ℝ, f x + g x - 1 ∂γn)
          = (∫ x : Fin n → ℝ, f x + g x ∂γn) -
              ∫ _x : Fin n → ℝ, (1 : ℝ) ∂γn := hsub
      _ = (∫ x : Fin n → ℝ, f x ∂γn) + (∫ x : Fin n → ℝ, g x ∂γn) -
              ∫ _x : Fin n → ℝ, (1 : ℝ) ∂γn := by
            rw [integral_add hf_int hg_int]
      _ = gaussianMean n f + gaussianMean n g - 1 := by
            simp [gaussianMean, γn, gaussianPi, integral_const,
              MeasureTheory.probReal_univ]
  rw [hsum] at hmono
  simpa [gaussianMean, γn, gaussianPi] using hmono

/--
Perfect-correlation endpoint of Mossel's Theorem 5.1, in Fréchet form:
`max 0 (μ + ν - 1) ≤ E[f(X) g(X)] ≤ min μ ν`. The threshold-notation version is
`mossel_cor_bor_one`.
-/
theorem mossel_cor_bor_one_frechet
    (n : ℕ) (f g : (Fin n → ℝ) → ℝ) (μ ν : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν) :
    max 0 (μ + ν - 1) ≤ gaussianProductStability n 1 f g ∧
      gaussianProductStability n 1 f g ≤ min μ ν := by
  have hstab :
      gaussianProductStability n 1 f g = gaussianMean n (fun x => f x * g x) :=
    gaussianProductStability_one_eq_gaussianMean_mul
      n f g hf_meas hg_meas hf_range hg_range
  have hnonneg : 0 ≤ gaussianMean n (fun x => f x * g x) :=
    gaussianMean_mul_nonneg_of_range01 n f g hf_range hg_range
  have hfrechet_lower :
      μ + ν - 1 ≤ gaussianMean n (fun x => f x * g x) := by
    simpa [hf_mean, hg_mean] using
      gaussianMean_add_sub_one_le_mul_of_range01 n f g
        hf_meas hg_meas hf_range hg_range
  have hleft :
      gaussianMean n (fun x => f x * g x) ≤ μ := by
    simpa [hf_mean] using
      gaussianMean_mul_le_left_of_range01 n f g hf_meas hg_meas hf_range hg_range
  have hright :
      gaussianMean n (fun x => f x * g x) ≤ ν := by
    simpa [hg_mean] using
      gaussianMean_mul_le_right_of_range01 n f g hf_meas hg_meas hf_range hg_range
  constructor
  · rw [hstab]
    exact max_le hnonneg hfrechet_lower
  · rw [hstab]
    exact le_min hleft hright

/--
Perfect-correlation endpoint of Mossel's Theorem 5.1, in
the paper's threshold notation.
-/
theorem mossel_cor_bor_one
    (n : ℕ) (f g : (Fin n → ℝ) → ℝ) (μ ν : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν) :
    stabThrMin₂ 1 μ ν ≤ gaussianProductStability n 1 f g ∧
      gaussianProductStability n 1 f g ≤ stabThrMax₂ 1 μ ν := by
  have hμ_range : 0 ≤ μ ∧ μ ≤ 1 := by
    simpa [← hf_mean] using
      Gaussian.bobkov_gaussianMean_mem_Icc_of_measurable_range01 (n := n) f hf_meas hf_range
  have hν_range : 0 ≤ ν ∧ ν ≤ 1 := by
    simpa [← hg_mean] using
      Gaussian.bobkov_gaussianMean_mem_Icc_of_measurable_range01 (n := n) g hg_meas hg_range
  have hfrechet :=
    mossel_cor_bor_one_frechet n f g μ ν
      hf_meas hg_meas hf_range hg_range hf_mean hg_mean
  have hmin : stabThrMin₂ 1 μ ν = max 0 (μ + ν - 1) :=
    stabThrMin₂_one μ ν hμ_range hν_range
  have hmax : stabThrMax₂ 1 μ ν = min μ ν :=
    stabThrMax₂_one μ ν hμ_range hν_range
  constructor
  · rw [hmin]
    exact hfrechet.1
  · rw [hmax]
    exact hfrechet.2

end

end Invariance.Mossel
