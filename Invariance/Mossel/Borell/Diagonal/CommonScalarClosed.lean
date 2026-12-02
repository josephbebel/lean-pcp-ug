import Invariance.Mossel.Borell.Closed
import Invariance.Mossel.Borell.Diagonal.CommonScalar

/-!
# Closed-interval diagonal common-scalar Borell reduction

This file extends the diagonal common-scalar form of Corollary 5.2 of Mossel, *Gaussian bounds
for noise correlation of functions*, from strict `0 < ρ < 1` to the full interval `0 ≤ ρ ≤ 1` of
the paper. At `ρ = 1` the Borell bounds reduce to the Fréchet coupling bounds.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/--
Fréchet bounds for a diagonal Gaussian product law with arbitrary coordinate
correlations satisfying `θᵢ² ≤ 1`.

This is the `ρ = 1` endpoint of the closed-interval diagonal form of Mossel's Corollary 5.2: at
correlation parameter `1`, the Borell bounds are the universal Fréchet coupling bounds.
-/
theorem diagonalGaussianProductStability_frechet
    (θ : Fin n → ℝ) (hθ : ∀ i, θ i ^ 2 ≤ 1)
    (f g : (Fin n → ℝ) → ℝ) (μ ν : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν) :
    max 0 (μ + ν - 1) ≤ diagonalGaussianProductStability n θ f g ∧
      diagonalGaussianProductStability n θ f g ≤ min μ ν := by
  let Tg : (Fin n → ℝ) → ℝ := diagonalGaussianNoiseOp n θ g
  have hTg_meas : Measurable Tg := measurable_diagonalGaussianNoiseOp n θ g hg_meas
  have hTg_range : ∀ x, 0 ≤ Tg x ∧ Tg x ≤ 1 :=
    diagonalGaussianNoiseOp_range01 n θ g hg_range
  have hTg_mean : gaussianMean n Tg = ν := by
    rw [show Tg = diagonalGaussianNoiseOp n θ g by rfl]
    rw [diagonalGaussianNoiseOp_preserves_mean (n := n) θ hθ g hg_meas
      (range01_bdd (n := n) g hg_range), hg_mean]
  have hfactor :
      diagonalGaussianProductStability n θ f g =
        gaussianMean n (fun x => f x * Tg x) := by
    simpa [Tg] using
      diagonalGaussianProductStability_eq_mean_mul_diagonalNoise
        (n := n) (θ := θ) f g hf_meas hg_meas hf_range hg_range
  have hsame :
      gaussianProductStability n 1 f Tg =
        gaussianMean n (fun x => f x * Tg x) :=
    gaussianProductStability_one_eq_gaussianMean_mul
      n f Tg hf_meas hTg_meas hf_range hTg_range
  have hfrechet :=
    mossel_cor_bor_one_frechet n f Tg μ ν
      hf_meas hTg_meas hf_range hTg_range hf_mean hTg_mean
  rw [hsame] at hfrechet
  rw [hfactor]
  exact hfrechet

/--
Diagonal common-scalar form of Mossel's Corollary 5.2 for `0 ≤ ρ < 1`.

This is the strict diagonal theorem with the independent endpoint included,
using `mossel_cor_bor_closed` after the diagonal semigroup factorization.
-/
theorem mossel_cor_bor_extended_diagonal_commonScalar_lt_one
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ < 1) (s : Fin n → ℝ) (hs : ∀ i, s i ^ 2 ≤ 1)
    (f g : (Fin n → ℝ) → ℝ) (μ ν : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν) :
    stabThrMin₂ ρ μ ν ≤ diagonalGaussianProductStability n (fun i => ρ * s i) f g ∧
      diagonalGaussianProductStability n (fun i => ρ * s i) f g ≤ stabThrMax₂ ρ μ ν := by
  have hρsq : ρ ^ 2 < 1 := by nlinarith [hρ.1, hρ.2]
  let Tg : (Fin n → ℝ) → ℝ := diagonalGaussianNoiseOp n s g
  have hTg_meas : Measurable Tg := measurable_diagonalGaussianNoiseOp n s g hg_meas
  have hTg_range : ∀ x, 0 ≤ Tg x ∧ Tg x ≤ 1 :=
    diagonalGaussianNoiseOp_range01 n s g hg_range
  have hTg_mean : gaussianMean n Tg = ν := by
    rw [show Tg = diagonalGaussianNoiseOp n s g by rfl]
    rw [diagonalGaussianNoiseOp_preserves_mean (n := n) s hs g hg_meas
      (range01_bdd (n := n) g hg_range), hg_mean]
  have hbor :=
    mossel_cor_bor_closed n f Tg ρ μ ν
      hf_meas hTg_meas hf_range hTg_range ⟨hρ.1, le_of_lt hρ.2⟩
      hf_mean hTg_mean
  have hfactor :=
    diagonalGaussianProductStability_commonScalar_eq_productStability
      (n := n) ρ hρsq s hs f g hf_meas hg_meas hf_range hg_range
  rwa [hfactor]

/--
Diagonal common-scalar form of Mossel's Corollary 5.2 on the full interval `0 ≤ ρ ≤ 1`: if the
diagonal correlations are `ρ * s_i` with `s_i² ≤ 1`, the diagonal product stability of
`[0,1]`-valued `f`, `g` with means `μ`, `ν` lies between `stabThrMin₂ ρ μ ν` and
`stabThrMax₂ ρ μ ν`.
-/
theorem mossel_cor_bor_extended_diagonal_commonScalar_closed
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (s : Fin n → ℝ) (hs : ∀ i, s i ^ 2 ≤ 1)
    (f g : (Fin n → ℝ) → ℝ) (μ ν : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν) :
    stabThrMin₂ ρ μ ν ≤ diagonalGaussianProductStability n (fun i => ρ * s i) f g ∧
      diagonalGaussianProductStability n (fun i => ρ * s i) f g ≤ stabThrMax₂ ρ μ ν := by
  by_cases hlt : ρ < 1
  · exact mossel_cor_bor_extended_diagonal_commonScalar_lt_one
      (n := n) ρ ⟨hρ.1, hlt⟩ s hs f g μ ν
      hf_meas hg_meas hf_range hg_range hf_mean hg_mean
  · have hρeq : ρ = 1 := le_antisymm hρ.2 (le_of_not_gt hlt)
    subst ρ
    have hθ : ∀ i, ((1 : ℝ) * s i) ^ 2 ≤ 1 := by
      intro i
      simpa using hs i
    have hfrechet :=
      diagonalGaussianProductStability_frechet
        (n := n) (θ := fun i => (1 : ℝ) * s i) hθ
        f g μ ν hf_meas hg_meas hf_range hg_range hf_mean hg_mean
    have hμ_range : 0 ≤ μ ∧ μ ≤ 1 := by
      simpa [← hf_mean] using
        Gaussian.bobkov_gaussianMean_mem_Icc_of_measurable_range01
          (n := n) f hf_meas hf_range
    have hν_range : 0 ≤ ν ∧ ν ≤ 1 := by
      simpa [← hg_mean] using
        Gaussian.bobkov_gaussianMean_mem_Icc_of_measurable_range01
          (n := n) g hg_meas hg_range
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
