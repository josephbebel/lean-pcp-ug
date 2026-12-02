import Invariance.Mossel.Borell.Diagonal.Semigroup
import Gaussian.NoiseStability.ExpectationSwap

/-!
# Common-scalar diagonal form of Mossel's extended Borell corollary

This file combines the diagonal law factorization, the diagonal semigroup identity
`U_ρ U_s = U_{ρs}`, and the strict Borell theorem `mossel_cor_bor`. It proves the diagonal case of
Corollary 5.2 of Mossel, *Gaussian bounds for noise correlation of functions* (the case reached
after the singular value decomposition), when the diagonal correlations are written as `ρ * s_i`
with `s_i² ≤ 1`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

lemma measurable_diagonalGaussianNoiseOp
    (n : ℕ) (s : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ)
    (hg_meas : Measurable g) :
    Measurable (diagonalGaussianNoiseOp n s g) :=
  (stronglyMeasurable_diagonalGaussianNoiseOp n s g hg_meas).measurable

lemma diagonalGaussianNoiseOp_range01
    (n : ℕ) (s : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    ∀ x, 0 ≤ diagonalGaussianNoiseOp n s g x ∧ diagonalGaussianNoiseOp n s g x ≤ 1 :=
  fun x => diagonalGaussianNoiseOp_mem_Icc01 n s g hg_range x

lemma diagonalGaussianNoiseOp_bdd_of_range01
    (n : ℕ) (s : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    ∃ M : ℝ, ∀ x, |diagonalGaussianNoiseOp n s g x| ≤ M := by
  refine ⟨1, ?_⟩
  intro x
  have hx := diagonalGaussianNoiseOp_mem_Icc01 n s g hg_range x
  rw [abs_of_nonneg hx.1]
  exact hx.2

lemma range01_bdd
    (g : (Fin n → ℝ) → ℝ) (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    ∃ M : ℝ, ∀ x, |g x| ≤ M := by
  refine ⟨1, ?_⟩
  intro x
  rw [abs_of_nonneg (hg_range x).1]
  exact (hg_range x).2

/--
Diagonal common-scalar factorization:

`E_{corr_i = ρs_i}[f(X)g(Y)] = E_{corr = ρ}[f(X)(U_s g)(Y)]`.
-/
theorem diagonalGaussianProductStability_commonScalar_eq_productStability
    (ρ : ℝ) (hρ : ρ ^ 2 < 1) (s : Fin n → ℝ) (hs : ∀ i, s i ^ 2 ≤ 1)
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    diagonalGaussianProductStability n (fun i => ρ * s i) f g =
      gaussianProductStability n ρ f (diagonalGaussianNoiseOp n s g) := by
  classical
  let Tg : (Fin n → ℝ) → ℝ := diagonalGaussianNoiseOp n s g
  have hTg_meas : Measurable Tg := measurable_diagonalGaussianNoiseOp n s g hg_meas
  have hTg_range : ∀ x, 0 ≤ Tg x ∧ Tg x ≤ 1 :=
    diagonalGaussianNoiseOp_range01 n s g hg_range
  have hTg_bdd : ∃ M : ℝ, ∀ x, |Tg x| ≤ M :=
    diagonalGaussianNoiseOp_bdd_of_range01 n s g hg_range
  have h_int :
      Integrable
        (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
          f z₁z₂.1 *
            Tg (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i))
        ((μg).prod μg) := by
    have hmeas : Measurable
        (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
          f z₁z₂.1 *
            Tg (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i)) := by
      have hlin : Measurable fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
          (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i) := by
        refine Measurable.of_eval fun i => ?_
        exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
      exact (hf_meas.comp measurable_fst).mul (hTg_meas.comp hlin)
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun z₁z₂ => ?_
    have hf := hf_range z₁z₂.1
    have hT := hTg_range (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i)
    have hprod_le : f z₁z₂.1 *
        Tg (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i) ≤ (1 : ℝ) := by
      simpa using mul_le_mul hf.2 hT.2 hT.1 (by norm_num : (0 : ℝ) ≤ 1)
    have hnonneg : 0 ≤ f z₁z₂.1 *
        Tg (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i) :=
      mul_nonneg hf.1 hT.1
    have habs : |f z₁z₂.1 *
        Tg (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i)| ≤ (1 : ℝ) := by
      rw [abs_of_nonneg hnonneg]
      exact hprod_le
    simpa [Real.norm_eq_abs] using habs
  have htower :
      gaussianProductStability n ρ f Tg =
        gaussianMean n (fun x => f x * Gaussian.gaussianNoiseOp n ρ Tg x) := by
    have h :=
      Gaussian.gaussianExpectation_mul_eq_integral_mul_gaussianNoiseOp
        (n := n) (ρ := ρ) (g := f) (f := Tg) hf_meas hTg_meas h_int
    simpa [gaussianProductStability, Gaussian.gaussianExpectation, gaussianMean, Tg,
      Gaussian.gaussianPi, _root_.gaussianPi] using h
  have hsemi :
      Gaussian.gaussianNoiseOp n ρ Tg = diagonalGaussianNoiseOp n (fun i => ρ * s i) g := by
    simpa [Tg] using
      gaussianNoiseOp_diagonalGaussianNoiseOp_semigroup
        (n := n) ρ hρ s hs g hg_meas (range01_bdd (n := n) g hg_range)
  have hmean :
      gaussianMean n (fun x => f x * Gaussian.gaussianNoiseOp n ρ Tg x) =
        gaussianMean n (fun x => f x * diagonalGaussianNoiseOp n (fun i => ρ * s i) g x) := by
    rw [hsemi]
  have hdiag :=
    diagonalGaussianProductStability_eq_mean_mul_diagonalNoise
      (n := n) (θ := fun i => ρ * s i) f g hf_meas hg_meas hf_range hg_range
  exact hdiag.trans (hmean.symm.trans htower.symm)

/--
Diagonal common-scalar form of Mossel's Corollary 5.2.

If the diagonal correlations are `ρ * s_i` with `s_i² ≤ 1`, then the same
two-sided Borell threshold bound at correlation `ρ` holds.
-/
theorem mossel_cor_bor_extended_diagonal_commonScalar
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (s : Fin n → ℝ) (hs : ∀ i, s i ^ 2 ≤ 1)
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
    mossel_cor_bor n f Tg ρ μ ν
      hf_meas hTg_meas hf_range hTg_range hρ hf_mean hTg_mean
  have hfactor :=
    diagonalGaussianProductStability_commonScalar_eq_productStability
      (n := n) ρ hρsq s hs f g hf_meas hg_meas hf_range hg_range
  rwa [hfactor]

end

end Invariance.Mossel
