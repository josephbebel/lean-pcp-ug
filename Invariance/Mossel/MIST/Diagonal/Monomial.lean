import Invariance.Mossel.Borell.Diagonal.BilinearCovariance
import Invariance.Mossel.MIST.Target.Coefficient

/-!
# Diagonal Gaussian mixed moments for coefficient monomials

The raw Gaussian coefficient-product step in the proof of Mossel's Theorem 6.3 reduces to the fact
that multilinear monomials are orthogonal under the product of one-coordinate bivariate Gaussian
couplings. This file proves the finite-support version needed before summing coefficients: the
mixed moment of a left support monomial and a right support monomial is zero unless the supports
agree, and otherwise is the product of the diagonal correlations on that support.
-/

namespace Invariance.Mossel
open Gaussian

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- The factor at coordinate `r` of the mixed monomial `∏_{r ∈ S} x_r · ∏_{r ∈ T} y_r`, evaluated
at the pair `p = (x_r, y_r)`: `x_r` if `r ∈ S` (else `1`) times `y_r` if `r ∈ T` (else `1`). -/
def diagonalSupportFactor
    (S T : Finset (Fin n)) (r : Fin n) (p : ℝ × ℝ) : ℝ :=
  (if r ∈ S then p.1 else 1) * (if r ∈ T then p.2 else 1)

theorem prod_diagonalSupportFactor_eq_support_products
    (S T : Finset (Fin n)) (xy : Fin n → ℝ × ℝ) :
    (∏ r : Fin n, diagonalSupportFactor S T r (xy r))
      =
    (∏ r ∈ S, (xy r).1) * (∏ r ∈ T, (xy r).2) := by
  unfold diagonalSupportFactor
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ ?_
    · ext r
      simp
    · intro r _hr
      simp
  · rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ ?_
    · ext r
      simp
    · intro r _hr
      simp

theorem integral_bivariateGaussian_diagonalSupportFactor
    (θ : ℝ) (S T : Finset (Fin n)) (r : Fin n) :
    (∫ p : ℝ × ℝ, diagonalSupportFactor S T r p ∂bivariateGaussian θ)
      =
    if r ∈ S then
      if r ∈ T then θ else 0
    else
      if r ∈ T then 0 else 1 := by
  unfold diagonalSupportFactor
  by_cases hS : r ∈ S <;> by_cases hT : r ∈ T
  · simp [hS, hT, Gaussian.bivariateGaussian_cross_moment]
  · simp [hS, hT, Gaussian.bivariateGaussian_mean_fst]
  · simp [hS, hT, Gaussian.bivariateGaussian_mean_snd]
  · simp [hS, hT]

theorem diagonalSupportMomentFactor_product
    (θ : Fin n → ℝ) (S T : Finset (Fin n)) :
    (∏ r : Fin n,
        (if r ∈ S then
          if r ∈ T then θ r else 0
        else
          if r ∈ T then 0 else 1))
      =
    if S = T then ∏ r ∈ S, θ r else 0 := by
  classical
  by_cases hST : S = T
  · subst T
    simp only [ite_true]
    calc
      (∏ r : Fin n,
          (if r ∈ S then if r ∈ S then θ r else 0 else if r ∈ S then 0 else 1))
          =
        ∏ r : Fin n, if r ∈ S then θ r else 1 := by
        refine Finset.prod_congr rfl ?_
        intro r _hr
        by_cases hrS : r ∈ S <;> simp [hrS]
      _ = ∏ r ∈ S, θ r := by
        rw [← Finset.prod_filter]
        refine Finset.prod_congr ?_ ?_
        · ext r
          simp
        · intro r _hr
          simp
  · have hdiff :
        ∃ r : Fin n, (r ∈ S ∧ r ∉ T) ∨ (r ∉ S ∧ r ∈ T) := by
      by_contra hnone
      apply hST
      ext r
      by_cases hS : r ∈ S <;> by_cases hT : r ∈ T
      · simp [hS, hT]
      · exact False.elim (hnone ⟨r, Or.inl ⟨hS, hT⟩⟩)
      · exact False.elim (hnone ⟨r, Or.inr ⟨hS, hT⟩⟩)
      · simp [hS, hT]
    rcases hdiff with ⟨r, hdiff⟩
    rw [ite_eq_right hST]
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    rcases hdiff with hleft | hright
    · simp [hleft.1, hleft.2]
    · simp [hright.1, hright.2]

/-- Under the product of bivariate Gaussians with correlations `θ r`, the mixed moment
`E[∏_{r ∈ S} x_r · ∏_{r ∈ T} y_r]` is `∏_{r ∈ S} θ r` if `S = T` and `0` otherwise. -/
theorem integral_diagonalBivariateGaussianPi_support_monomial_cross
    (θ : Fin n → ℝ) (S T : Finset (Fin n)) :
    (∫ xy : Fin n → ℝ × ℝ,
        (∏ r ∈ S, (xy r).1) * (∏ r ∈ T, (xy r).2)
        ∂diagonalBivariateGaussianPi n θ)
      =
    if S = T then ∏ r ∈ S, θ r else 0 := by
  classical
  have hpoint :
      (fun xy : Fin n → ℝ × ℝ =>
          (∏ r ∈ S, (xy r).1) * (∏ r ∈ T, (xy r).2))
        =
      fun xy : Fin n → ℝ × ℝ =>
        ∏ r : Fin n, diagonalSupportFactor S T r (xy r) := by
    funext xy
    exact (prod_diagonalSupportFactor_eq_support_products S T xy).symm
  calc
    (∫ xy : Fin n → ℝ × ℝ,
        (∏ r ∈ S, (xy r).1) * (∏ r ∈ T, (xy r).2)
        ∂diagonalBivariateGaussianPi n θ)
        =
      ∫ xy : Fin n → ℝ × ℝ,
        ∏ r : Fin n, diagonalSupportFactor S T r (xy r)
        ∂diagonalBivariateGaussianPi n θ := by
        rw [hpoint]
    _ =
      ∏ r : Fin n,
        ∫ p : ℝ × ℝ, diagonalSupportFactor S T r p ∂bivariateGaussian (θ r) := by
        unfold diagonalBivariateGaussianPi
        rw [integral_fintype_prod_eq_prod]
    _ =
      ∏ r : Fin n,
        (if r ∈ S then
          if r ∈ T then θ r else 0
        else
          if r ∈ T then 0 else 1) := by
        refine Finset.prod_congr rfl ?_
        intro r _hr
        rw [integral_bivariateGaussian_diagonalSupportFactor]
    _ =
      if S = T then ∏ r ∈ S, θ r else 0 :=
        diagonalSupportMomentFactor_product θ S T

/-- The monomial form of `integral_diagonalBivariateGaussianPi_support_monomial_cross`: the mixed
moment of the Gaussian monomials of multi-indices `σ` and `τ` vanishes unless their supports
agree, and is the product of the correlations on the common support otherwise. -/
theorem integral_diagonalBivariateGaussianPi_gaussianMonomialEval_cross
    {N m : ℕ} (θ : Fin (gaussianCoeffTargetDim N m) → ℝ)
    (σ τ : MultiIndex N m) :
    (∫ xy : Fin (gaussianCoeffTargetDim N m) → ℝ × ℝ,
        gaussianMonomialEval σ (Gaussian.projFstPi xy) *
          gaussianMonomialEval τ (Gaussian.projSndPi xy)
        ∂diagonalBivariateGaussianPi (gaussianCoeffTargetDim N m) θ)
      =
    if gaussianMultiIndexSupport σ = gaussianMultiIndexSupport τ then
      ∏ r ∈ gaussianMultiIndexSupport σ, θ r
    else
      0 := by
  let S := gaussianMultiIndexSupport σ
  let T := gaussianMultiIndexSupport τ
  have hleft :
      (fun xy : Fin (gaussianCoeffTargetDim N m) → ℝ × ℝ =>
          gaussianMonomialEval σ (Gaussian.projFstPi xy))
        =
      fun xy : Fin (gaussianCoeffTargetDim N m) → ℝ × ℝ =>
        ∏ r ∈ S, (xy r).1 := by
    funext xy
    simpa [S, Gaussian.projFstPi] using
      gaussianMonomialEval_eq_supportProd σ (Gaussian.projFstPi xy)
  have hright :
      (fun xy : Fin (gaussianCoeffTargetDim N m) → ℝ × ℝ =>
          gaussianMonomialEval τ (Gaussian.projSndPi xy))
        =
      fun xy : Fin (gaussianCoeffTargetDim N m) → ℝ × ℝ =>
        ∏ r ∈ T, (xy r).2 := by
    funext xy
    simpa [T, Gaussian.projSndPi] using
      gaussianMonomialEval_eq_supportProd τ (Gaussian.projSndPi xy)
  calc
    (∫ xy : Fin (gaussianCoeffTargetDim N m) → ℝ × ℝ,
        gaussianMonomialEval σ (Gaussian.projFstPi xy) *
          gaussianMonomialEval τ (Gaussian.projSndPi xy)
        ∂diagonalBivariateGaussianPi (gaussianCoeffTargetDim N m) θ)
        =
      ∫ xy : Fin (gaussianCoeffTargetDim N m) → ℝ × ℝ,
        (∏ r ∈ S, (xy r).1) * (∏ r ∈ T, (xy r).2)
        ∂diagonalBivariateGaussianPi (gaussianCoeffTargetDim N m) θ := by
        congr 1
        funext xy
        rw [congrFun hleft xy, congrFun hright xy]
    _ =
      if S = T then ∏ r ∈ S, θ r else 0 :=
        integral_diagonalBivariateGaussianPi_support_monomial_cross θ S T
    _ =
      if gaussianMultiIndexSupport σ = gaussianMultiIndexSupport τ then
        ∏ r ∈ gaussianMultiIndexSupport σ, θ r
      else
        0 := by
        rfl

theorem mem_gaussianMultiIndexSupport_iff
    {N m : ℕ} (σ : MultiIndex N m)
    (r : Fin (gaussianCoeffTargetDim N m)) :
    r ∈ gaussianMultiIndexSupport σ
      ↔
    ∃ i : Fin N, σ i ≠ 0 ∧ gaussianCoeffFlatIndex i (σ i) = r := by
  unfold gaussianMultiIndexSupport
  constructor
  · intro hr
    obtain ⟨i, hi, hir⟩ := Finset.mem_map.mp hr
    change gaussianCoeffFlatIndex i (σ i) = r at hir
    exact ⟨i, (Finset.mem_filter.mp hi).2, hir⟩
  · rintro ⟨i, hi, hir⟩
    apply Finset.mem_map.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, ?_⟩
    change gaussianCoeffFlatIndex i (σ i) = r
    exact hir

/-- A multi-index is determined by its Gaussian support, so the mixed moment of
`integral_diagonalBivariateGaussianPi_gaussianMonomialEval_cross` is nonzero only for `σ = τ`. -/
theorem gaussianMultiIndexSupport_eq_iff
    {N m : ℕ} (σ τ : MultiIndex N m) :
    gaussianMultiIndexSupport σ = gaussianMultiIndexSupport τ
      ↔
    σ = τ := by
  constructor
  · intro hsupport
    funext i
    by_cases hσ0 : σ i = 0
    · by_cases hτ0 : τ i = 0
      · simp [hσ0, hτ0]
      · have hτmem :
            gaussianCoeffFlatIndex i (τ i) ∈ gaussianMultiIndexSupport τ := by
          rw [mem_gaussianMultiIndexSupport_iff]
          exact ⟨i, hτ0, rfl⟩
        have hσmem :
            gaussianCoeffFlatIndex i (τ i) ∈ gaussianMultiIndexSupport σ := by
          simpa [hsupport] using hτmem
        rcases (mem_gaussianMultiIndexSupport_iff σ
            (gaussianCoeffFlatIndex i (τ i))).mp hσmem with
          ⟨j, hσj, hflat⟩
        have hpair :
            (j, σ j) = (i, τ i) :=
          (finProdFinEquiv (m := N) (n := m + 1)).injective hflat
        have hji : j = i := congrArg Prod.fst hpair
        exact False.elim (hσj (by simp [hji, hσ0]))
    · have hσmem :
          gaussianCoeffFlatIndex i (σ i) ∈ gaussianMultiIndexSupport σ := by
        rw [mem_gaussianMultiIndexSupport_iff]
        exact ⟨i, hσ0, rfl⟩
      have hτmem :
          gaussianCoeffFlatIndex i (σ i) ∈ gaussianMultiIndexSupport τ := by
        simpa [hsupport] using hσmem
      rcases (mem_gaussianMultiIndexSupport_iff τ
          (gaussianCoeffFlatIndex i (σ i))).mp hτmem with
        ⟨j, hτj, hflat⟩
      have hpair :
          (j, τ j) = (i, σ i) :=
        (finProdFinEquiv (m := N) (n := m + 1)).injective hflat
      have hji : j = i := congrArg Prod.fst hpair
      have hτeq : τ j = σ i := congrArg Prod.snd hpair
      simpa [hji] using hτeq.symm
  · intro h
    subst h
    rfl

end

end Invariance.Mossel
