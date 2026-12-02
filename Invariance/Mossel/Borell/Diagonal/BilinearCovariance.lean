import Invariance.Mossel.Borell.Diagonal.Covariance

/-!
# Bilinear covariance of the diagonal bivariate Gaussian law

This file turns the coordinate covariance matrix of the diagonal Gaussian law into the finite
bilinear form `E[⟨u,X⟩⟨v,Y⟩] = ∑ᵢ uᵢ vᵢ θᵢ` used in the singular value decomposition (SVD) step
of the proof of Corollary 5.2 of Mossel, *Gaussian bounds for noise correlation of functions*.
-/

namespace Invariance.Mossel
open Gaussian

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- The Gaussian coupling map is measurable (it is a continuous linear map). -/
lemma measurable_gaussianCoupling (ρ : ℝ) : Measurable (gaussianCoupling ρ) :=
  (gaussianCoupling ρ).continuous.measurable

/-- Left linear form on the first component of a diagonal bivariate Gaussian vector. -/
def diagonalLeftLinearForm (u : Fin n → ℝ) (xy : Fin n → ℝ × ℝ) : ℝ :=
  ∑ i : Fin n, u i * (xy i).1

/-- Right linear form on the second component of a diagonal bivariate Gaussian vector. -/
def diagonalRightLinearForm (v : Fin n → ℝ) (xy : Fin n → ℝ × ℝ) : ℝ :=
  ∑ i : Fin n, v i * (xy i).2

/-- Diagonal cross-covariance bilinear form with coordinate correlations `θ`. -/
def diagonalCrossBilinear (θ u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i * θ i

lemma integrable_bivariateGaussian_fst (ρ : ℝ) :
    Integrable (fun p : ℝ × ℝ => p.1) (bivariateGaussian ρ) := by
  let γ : Measure ℝ := gaussianReal 0 1
  unfold bivariateGaussian
  rw [integrable_map_measure measurable_fst.aestronglyMeasurable
    (measurable_gaussianCoupling ρ).aemeasurable]
  simpa [Function.comp_def, gaussianCoupling, γ] using
    (Integrable.comp_fst Gaussian.integrable_id_gaussianReal γ)

lemma integrable_bivariateGaussian_snd (ρ : ℝ) :
    Integrable (fun p : ℝ × ℝ => p.2) (bivariateGaussian ρ) := by
  let γ : Measure ℝ := gaussianReal 0 1
  unfold bivariateGaussian
  rw [integrable_map_measure measurable_snd.aestronglyMeasurable
    (measurable_gaussianCoupling ρ).aemeasurable]
  have h1 : Integrable (fun z : ℝ × ℝ => ρ * z.1) (γ.prod γ) :=
    (Integrable.comp_fst Gaussian.integrable_id_gaussianReal γ).const_mul ρ
  have h2 :
      Integrable
        (fun z : ℝ × ℝ => Real.sqrt (1 - ρ ^ 2) * z.2) (γ.prod γ) :=
    (Integrable.comp_snd Gaussian.integrable_id_gaussianReal γ).const_mul _
  change Integrable
    (fun z : ℝ × ℝ => ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2) (γ.prod γ)
  have hsum_fun :
      ((fun z : ℝ × ℝ => ρ * z.1) +
          fun z : ℝ × ℝ => Real.sqrt (1 - ρ ^ 2) * z.2) =
        fun z : ℝ × ℝ => ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2 := by
    funext z
    simp [Pi.add_apply]
  rw [← hsum_fun]
  exact h1.add h2

lemma integrable_bivariateGaussian_fst_mul_snd (ρ : ℝ) :
    Integrable (fun p : ℝ × ℝ => p.1 * p.2) (bivariateGaussian ρ) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let F : ℝ × ℝ → ℝ := fun p => p.1 * p.2
  have hFmeas : Measurable F := by
    fun_prop
  unfold bivariateGaussian
  change Integrable F
    (Measure.map (gaussianCoupling ρ) (γ.prod γ))
  rw [integrable_map_measure hFmeas.aestronglyMeasurable
    (measurable_gaussianCoupling ρ).aemeasurable]
  have h1 : Integrable (fun z : ℝ × ℝ => ρ * z.1 ^ (2 : ℕ)) (γ.prod γ) :=
    (Integrable.comp_fst Gaussian.integrable_sq_gaussianReal γ).const_mul ρ
  have h2 :
      Integrable
        (fun z : ℝ × ℝ => Real.sqrt (1 - ρ ^ 2) * (z.1 * z.2)) (γ.prod γ) :=
    (Integrable.mul_prod Gaussian.integrable_id_gaussianReal
      Gaussian.integrable_id_gaussianReal).const_mul _
  have hsum := h1.add h2
  refine hsum.congr ?_
  filter_upwards with z
  simp [gaussianCoupling]
  ring

lemma integrable_diagonalBivariateGaussianPi_eval_fst
    (θ : Fin n → ℝ) (i : Fin n) :
    Integrable (fun xy : Fin n → ℝ × ℝ => (xy i).1)
      (diagonalBivariateGaussianPi n θ) := by
  let F : ℝ × ℝ → ℝ := fun p => p.1
  have hF :
      Integrable F
        ((diagonalBivariateGaussianPi n θ).map
          (fun xy : Fin n → ℝ × ℝ => xy i)) := by
    rw [diagonalBivariateGaussianPi_map_eval (n := n) θ i]
    exact integrable_bivariateGaussian_fst (θ i)
  exact (integrable_map_measure (μ := diagonalBivariateGaussianPi n θ)
    (f := fun xy : Fin n → ℝ × ℝ => xy i) (g := F)
    (by simpa [F] using measurable_fst.aestronglyMeasurable)
    (measurable_pi_apply i).aemeasurable).mp hF

lemma integrable_diagonalBivariateGaussianPi_eval_snd
    (θ : Fin n → ℝ) (i : Fin n) :
    Integrable (fun xy : Fin n → ℝ × ℝ => (xy i).2)
      (diagonalBivariateGaussianPi n θ) := by
  let F : ℝ × ℝ → ℝ := fun p => p.2
  have hF :
      Integrable F
        ((diagonalBivariateGaussianPi n θ).map
          (fun xy : Fin n → ℝ × ℝ => xy i)) := by
    rw [diagonalBivariateGaussianPi_map_eval (n := n) θ i]
    exact integrable_bivariateGaussian_snd (θ i)
  exact (integrable_map_measure (μ := diagonalBivariateGaussianPi n θ)
    (f := fun xy : Fin n → ℝ × ℝ => xy i) (g := F)
    (by simpa [F] using measurable_snd.aestronglyMeasurable)
    (measurable_pi_apply i).aemeasurable).mp hF

lemma integrable_diagonalBivariateGaussianPi_eval_cross
    (θ : Fin n → ℝ) (i j : Fin n) :
    Integrable (fun xy : Fin n → ℝ × ℝ => (xy i).1 * (xy j).2)
      (diagonalBivariateGaussianPi n θ) := by
  by_cases hij : i = j
  · subst j
    let F : ℝ × ℝ → ℝ := fun p => p.1 * p.2
    have hFmeas : Measurable F := by
      fun_prop
    have hF :
        Integrable F
          ((diagonalBivariateGaussianPi n θ).map
            (fun xy : Fin n → ℝ × ℝ => xy i)) := by
      rw [diagonalBivariateGaussianPi_map_eval (n := n) θ i]
      exact integrable_bivariateGaussian_fst_mul_snd (θ i)
    exact (integrable_map_measure (μ := diagonalBivariateGaussianPi n θ)
      (f := fun xy : Fin n → ℝ × ℝ => xy i) (g := F)
      hFmeas.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp hF
  · let μ : Measure (Fin n → ℝ × ℝ) := diagonalBivariateGaussianPi n θ
    let X : (Fin n → ℝ × ℝ) → ℝ := fun xy => (xy i).1
    let Y : (Fin n → ℝ × ℝ) → ℝ := fun xy => (xy j).2
    have hcoord :
        iIndepFun (fun l : Fin n => fun xy : Fin n → ℝ × ℝ => xy l) μ := by
      dsimp [μ, diagonalBivariateGaussianPi]
      exact iIndepFun_pi
        (μ := fun l : Fin n => bivariateGaussian (θ l))
        (X := fun _ p => p)
        (fun _ => aemeasurable_id)
    have hpairs :
        (fun xy : Fin n → ℝ × ℝ => xy i) ⟂ᵢ[μ]
          (fun xy : Fin n → ℝ × ℝ => xy j) :=
      hcoord.indepFun hij
    have hXY : X ⟂ᵢ[μ] Y := by
      have hcomp := hpairs.comp measurable_fst measurable_snd
      simpa [X, Y, Function.comp_def] using hcomp
    have hX : Integrable X μ := by
      simpa [X, μ] using integrable_diagonalBivariateGaussianPi_eval_fst θ i
    have hY : Integrable Y μ := by
      simpa [Y, μ] using integrable_diagonalBivariateGaussianPi_eval_snd θ j
    have hmul_fun :
        X * Y = fun xy : Fin n → ℝ × ℝ => (xy i).1 * (xy j).2 := by
      funext xy
      simp [X, Y, Pi.mul_apply]
    rw [← hmul_fun]
    exact hXY.integrable_mul hX hY

/--
Bilinear covariance identity for the diagonal bivariate Gaussian product law: the cross-moment of
the linear forms `⟨u,X⟩` and `⟨v,Y⟩` is `diagonalCrossBilinear θ u v`. This is the diagonal case
of the covariance computation in the proof of Mossel's Corollary 5.2.
-/
theorem integral_diagonalBivariateGaussianPi_linear_cross_moment
    (θ u v : Fin n → ℝ) :
    ∫ xy : Fin n → ℝ × ℝ,
        diagonalLeftLinearForm u xy * diagonalRightLinearForm v xy
        ∂(diagonalBivariateGaussianPi n θ) =
      diagonalCrossBilinear θ u v := by
  classical
  have h_expand :
      (fun xy : Fin n → ℝ × ℝ =>
          diagonalLeftLinearForm u xy * diagonalRightLinearForm v xy) =
        fun xy : Fin n → ℝ × ℝ =>
          ∑ i : Fin n, ∑ j : Fin n,
            (u i * v j) * ((xy i).1 * (xy j).2) := by
    funext xy
    rw [diagonalLeftLinearForm, diagonalRightLinearForm, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _hi
    refine Finset.sum_congr rfl ?_
    intro j _hj
    ring
  calc
    ∫ xy : Fin n → ℝ × ℝ,
        diagonalLeftLinearForm u xy * diagonalRightLinearForm v xy
        ∂(diagonalBivariateGaussianPi n θ)
        =
      ∫ xy : Fin n → ℝ × ℝ,
        ∑ i : Fin n, ∑ j : Fin n,
          (u i * v j) * ((xy i).1 * (xy j).2)
        ∂(diagonalBivariateGaussianPi n θ) := by
          rw [h_expand]
    _ =
      ∑ i : Fin n, ∑ j : Fin n,
        ∫ xy : Fin n → ℝ × ℝ,
          (u i * v j) * ((xy i).1 * (xy j).2)
          ∂(diagonalBivariateGaussianPi n θ) := by
          rw [integral_finsetSum]
          · refine Finset.sum_congr rfl ?_
            intro i _hi
            rw [integral_finsetSum]
            intro j _hj
            exact (integrable_diagonalBivariateGaussianPi_eval_cross θ i j).const_mul _
          · intro i _hi
            refine integrable_finsetSum (s := Finset.univ) ?_
            intro j _hj
            exact (integrable_diagonalBivariateGaussianPi_eval_cross θ i j).const_mul _
    _ =
      ∑ i : Fin n, ∑ j : Fin n,
        (u i * v j) * (if i = j then θ i else 0) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          refine Finset.sum_congr rfl ?_
          intro j _hj
          rw [integral_const_mul]
          rw [diagonalBivariateGaussianPi_eval_cross_moment (n := n) θ i j]
    _ = diagonalCrossBilinear θ u v := by
          unfold diagonalCrossBilinear
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _hj hji
            simp [hji.symm]
          · intro hi
            simp at hi

end

end Invariance.Mossel
