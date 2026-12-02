import Gaussian.Measure.Basic
import Gaussian.Bivariate.Marginal

/-!
# Products of bivariate Gaussians

The `n`-fold product `bivariateGaussianPi n ρ` of `ρ`-correlated Gaussian pairs, its two
coordinate projections, and their marginals: each projection pushes the product forward to the
standard Gaussian `gaussianPi n`, so integrals of functions of one side reduce to Gaussian
integrals. These facts are used in the Borell noise-stability arguments.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- First coordinate projection for product bivariate Gaussians. -/
def projFstPi {n : ℕ} : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1

/-- Second coordinate projection for product bivariate Gaussians. -/
def projSndPi {n : ℕ} : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2

/-- The first product-coordinate projection is measurable. -/
lemma measurable_projFstPi {n : ℕ} : Measurable (projFstPi (n := n)) :=
  Measurable.of_eval (fun i => (measurable_pi_apply i).fst)

/-- The second product-coordinate projection is measurable. -/
lemma measurable_projSndPi {n : ℕ} : Measurable (projSndPi (n := n)) :=
  Measurable.of_eval (fun i => (measurable_pi_apply i).snd)

lemma measurableSet_projPi_both_mem {n : ℕ} (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    MeasurableSet {xy : Fin n → ℝ × ℝ | projFstPi xy ∈ A ∧ projSndPi xy ∈ A} :=
  (measurable_projFstPi hA).inter (measurable_projSndPi hA)

lemma measurableSet_projPi_crossing {n : ℕ} (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    MeasurableSet {xy : Fin n → ℝ × ℝ | projFstPi xy ∈ A ∧ projSndPi xy ∉ A} :=
  (measurable_projFstPi hA).inter (measurable_projSndPi hA.compl)

/-- The law of `n` independent `ρ`-correlated Gaussian pairs: the product measure of `n`
copies of `bivariateGaussian ρ` on `Fin n → ℝ × ℝ`. -/
def bivariateGaussianPi (n : ℕ) (ρ : ℝ) : MeasureTheory.Measure (Fin n → ℝ × ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)

lemma bivariateGaussianPi_map_projFst
    (ρ : ℝ) :
    (bivariateGaussianPi n ρ).map (projFstPi (n := n)) = gaussianPi n := by
  have h_ae : ∀ i : Fin n, AEMeasurable (Prod.fst : ℝ × ℝ → ℝ) (bivariateGaussian ρ) :=
    fun _ => measurable_fst.aemeasurable
  change (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)).map
      (fun xy i => (xy i).1) =
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  rw [MeasureTheory.Measure.pi_map_pi h_ae]
  congr
  funext i
  simpa [MeasureTheory.Measure.fst] using (bivariateGaussian_fst_marginal (ρ := ρ))

lemma bivariateGaussianPi_map_projSnd
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    (bivariateGaussianPi n ρ).map (projSndPi (n := n)) = gaussianPi n := by
  have h_ae : ∀ i : Fin n, AEMeasurable (Prod.snd : ℝ × ℝ → ℝ) (bivariateGaussian ρ) :=
    fun _ => measurable_snd.aemeasurable
  change (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)).map
      (fun xy i => (xy i).2) =
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  rw [MeasureTheory.Measure.pi_map_pi h_ae]
  congr
  funext i
  simpa [MeasureTheory.Measure.snd] using
    (bivariateGaussian_snd_marginal (ρ := ρ) (by
      rw [abs_of_pos hρ.1]
      exact hρ.2.le))

lemma integrable_of_measurable_range01
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    MeasureTheory.Integrable f (gaussianPi n) := by
  apply MeasureTheory.Integrable.of_bound (C := 1)
  · exact hf_meas.aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hf01 x).1]
    exact (hf01 x).2

lemma integrable_comp_projFstPi
    (ρ : ℝ)
    (f : (Fin n → ℝ) → ℝ)
    (hf_int : MeasureTheory.Integrable f (gaussianPi n)) :
    MeasureTheory.Integrable
      (fun xy => f (projFstPi (n := n) xy))
      (bivariateGaussianPi n ρ) := by
  have hf_int_map : MeasureTheory.Integrable
      f
      ((bivariateGaussianPi n ρ).map (projFstPi (n := n))) := by
    rw [bivariateGaussianPi_map_projFst (n := n) (ρ := ρ)]
    exact hf_int
  exact MeasureTheory.Integrable.comp_aemeasurable hf_int_map
    (measurable_projFstPi (n := n)).aemeasurable

lemma integrable_comp_projSndPi
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (f : (Fin n → ℝ) → ℝ)
    (hf_int : MeasureTheory.Integrable f (gaussianPi n)) :
    MeasureTheory.Integrable
      (fun xy => f (projSndPi (n := n) xy))
      (bivariateGaussianPi n ρ) := by
  have hf_int_map : MeasureTheory.Integrable
      f
      ((bivariateGaussianPi n ρ).map (projSndPi (n := n))) := by
    rw [bivariateGaussianPi_map_projSnd (n := n) (ρ := ρ) hρ]
    exact hf_int
  exact MeasureTheory.Integrable.comp_aemeasurable hf_int_map
    (measurable_projSndPi (n := n)).aemeasurable

lemma integral_comp_projFstPi
    (ρ : ℝ)
    (f : (Fin n → ℝ) → ℝ)
    (hf_int : MeasureTheory.Integrable f (gaussianPi n)) :
    ∫ xy, f (projFstPi (n := n) xy) ∂(bivariateGaussianPi n ρ) =
      ∫ x, f x ∂(gaussianPi n) := by
  have hf_ae : MeasureTheory.AEStronglyMeasurable
      f
      ((bivariateGaussianPi n ρ).map (projFstPi (n := n))) := by
    rw [bivariateGaussianPi_map_projFst (n := n) (ρ := ρ)]
    exact hf_int.1
  calc
    ∫ xy, f (projFstPi (n := n) xy) ∂(bivariateGaussianPi n ρ) =
        ∫ x, f x ∂((bivariateGaussianPi n ρ).map (projFstPi (n := n))) := by
          exact (MeasureTheory.integral_map
            (measurable_projFstPi (n := n)).aemeasurable hf_ae).symm
    _ = ∫ x, f x ∂(gaussianPi n) := by
          rw [bivariateGaussianPi_map_projFst (n := n) (ρ := ρ)]

lemma integral_comp_projSndPi
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (f : (Fin n → ℝ) → ℝ)
    (hf_int : MeasureTheory.Integrable f (gaussianPi n)) :
    ∫ xy, f (projSndPi (n := n) xy) ∂(bivariateGaussianPi n ρ) =
      ∫ x, f x ∂(gaussianPi n) := by
  have hf_ae : MeasureTheory.AEStronglyMeasurable
      f
      ((bivariateGaussianPi n ρ).map (projSndPi (n := n))) := by
    rw [bivariateGaussianPi_map_projSnd (n := n) (ρ := ρ) hρ]
    exact hf_int.1
  calc
    ∫ xy, f (projSndPi (n := n) xy) ∂(bivariateGaussianPi n ρ) =
        ∫ x, f x ∂((bivariateGaussianPi n ρ).map (projSndPi (n := n))) := by
          exact (MeasureTheory.integral_map
            (measurable_projSndPi (n := n)).aemeasurable hf_ae).symm
    _ = ∫ x, f x ∂(gaussianPi n) := by
          rw [bivariateGaussianPi_map_projSnd (n := n) (ρ := ρ) hρ]

end

end Gaussian
