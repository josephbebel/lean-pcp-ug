import Gaussian.Bivariate.Coupling.Alternative
import Gaussian.Bivariate.Marginal
import Gaussian.Measure.Mean
open Finset

/-!
# Marginal transfer for products of bivariate Gaussians

Both marginals of the `n`-fold product of `bivariateGaussian ρ` are the `n`-dimensional
standard Gaussian (the second one for `0 < ρ < 1`), so integrability and `L²` membership
transfer from the standard Gaussian to each coordinate projection.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

/-- For every `ρ`, the image of the `n`-fold product of `bivariateGaussian ρ` under the first
coordinate projection `xy ↦ (i ↦ (xy i).1)` is the `n`-dimensional standard Gaussian `γⁿ`. -/
lemma bivariateGaussian_X_marginal (n : ℕ) (ρ : ℝ) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let X : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    μn.map X = γn := by
  -- `pi_map_pi`, and the first marginal of bivariateGaussian is N(0,1)
  simp only
  rw [MeasureTheory.Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable)]
  congr 1
  funext i
  -- (bivariateGaussian ρ).map Prod.fst = (bivariateGaussian ρ).fst = gaussianReal 0 1
  rw [← MeasureTheory.Measure.fst]
  exact bivariateGaussian_fst_marginal ρ

/-- For `0 < ρ < 1`, the image of the `n`-fold product of `bivariateGaussian ρ` under the second
coordinate projection is the `n`-dimensional standard Gaussian `γⁿ`. -/
lemma bivariateGaussian_Y_marginal (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let Y : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    μn.map Y = γn := by
  simp only
  rw [MeasureTheory.Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable)]
  congr 1
  funext i
  -- (bivariateGaussian ρ).map Prod.snd = (bivariateGaussian ρ).snd = gaussianReal 0 1
  rw [← MeasureTheory.Measure.snd]
  exact bivariateGaussian_snd_marginal ρ (by
    rw [abs_of_pos hρ.1]
    exact hρ.2.le)

/-- If `φ` is integrable for `γⁿ`, then `xy ↦ φ(X(xy))` is integrable for the `n`-fold product of
`bivariateGaussian ρ`, where `X` is the first coordinate projection. -/
lemma integrable_comp_X_of_integrable {n : ℕ} {ρ : ℝ} {φ : (Fin n → ℝ) → ℝ}
    (hφ_int : MeasureTheory.Integrable φ
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    MeasureTheory.Integrable (fun xy : Fin n → ℝ × ℝ => φ (fun i => (xy i).1)) μn := by
  simp only
  have hX_meas : Measurable (fun (xy : Fin n → ℝ × ℝ) (i : Fin n) => (xy i).1) :=
    Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
  have hmarg : (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)).map
      (fun xy i => (xy i).1) =
      MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) :=
    bivariateGaussian_X_marginal n ρ
  -- `integrable_comp_aemeasurable`: g integrable for μ.map f gives g ∘ f integrable for μ
  rw [← hmarg] at hφ_int
  change MeasureTheory.Integrable
    (φ ∘ fun xy : Fin n → ℝ × ℝ => fun i => (xy i).1)
    (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ))
  exact MeasureTheory.Integrable.comp_aemeasurable hφ_int hX_meas.aemeasurable

/-- For `0 < ρ < 1`: if `φ` is integrable for `γⁿ`, then `xy ↦ φ(Y(xy))` is integrable for the
`n`-fold product of `bivariateGaussian ρ`, where `Y` is the second coordinate projection. -/
lemma integrable_comp_Y_of_integrable {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    {φ : (Fin n → ℝ) → ℝ}
    (hφ_int : MeasureTheory.Integrable φ
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    MeasureTheory.Integrable (fun xy : Fin n → ℝ × ℝ => φ (fun i => (xy i).2)) μn := by
  simp only
  have hY_meas : Measurable (fun (xy : Fin n → ℝ × ℝ) (i : Fin n) => (xy i).2) :=
    Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i))
  have hmarg : (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)).map
      (fun xy i => (xy i).2) =
      MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) :=
    bivariateGaussian_Y_marginal n ρ hρ
  rw [← hmarg] at hφ_int
  change MeasureTheory.Integrable
    (φ ∘ fun xy : Fin n → ℝ × ℝ => fun i => (xy i).2)
    (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ))
  exact MeasureTheory.Integrable.comp_aemeasurable hφ_int hY_meas.aemeasurable

/-- If `φ` is measurable and `φ²` is integrable for `γⁿ`, then `φ ∘ X ∈ L²` for the `n`-fold product
of `bivariateGaussian ρ`, where `X` is the first coordinate projection. -/
lemma memLp_two_comp_X_of_integrable_sq {n : ℕ} {ρ : ℝ} {φ : (Fin n → ℝ) → ℝ}
    (hφ_L2 : MeasureTheory.Integrable (fun x => φ x ^ 2)
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hφ_meas : Measurable φ) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let X : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    MeasureTheory.MemLp (φ ∘ X) 2 μn := by
  simp only
  have hX_meas : Measurable (fun (xy : Fin n → ℝ × ℝ) (i : Fin n) => (xy i).1) :=
    Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
  -- Convert Integrable (φ²) to MemLp φ 2
  have hφ_aesm : MeasureTheory.AEStronglyMeasurable φ
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    hφ_meas.aestronglyMeasurable
  have hφ_memLp : MeasureTheory.MemLp φ 2
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    MeasureTheory.memLp_two_iff_integrable_sq hφ_aesm |>.mpr hφ_L2
  -- Transfer MemLp via the marginal property
  have hmarg : (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)).map
      (fun xy i => (xy i).1) =
      MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) :=
    bivariateGaussian_X_marginal n ρ
  rw [← hmarg] at hφ_memLp
  exact MeasureTheory.MemLp.comp_of_map hφ_memLp hX_meas.aemeasurable

/-- For `0 < ρ < 1`: if `φ` is measurable and `φ²` is integrable for `γⁿ`, then `φ ∘ Y ∈ L²` for the
`n`-fold product of `bivariateGaussian ρ`, where `Y` is the second coordinate projection. -/
lemma memLp_two_comp_Y_of_integrable_sq {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    {φ : (Fin n → ℝ) → ℝ}
    (hφ_L2 : MeasureTheory.Integrable (fun x => φ x ^ 2)
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hφ_meas : Measurable φ) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let Y : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    MeasureTheory.MemLp (φ ∘ Y) 2 μn := by
  simp only
  have hY_meas : Measurable (fun (xy : Fin n → ℝ × ℝ) (i : Fin n) => (xy i).2) :=
    Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i))
  have hφ_aesm : MeasureTheory.AEStronglyMeasurable φ
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    hφ_meas.aestronglyMeasurable
  have hφ_memLp : MeasureTheory.MemLp φ 2
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    MeasureTheory.memLp_two_iff_integrable_sq hφ_aesm |>.mpr hφ_L2
  have hmarg : (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)).map
      (fun xy i => (xy i).2) =
      MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) :=
    bivariateGaussian_Y_marginal n ρ hρ
  rw [← hmarg] at hφ_memLp
  exact MeasureTheory.MemLp.comp_of_map hφ_memLp hY_meas.aemeasurable


end Gaussian
