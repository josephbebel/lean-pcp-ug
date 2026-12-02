import Gaussian.Isoperimetry.Euclidean.GradNorm
import Gaussian.Isoperimetry.Roadmap
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

open Classical

variable {n : ℕ}

/-!
# Distance cutoffs and a.e. gradient bounds

If `f : ℝⁿ → ℝ` is `L`-Lipschitz for the Euclidean metric, then `eGradNorm f ≤ L` almost
everywhere for the Gaussian measure (`eGradNorm_ae_le_of_lipschitzWith`), by Rademacher's theorem
and absolute continuity of the Gaussian measure with respect to Lebesgue measure. This is applied
to the distance cutoff `distanceCutoff ε A x = max 0 (1 - infDist x A / ε)`, which equals `1` on
`A`, vanishes at distance `≥ ε` from `A`, takes values in `[0,1]`, is `1/ε`-Lipschitz, and so
has gradient norm at most `1/ε` almost everywhere (`eGradNorm_ae_le_distanceCutoff`). These
cutoffs approximate indicator functions of sets in the proof of the Gaussian isoperimetric
inequality from Bobkov's functional inequality.
-/

open ProbabilityTheory

/-- The standard Gaussian measure on `Fin n → ℝ` is absolutely continuous with respect to
Lebesgue measure. -/
lemma coordinateGaussian_absolutelyContinuous_volume (n : ℕ) :
    coordinateGaussian n ≪ (volume : Measure (Fin n → ℝ)) := by
  classical
  induction n with
  | zero =>
      -- Both measures are `dirac 0` on the unique point.
      have h1 : coordinateGaussian 0 = (Measure.dirac (0 : Fin 0 → ℝ)) := by
        simpa [coordinateGaussian] using (Measure.pi_of_empty (β := fun _ : Fin 0 => ℝ)
          (fun _ : Fin 0 => gaussianReal 0 1) (x := (0 : Fin 0 → ℝ)))
      have h2 : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (0 : Fin 0 → ℝ) := by
        simpa using (MeasureTheory.Measure.volume_pi_eq_dirac (ι := Fin 0) (α := fun _ : Fin 0 => ℝ)
          (x := (0 : Fin 0 → ℝ)))
      have : coordinateGaussian 0 = (volume : Measure (Fin 0 → ℝ)) := by simp [h1, h2]
      simpa [this] using Measure.absolutelyContinuous_of_eq this
  | succ n ih =>
      let e :
          (Fin (n + 1) → ℝ) ≃ᵐ (ℝ × (Fin n → ℝ)) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))

      have hmap :
          Measure.map e (coordinateGaussian (n + 1)) =
            (gaussianReal 0 1).prod (coordinateGaussian n) := by
        simpa [coordinateGaussian, e] using
          (MeasureTheory.measurePreserving_piFinSuccAbove
              (n := n) (α := fun _ : Fin (n + 1) => ℝ)
              (μ := fun _ : Fin (n + 1) => gaussianReal 0 1) (0 : Fin (n + 1))).map_eq

      have hcoord :
          coordinateGaussian (n + 1) =
            Measure.map e.symm ((gaussianReal 0 1).prod (coordinateGaussian n)) := by
        have := congrArg (Measure.map e.symm) hmap
        simpa [Measure.map_map, e.measurable, e.symm.measurable] using this

      have hvol :
          (volume : Measure (Fin (n + 1) → ℝ)) =
            Measure.map e.symm (volume : Measure (ℝ × (Fin n → ℝ))) := by
        have hmp : MeasurePreserving e := by
          simpa [e] using
            (MeasureTheory.volume_preserving_piFinSuccAbove
              (α := fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1)))
        have := congrArg (Measure.map e.symm) hmp.map_eq
        simpa [Measure.map_map, e.measurable, e.symm.measurable] using this

      have hgauss :
          gaussianReal 0 1 ≪ (volume : Measure ℝ) :=
        gaussianReal_absolutelyContinuous 0 (by simp)

      have hprod :
          (gaussianReal 0 1).prod (coordinateGaussian n) ≪
            (volume : Measure (ℝ × (Fin n → ℝ))) := by
        simpa [MeasureTheory.Measure.volume_eq_prod] using (hgauss.prod ih)

      have hmap_back :
          Measure.map e.symm ((gaussianReal 0 1).prod (coordinateGaussian n)) ≪
            Measure.map e.symm (volume : Measure (ℝ × (Fin n → ℝ))) :=
        Measure.AbsolutelyContinuous.map hprod e.symm.measurable

      simpa [hcoord, hvol] using hmap_back

/-- The standard Gaussian measure on `GaussianSpaceEuc n` is absolutely continuous with respect
to Lebesgue measure. -/
lemma gaussianMeasureEuc_absolutelyContinuous_volume (n : ℕ) :
    gaussianMeasureEuc n ≪ (volume : Measure (GaussianSpaceEuc n)) := by
  classical
  have hcoord : coordinateGaussian n ≪ (volume : Measure (Fin n → ℝ)) :=
    coordinateGaussian_absolutelyContinuous_volume n
  have hmap :=
    Measure.AbsolutelyContinuous.map hcoord (euclideanToCoord n).measurable
  have hvol :
      Measure.map (euclideanToCoord n) (volume : Measure (Fin n → ℝ)) =
        (volume : Measure (GaussianSpaceEuc n)) := by
    -- `euclideanToCoord n` is `WithLp.toLp 2`, which is volume-preserving.
    have hmp :
        MeasurePreserving
          (WithLp.toLp (p := (2 : ENNReal)) :
            (Fin n → ℝ) → WithLp (2 : ENNReal) (Fin n → ℝ)) := by
      simpa using (PiLp.volume_preserving_toLp (ι := Fin n))
    simpa [euclideanToCoord, MeasurableEquiv.coe_toLp] using hmp.map_eq
  simpa [gaussianMeasureEuc_eq_map, hvol] using hmap

/-- If `f` is `L`-Lipschitz on `GaussianSpaceEuc n`, then `eGradNorm f ≤ L` almost everywhere for
the Gaussian measure (Rademacher's theorem). -/
lemma eGradNorm_ae_le_of_lipschitzWith {n : ℕ} {f : GaussianSpaceEuc n → ℝ} {L : NNReal}
    (hf : LipschitzWith L f) :
    ∀ᵐ x ∂gaussianMeasureEuc n, eGradNorm f x ≤ (L : ℝ) := by
  classical
  have habs : gaussianMeasureEuc n ≪ (volume : Measure (GaussianSpaceEuc n)) :=
    gaussianMeasureEuc_absolutelyContinuous_volume n
  have hdiff_vol : ∀ᵐ x ∂(volume : Measure (GaussianSpaceEuc n)), DifferentiableAt ℝ f x :=
    hf.ae_differentiableAt (μ := volume)
  have hdiff : ∀ᵐ x ∂gaussianMeasureEuc n, DifferentiableAt ℝ f x :=
    (Filter.Eventually.filter_mono habs.ae_le) hdiff_vol
  filter_upwards [hdiff] with x hx
  -- Convert `eGradNorm` to `‖fderiv‖` and apply the standard Lipschitz bound on the derivative.
  have h1 : eGradNorm f x = ‖fderiv ℝ f x‖ := eGradNorm_eq_norm_fderiv' (n := n) f x hx
  have h2 : ‖fderiv ℝ f x‖ ≤ (L : ℝ) := by
    simpa using (norm_fderiv_le_of_lipschitz (𝕜 := ℝ) hf)
  simpa [h1] using h2

/-- A one-sided distance cutoff: `x ↦ max 0 (1 - infDist x A / ε)`. -/
noncomputable def distanceCutoff {n : ℕ} (ε : ℝ) (A : Set (GaussianSpaceEuc n)) :
    GaussianSpaceEuc n → ℝ :=
  fun x => max 0 (1 - Metric.infDist x A / ε)

lemma distanceCutoff_eq_one_of_mem {n : ℕ} {ε : ℝ} {A : Set (GaussianSpaceEuc n)}
    {x : GaussianSpaceEuc n} (hx : x ∈ A) :
    distanceCutoff (n := n) ε A x = 1 := by
  have hdist : Metric.infDist x A = 0 := Metric.infDist_zero_of_mem hx
  simp [distanceCutoff, hdist]

lemma distanceCutoff_eq_zero_of_le_infDist {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {A : Set (GaussianSpaceEuc n)} {x : GaussianSpaceEuc n} (hx : ε ≤ Metric.infDist x A) :
    distanceCutoff (n := n) ε A x = 0 := by
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hdiv : (1 : ℝ) ≤ Metric.infDist x A / ε := by
    have : (ε / ε : ℝ) ≤ Metric.infDist x A / ε :=
      div_le_div_of_nonneg_right hx (le_of_lt hε)
    simpa [hεne] using this
  have hle : 1 - Metric.infDist x A / ε ≤ 0 := sub_nonpos.mpr hdiv
  simp [distanceCutoff, max_eq_left hle]

lemma distanceCutoff_range {n : ℕ} {ε : ℝ} (hε : 0 < ε) (A : Set (GaussianSpaceEuc n))
    (x : GaussianSpaceEuc n) :
    0 ≤ distanceCutoff (n := n) ε A x ∧ distanceCutoff (n := n) ε A x ≤ 1 := by
  constructor
  · simp [distanceCutoff]
  · have hsub : (1 : ℝ) - Metric.infDist x A / ε ≤ 1 := by
      have hinf : 0 ≤ Metric.infDist x A / ε :=
        div_nonneg Metric.infDist_nonneg (le_of_lt hε)
      linarith
    have hmax : max 0 ((1 : ℝ) - Metric.infDist x A / ε) ≤ 1 :=
      max_le (by norm_num) hsub
    simpa [distanceCutoff] using hmax

private lemma lipschitzWith_div_const (ε : ℝ) :
    LipschitzWith ‖((1 / ε : ℝ))‖₊ fun r : ℝ => r / ε := by
  classical
  refine LipschitzWith.of_dist_le_mul (fun r s => ?_)
  -- `dist (r/ε) (s/ε) = ‖(1/ε)‖ * dist r s`
  have hEq : dist (r / ε) (s / ε) = (‖(1 / ε : ℝ)‖₊ : ℝ) * dist r s := by
    calc
      dist (r / ε) (s / ε)
          = |r * ε⁻¹ - s * ε⁻¹| := by simp [Real.dist_eq, div_eq_mul_inv]
      _ = |r - s| * |ε|⁻¹ := by
          have hlin : r * ε⁻¹ - s * ε⁻¹ = (r - s) * ε⁻¹ := by
            simpa using (sub_mul r s (ε⁻¹)).symm
          simp [hlin, abs_mul, abs_inv]
      _ = (‖(1 / ε : ℝ)‖₊ : ℝ) * dist r s := by
          simp [Real.dist_eq, Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
  exact le_of_eq hEq

lemma lipschitzWith_distanceCutoff {n : ℕ} {ε : ℝ} (A : Set (GaussianSpaceEuc n)) :
    LipschitzWith ‖((1 / ε : ℝ))‖₊ (distanceCutoff (n := n) ε A) := by
  classical
  -- `infDist` is 1-Lipschitz, then scale by `1/ε`, then subtract from 1, then apply `max 0`.
  have h_inf : LipschitzWith 1 (fun x : GaussianSpaceEuc n => Metric.infDist x A) :=
    Metric.lipschitz_infDist_pt A
  have h_div : LipschitzWith ‖((1 / ε : ℝ))‖₊ (fun x : GaussianSpaceEuc n => Metric.infDist x A / ε) := by
    simpa [Function.comp_def, one_mul] using (lipschitzWith_div_const ε).comp h_inf
  have h_one_sub : LipschitzWith 1 (fun r : ℝ => (1 : ℝ) - r) := by
    refine LipschitzWith.mk_one (fun r s => ?_)
    simp [Real.dist_eq, sub_eq_add_neg, add_comm]
  have h_aff :
      LipschitzWith ‖((1 / ε : ℝ))‖₊ (fun x : GaussianSpaceEuc n => (1 : ℝ) - Metric.infDist x A / ε) := by
    simpa [Function.comp_def, one_mul] using h_one_sub.comp h_div
  change LipschitzWith ‖((1 / ε : ℝ))‖₊
    (fun x : GaussianSpaceEuc n => max 0 ((1 : ℝ) - Metric.infDist x A / ε))
  exact h_aff.const_max 0

/-- For `ε > 0`, the gradient norm of `distanceCutoff ε A` is at most `1/ε` almost everywhere for
the Gaussian measure. -/
lemma eGradNorm_ae_le_distanceCutoff {n : ℕ} {ε : ℝ} (hε : 0 < ε) (A : Set (GaussianSpaceEuc n)) :
    ∀ᵐ x ∂gaussianMeasureEuc n, eGradNorm (distanceCutoff (n := n) ε A) x ≤ 1 / ε := by
  have h :=
    eGradNorm_ae_le_of_lipschitzWith (n := n) (f := distanceCutoff (n := n) ε A)
      (lipschitzWith_distanceCutoff (n := n) A)
  filter_upwards [h] with x hx
  -- `‖1/ε‖ = 1/ε` for `ε > 0`.
  have hx' : eGradNorm (distanceCutoff (n := n) ε A) x ≤ |ε|⁻¹ := by
    simpa [Real.norm_eq_abs, div_eq_mul_inv, one_div, abs_inv] using hx
  simpa [abs_of_pos hε] using hx'

end Gaussian
