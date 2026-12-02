import ForMathlib.Analysis.CauchySchwarzTriangle
import Gaussian.Isoperimetry.Euclidean.Distance
import Gaussian.Isoperimetry.Euclidean.LinearFunctional
import Gaussian.Isoperimetry.Euclidean.HalfspaceMeasure
import Gaussian.CDF.Basic
open Finset

namespace Gaussian
open ForMathlib

open BigOperators Real _root_.MeasureTheory

variable {n : ℕ}

/-!
# Thickening of a half-space in `EuclideanSpace`

For a unit vector `v`, the Euclidean `s`-thickening of the half-space `{x : ⟨v,x⟩ ≤ t}` in
`EuclideanSpace ℝ (Fin n)` is the open half-space `{x : ⟨v,x⟩ < t + s}`
(`halfspace_thickening_eq_open`), and its Gaussian measure is `Φ(t + s)`
(`halfspace_thickening_measure_euclidean`). Half-spaces are the equality cases of the Gaussian
isoperimetric inequality.
-/

/-- For a unit vector `v` (`∑ vᵢ² = 1`) and `s > 0`, the Euclidean `s`-thickening of the
half-space `H = {x : ⟨v,x⟩ ≤ t}` is the open half-space `{x : ⟨v,x⟩ < t + s}`.

By Cauchy–Schwarz, moving a distance `< s` changes `⟨v,x⟩` by less than `s`; conversely, a point
with `t < ⟨v,x⟩ < t + s` is at distance `⟨v,x⟩ - t` from its projection `x - (⟨v,x⟩ - t) v ∈ H`.
-/
lemma halfspace_thickening_eq_open {n : ℕ} (v : Fin n → ℝ) (hv : ∑ i, (v i)^2 = 1)
    (t s : ℝ) (hs : 0 < s) :
    let H := {x : EuclideanSpace ℝ (Fin n) | ∑ i, v i * (WithLp.ofLp x i) ≤ t}
    Metric.thickening s H = {x : EuclideanSpace ℝ (Fin n) | ∑ i, v i * (WithLp.ofLp x i) < t + s} := by
  intro H
  ext x
  simp only [Metric.mem_thickening_iff, Set.mem_ofPred_eq]
  constructor
  · -- Forward: x ∈ thickening s H implies ⟨v,x⟩ < t + s
    intro ⟨y, hy, hxy⟩
    have hy' : ∑ i, v i * (WithLp.ofLp y i) ≤ t := hy
    have h_linear : ∑ i, v i * (WithLp.ofLp x i) =
        (∑ i, v i * (WithLp.ofLp y i)) + ∑ i, v i * (WithLp.ofLp x i - WithLp.ofLp y i) := by
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    -- Cauchy–Schwarz: `|⟨v, x - y⟩| ≤ √(∑ vᵢ²) · √(∑ (xᵢ - yᵢ)²) = dist x y`
    have h_cs : |∑ i, v i * (WithLp.ofLp x i - WithLp.ofLp y i)| ≤ dist x y := by
      have h_cs_sum := abs_sum_mul_le_sqrt_sum_sq_of_unit v
        (fun i => WithLp.ofLp x i - WithLp.ofLp y i) hv
      -- For EuclideanSpace: dist x y = √(∑ (xᵢ - yᵢ)²)
      rw [euclideanSpace_dist_eq_sqrt_sum_sq]
      exact h_cs_sum
    have h_bound : ∑ i, v i * (WithLp.ofLp x i - WithLp.ofLp y i) < s :=
      (abs_lt.mp (lt_of_le_of_lt h_cs hxy)).2
    linarith
  · -- Backward: ⟨v,x⟩ < t + s implies x ∈ thickening s H
    intro hx
    by_cases hx_in : ∑ i, v i * (WithLp.ofLp x i) ≤ t
    · -- Case 1: x ∈ H already
      exact ⟨x, hx_in, by simp only [dist_self]; exact hs⟩
    · -- Case 2: x ∉ H, project to boundary y = x - d • v
      push Not at hx_in
      set d := (∑ i, v i * (WithLp.ofLp x i)) - t with hd_def
      have hd_pos : 0 < d := by linarith
      have hd_lt_s : d < s := by linarith
      set y := x - d • (WithLp.toLp 2 v) with hy_def
      use y
      constructor
      · -- y ∈ H: ⟨v,y⟩ = t
        show ∑ i, v i * (WithLp.ofLp y i) ≤ t
        have h1 : ∀ i, WithLp.ofLp y i = WithLp.ofLp x i - d * v i := fun i => by
          simp only [hy_def, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul,
                     Pi.smul_apply, smul_eq_mul]
        simp_rw [h1]
        have h_expand : ∑ i, v i * (WithLp.ofLp x i - d * v i) =
            (∑ i, v i * (WithLp.ofLp x i)) - d * ∑ i, v i * v i := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          congr 1; rw [Finset.mul_sum]; congr 1; ext i; ring
        rw [h_expand]
        have h_norm_sq : ∑ i, v i * v i = 1 := by convert hv using 1; congr 1; ext i; ring
        rw [h_norm_sq, mul_one]; linarith
      · -- dist x y = d < s
        rw [euclideanSpace_dist_smul_unit x v hv d, abs_of_pos hd_pos]
        exact hd_lt_s

/-- Half-space thickening formula in the Euclidean metric. For a unit vector `v`
(`∑ vᵢ² = 1`), `s > 0`, the half-space `H = {x : ⟨v,x⟩ ≤ t}` and the standard Gaussian measure on
`EuclideanSpace ℝ (Fin n)`:
- `γ(H) = Φ(t)`, where `Φ` is the standard normal CDF;
- `thickening s H = {x : ⟨v,x⟩ < t + s}`;
- `γ(thickening s H) = Φ(t + s)`. -/
lemma halfspace_thickening_measure_euclidean {n : ℕ} (v : Fin n → ℝ) (hv : ∑ i, (v i)^2 = 1) (t s : ℝ) (hs : 0 < s) :
    let μn := gaussianPiEuclidean n
    let H := {x : EuclideanSpace ℝ (Fin n) | ∑ i, v i * (WithLp.ofLp x i) ≤ t}
    -- Half-space measure equals CDF
    μn.real H = stdNormalCDF t ∧
    -- Thickening of half-space is an open half-space
    Metric.thickening s H = {x : EuclideanSpace ℝ (Fin n) | ∑ i, v i * (WithLp.ofLp x i) < t + s} ∧
    -- Thickening measure equals shifted CDF
    μn.real (Metric.thickening s H) = stdNormalCDF (t + s) := by
  intro μn H
  refine ⟨?measure_eq, ?thickening_eq, ?thickening_measure_eq⟩
  case measure_eq =>
    -- The measure computation: μ(H) = Φ(t)
    simp only [μn, H, gaussianPiEuclidean, MeasureTheory.Measure.real]
    have h_linear_meas : Measurable fun x : EuclideanSpace ℝ (Fin n) => ∑ i, v i * (WithLp.ofLp x i) :=
      linearFunctionalEuc_measurable v
    have hH_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∑ i, v i * (WithLp.ofLp x i) ≤ t} :=
      measurableSet_le h_linear_meas measurable_const
    -- Preimage under toLp is {y : Fin n → ℝ | ∑ vᵢ yᵢ ≤ t}
    have h_preimage : (MeasurableEquiv.toLp 2 (Fin n → ℝ)) ⁻¹'
        {x : EuclideanSpace ℝ (Fin n) | ∑ i, v i * (WithLp.ofLp x i) ≤ t} =
        {y : Fin n → ℝ | ∑ i, v i * y i ≤ t} := by
      ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.coe_toLp]
    rw [MeasureTheory.Measure.map_apply (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable hH_meas]
    rw [h_preimage]
    have h_pushforward := gaussianPi_map_linearFunctional v hv
    have hH_eq : {y : Fin n → ℝ | ∑ i, v i * y i ≤ t} = (linearFunctional v) ⁻¹' (Set.Iic t) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, linearFunctional]; rfl
    have h_ennreal_eq : (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
        {y : Fin n → ℝ | ∑ i, v i * y i ≤ t} = (ProbabilityTheory.gaussianReal 0 1) (Set.Iic t) := by
      calc (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
              {y : Fin n → ℝ | ∑ i, v i * y i ≤ t}
          = (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
              ((linearFunctional v) ⁻¹' (Set.Iic t)) := by rw [hH_eq]
        _ = (MeasureTheory.Measure.map (linearFunctional v)
              (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
              (Set.Iic t) := by
            rw [MeasureTheory.Measure.map_apply (linearFunctional_measurable v) measurableSet_Iic]
        _ = (ProbabilityTheory.gaussianReal 0 1) (Set.Iic t) := by rw [h_pushforward]
    rw [h_ennreal_eq]
    unfold stdNormalCDF
    rw [ProbabilityTheory.cdf_eq_real]
    rfl
  case thickening_eq =>
    exact halfspace_thickening_eq_open v hv t s hs
  case thickening_measure_eq =>
    -- The measure computation: μ(thickening s H) = Φ(t + s)
    simp only [μn, H, gaussianPiEuclidean, MeasureTheory.Measure.real]
    rw [halfspace_thickening_eq_open v hv t s hs]
    have h_linear_meas : Measurable fun x : EuclideanSpace ℝ (Fin n) => ∑ i, v i * (WithLp.ofLp x i) :=
      linearFunctionalEuc_measurable v
    have hH_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∑ i, v i * (WithLp.ofLp x i) < t + s} :=
      measurableSet_lt h_linear_meas measurable_const
    have h_preimage : (MeasurableEquiv.toLp 2 (Fin n → ℝ)) ⁻¹'
        {x : EuclideanSpace ℝ (Fin n) | ∑ i, v i * (WithLp.ofLp x i) < t + s} =
        {y : Fin n → ℝ | ∑ i, v i * y i < t + s} := by
      ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.coe_toLp]
    rw [MeasureTheory.Measure.map_apply (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable hH_meas]
    rw [h_preimage]
    have h_pushforward := gaussianPi_map_linearFunctional v hv
    have hH_eq : {y : Fin n → ℝ | ∑ i, v i * y i < t + s} = (linearFunctional v) ⁻¹' (Set.Iio (t + s)) := rfl
    have h_ennreal_eq : (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
        {y : Fin n → ℝ | ∑ i, v i * y i < t + s} = (ProbabilityTheory.gaussianReal 0 1) (Set.Iio (t + s)) := by
      calc (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
              {y : Fin n → ℝ | ∑ i, v i * y i < t + s}
          = (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
              ((linearFunctional v) ⁻¹' (Set.Iio (t + s))) := by rfl
        _ = (MeasureTheory.Measure.map (linearFunctional v)
              (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
              (Set.Iio (t + s)) := by
            rw [MeasureTheory.Measure.map_apply (linearFunctional_measurable v) measurableSet_Iio]
        _ = (ProbabilityTheory.gaussianReal 0 1) (Set.Iio (t + s)) := by rw [h_pushforward]
    rw [h_ennreal_eq]
    -- `Iio` and `Iic` have the same measure, since the Gaussian has no atoms
    have h_iio_iic : (ProbabilityTheory.gaussianReal 0 1) (Set.Iio (t + s)) =
        (ProbabilityTheory.gaussianReal 0 1) (Set.Iic (t + s)) := by
      have h1ne0 : (1 : NNReal) ≠ 0 := one_ne_zero
      have h_noatoms : MeasureTheory.NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
        ProbabilityTheory.nullSingletonClass_gaussianReal h1ne0
      exact MeasureTheory.measure_congr MeasureTheory.Iio_ae_eq_Iic
    rw [h_iio_iic]
    unfold stdNormalCDF
    rw [ProbabilityTheory.cdf_eq_real]
    rfl

end Gaussian
