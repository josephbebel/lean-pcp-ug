import ForMathlib.MeasureTheory.BoundedDensityIntegrable
import ForMathlib.Topology.MetricSpace.CthickeningTsupport
import Gaussian.Measure.Basic
import ForMathlib.MeasureTheory.RegularBumpApprox
import Gaussian.Perimeter.TestField.C1cDenseInC0
import Mathlib.Analysis.Convolution

/-!
# Smooth approximation of indicators (Gaussian, `C¹_c`)

This file implements the concrete approximation ingredients needed in the Section 6
GMT/Poincare chain (see `borelltodo.md`, P6-GMT-APPROX-1/2).

There are two main results:

1. **(P6-GMT-APPROX-1)** For any measurable set `A`, we build `φ : C¹_c` with `0 ≤ φ ≤ 1`
   such that `∫ |1_A - φ| dγ` is arbitrarily small.

2. **(P6-GMT-APPROX-2)** Given measurable `A,B`, we approximate both indicators by such
   `C¹_c` functions and bound the error when replacing the symmetric-difference measure
   `γ(A △ B)` by the `L²`-distance `∫ (φ - ψ)² dγ`.

These are not wrappers: the proofs explicitly use (a) regularity to get `C_c` indicator bumps
and (b) mollification by a nonnegative unit-mass kernel to upgrade to `C¹_c` while preserving
the `[0,1]` range.
-/

namespace Gaussian

open scoped BigOperators
open scoped Convolution
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

open ForMathlib Topology _root_.Metric
open scoped ZeroAtInfty CompactlySupported

namespace C1cScalar

abbrev E := Rn(n)

local notation3 "μhaar" => (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (E (n := n)))

lemma normed_convolution_mem_Icc_of_mem_Icc
    (μ : MeasureTheory.Measure (E (n := n)))
    [MeasureTheory.IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] [μ.IsAddHaarMeasure]
    (φb : ContDiffBump (0 : E (n := n))) (f : E (n := n) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x₀ : E (n := n)) :
    (φb.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x₀ ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hdef :
      (φb.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x₀ =
        ∫ t : E (n := n), (φb.normed μ t) * f (x₀ - t) ∂μ := by
    simp [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hnonneg :
      0 ≤ (∫ t : E (n := n), (φb.normed μ t) * f (x₀ - t) ∂μ) := by
    refine MeasureTheory.integral_nonneg ?_
    intro t
    exact mul_nonneg (φb.nonneg_normed (μ := μ) t) (hf (x₀ - t)).1
  have hle :
      (∫ t : E (n := n), (φb.normed μ t) * f (x₀ - t) ∂μ) ≤
        ∫ t : E (n := n), (φb.normed μ t) ∂μ := by
    refine MeasureTheory.integral_mono_of_nonneg ?_ (φb.integrable_normed (μ := μ)) ?_
    · filter_upwards with t
      exact mul_nonneg (φb.nonneg_normed (μ := μ) t) (hf (x₀ - t)).1
    · filter_upwards with t
      have ht0 : 0 ≤ φb.normed μ t := φb.nonneg_normed (μ := μ) t
      have hft : f (x₀ - t) ≤ 1 := (hf (x₀ - t)).2
      have : (φb.normed μ t) * f (x₀ - t) ≤ (φb.normed μ t) * (1 : ℝ) :=
        mul_le_mul_of_nonneg_left hft ht0
      simpa [mul_one] using this
  have hmass : (∫ t : E (n := n), φb.normed μ t ∂μ) = 1 := by
    simpa using (φb.integral_normed (μ := μ))
  refine ⟨?_, ?_⟩
  · simpa [hdef] using hnonneg
  · have : (∫ t : E (n := n), (φb.normed μ t) * f (x₀ - t) ∂μ) ≤ 1 :=
      le_trans hle (le_of_eq hmass)
    simpa [hdef] using this

/--
Upgrade a `C_c` function with values in `[0,1]` to a `C¹_c` function with values in `[0,1]`,
arbitrarily close in the `C₀` norm.

This is the same mollification construction as `exists_c1c_norm_sub_lt_of_cc`, but with the extra
range preservation needed for P6-GMT-APPROX.
-/
lemma exists_c1c_norm_sub_lt_of_cc_Icc
    (f : C_c(E (n := n), ℝ))
    (hfIcc : ∀ x, f.toContinuousMap x ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : C1cScalar n,
      (∀ x, (φ : E (n := n) → ℝ) x ∈ Set.Icc (0 : ℝ) 1) ∧
      ‖(ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ‖ < ε := by
  classical
  -- This is `C1cDenseInC0.exists_c1c_norm_sub_lt_of_cc` with one extra output:
  -- range preservation in `[0,1]` for `[0,1]`-valued inputs.
  let μ : MeasureTheory.Measure (E (n := n)) := .addHaar
  haveI : MeasureTheory.IsLocallyFiniteMeasure μ := by infer_instance
  haveI : μ.IsOpenPosMeasure := by infer_instance
  haveI : μ.IsAddHaarMeasure := by infer_instance
  have hε2 : 0 < ε / 2 := half_pos hε

  -- Compact support gives compact `tsupport`.
  let K : Set (E (n := n)) := tsupport (f : E (n := n) → ℝ)
  have hKc : IsCompact K := by
    simpa [K, HasCompactSupport] using (f.hasCompactSupport' : HasCompactSupport (f : E (n := n) → ℝ))
  have hKclosed : IsClosed K := by
    simpa [K] using (isClosed_tsupport (f := (f : E (n := n) → ℝ)))

  -- Use uniform continuity on the compact `cthickening 2 K`.
  let K2 : Set (E (n := n)) := cthickening (2 : ℝ) K
  have hK2c : IsCompact K2 := hKc.cthickening
  have hUC2 : UniformContinuousOn (f : E (n := n) → ℝ) K2 :=
    hK2c.uniformContinuousOn_of_continuous (by
      simpa using (f.toContinuousMap.continuous.continuousOn :
        ContinuousOn (f : E (n := n) → ℝ) K2))
  rcases Metric.uniformContinuousOn_iff.mp hUC2 (ε / 2) hε2 with ⟨δ, hδpos, hδ⟩

  -- Choose a mollifier radius `r ≤ min δ 1`.
  set r : ℝ := min δ 1 with hr
  have hrpos : 0 < r := lt_min hδpos zero_lt_one
  have hr0 : 0 ≤ r := hrpos.le
  have hr_le_δ : r ≤ δ := by simp [r]
  have hr_le_one : r ≤ 1 := by simp [r]

  -- Bump kernel of outer radius `r` and inner radius `r/2`.
  let φb : ContDiffBump (0 : E (n := n)) := ⟨r / 2, r, half_pos hrpos, half_lt_self hrpos⟩
  have hφbout : φb.rOut = r := rfl

  -- Mollified function.
  let g : E (n := n) → ℝ := (φb.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (f : E (n := n) → ℝ))

  have hf_aesm : MeasureTheory.AEStronglyMeasurable (f : E (n := n) → ℝ) μ :=
    (f.toContinuousMap.continuous.aestronglyMeasurable :
      MeasureTheory.AEStronglyMeasurable (f : E (n := n) → ℝ) μ)

  have hg_smooth : ContDiff ℝ 1 g := by
    have hφ_smooth : ContDiff ℝ (1 : ℕ∞) (fun x : E (n := n) => φb.normed μ x) :=
      φb.contDiff_normed
    have hφ_comp : HasCompactSupport (fun x : E (n := n) => φb.normed μ x) :=
      φb.hasCompactSupport_normed
    have hf_loc : MeasureTheory.LocallyIntegrable (f : E (n := n) → ℝ) μ :=
      (f.toContinuousMap.continuous.locallyIntegrable (μ := μ))
    have hg' : ContDiff ℝ (1 : ℕ∞) g := by
      simpa [g] using
        (hφ_comp.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)
          hφ_smooth hf_loc)
    simpa using hg'

  have hg_comp : HasCompactSupport g := by
    have hcf : HasCompactSupport (fun x : E (n := n) => φb.normed μ x) :=
      φb.hasCompactSupport_normed
    have hcg : HasCompactSupport (f : E (n := n) → ℝ) := f.hasCompactSupport'
    simpa [g] using (hcf.convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ) hcg)

  -- Oscillation estimate needed for the bump convolution bound.
  have hosc : ∀ x₀ : E (n := n), ∀ x ∈ ball x₀ φb.rOut, dist (f x) (f x₀) ≤ ε / 2 := by
    intro x₀ x hx
    by_cases hx0K1 : x₀ ∈ cthickening (1 : ℝ) K
    · -- Inside a thickening, both points lie in `K2`.
      have hx0K2 : x₀ ∈ K2 :=
        Metric.cthickening_mono (show (1 : ℝ) ≤ 2 by linarith) K hx0K1
      have hx_dist : dist x x₀ ≤ r := by
        have : dist x x₀ < φb.rOut := by simpa [Metric.mem_ball] using hx
        have : dist x x₀ < r := by simpa [hφbout] using this
        exact le_of_lt this
      have hxK2 : x ∈ K2 := by
        -- `x ∈ cthickening (r+1) K ⊆ cthickening 2 K`.
        have hxK1thick : x ∈ cthickening r (cthickening (1 : ℝ) K) :=
          mem_cthickening_of_dist_le x x₀ r (cthickening (1 : ℝ) K) hx0K1 hx_dist
        have hxKrad : x ∈ cthickening (r + 1) K :=
          mem_cthickening_add_of_mem_cthickening_cthickening (α := E (n := n)) (x := x)
            (hε := hr0) (hδ := by linarith) hxK1thick
        have hrad : cthickening (r + 1) K ⊆ cthickening (2 : ℝ) K := by
          have : r + 1 ≤ (2 : ℝ) := by linarith [hr_le_one]
          exact Metric.cthickening_mono this K
        exact hrad hxKrad
      have hx_lt_δ : dist x x₀ < δ := by
        have : dist x x₀ < r := by
          have : dist x x₀ < φb.rOut := by simpa [Metric.mem_ball] using hx
          simpa [hφbout] using this
        exact lt_of_lt_of_le this (by
          dsimp [r]
          exact min_le_left δ 1)
      exact (hδ x hxK2 x₀ hx0K2 hx_lt_δ).le
    · -- Outside the thickening radius `1`, both values are `0`.
      have hx0_notK : x₀ ∉ K := by
        intro hx0K
        exact hx0K1 ((Metric.self_subset_cthickening (δ := (1 : ℝ)) K) hx0K)
      have hx0_zero : f x₀ = 0 :=
        Cc.eq_zero_of_notMem_tsupport (f := f) (x := x₀) (by simpa [K] using hx0_notK)
      have hx_notK : x ∉ K := by
        exact notMem_of_notMem_cthickening_of_dist_le (α := E (n := n)) (s := K) (x₀ := x₀) (x := x)
          (hs := hKclosed) (hx₀ := hx0K1) (hx := by
            have : dist x x₀ < φb.rOut := by simpa [Metric.mem_ball] using hx
            have : dist x x₀ < r := by simpa [hφbout] using this
            exact le_of_lt this)
          (hr := hr_le_one)
      have hx_zero : f x = 0 :=
        Cc.eq_zero_of_notMem_tsupport (f := f) (x := x) (by simpa [K] using hx_notK)
      simp [hx0_zero, hx_zero, hε2.le]

  have hdist : ∀ x₀ : E (n := n), dist (g x₀) (f x₀) ≤ ε / 2 := by
    intro x₀
    refine ContDiffBump.dist_normed_convolution_le (φ := φb) (μ := μ) (x₀ := x₀)
      (g := (f : E (n := n) → ℝ)) hf_aesm ?_
    intro x hx
    exact hosc x₀ x hx

  let φ : C1cScalar n := ⟨g, hg_smooth, hg_comp⟩
  have hφIcc : ∀ x, (φ : E (n := n) → ℝ) x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    have hf' : ∀ y : E (n := n), (f : E (n := n) → ℝ) y ∈ Set.Icc (0 : ℝ) 1 := by
      intro y
      simpa using hfIcc y
    simpa [φ, g] using
      normed_convolution_mem_Icc_of_mem_Icc (n := n) (μ := μ) (φb := φb)
        (f := (f : E (n := n) → ℝ)) hf' x
  refine ⟨φ, hφIcc, ?_⟩

  -- Convert pointwise bound to a `C₀`-norm bound.
  have hnorm : ‖((ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ).toBCF‖ ≤ ε / 2 := by
    refine (BoundedContinuousFunction.norm_le
      (f := ((ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ).toBCF) (le_of_lt hε2)).2 ?_
    intro x
    have h := hdist x
    have h' : ‖g x - f x‖ ≤ ε / 2 := by
      simpa [dist_eq_norm] using h
    have : ‖((ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ) x‖ ≤ ε / 2 := by
      have h'' : ‖f x - g x‖ ≤ ε / 2 := by
        simpa [norm_sub_rev] using h'
      simpa [C1cScalar.toC0, φ, g, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h''
    simpa using this
  have : ‖(ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ‖ ≤ ε / 2 := by
    simpa using hnorm
  exact lt_of_le_of_lt this (half_lt_self hε)

end C1cScalar

/-! ## P6-GMT-APPROX-1: approximate indicators by `[0,1]`-valued `C¹_c` -/

theorem exists_c1cScalar_Icc_integral_abs_indicator_sub_le_gaussianPi
    (A : Set (Rn(n)))
    (hA : MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : C1cScalar n,
      (∀ x, (φ : Rn(n) → ℝ) x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∫ x : Rn(n), |A.indicator (fun _ : Rn(n) => (1 : ℝ)) x - (φ : Rn(n) → ℝ) x| ∂gaussianPi n) ≤ ε := by
  classical
  have hε2 : 0 < ε / 2 := half_pos hε
  haveI : MeasureTheory.IsFiniteMeasure (gaussianPi n) := by infer_instance
  haveI : (gaussianPi n).Regular := by infer_instance
  rcases ForMathlib.Measure.exists_cc_Icc_integral_abs_indicator_sub_le
      (X := Rn(n)) (μ := gaussianPi n) (A := A) hA (ε := ε / 2) hε2 with
    ⟨f, hfIcc, hfL1⟩
  rcases C1cScalar.exists_c1c_norm_sub_lt_of_cc_Icc (n := n) (f := f) (hfIcc := hfIcc)
      (ε := ε / 2) hε2 with
    ⟨φ, hφIcc, hφsup⟩
  refine ⟨φ, hφIcc, ?_⟩

  have htri : ∀ x : Rn(n),
      |A.indicator (fun _ : Rn(n) => (1 : ℝ)) x - (φ : Rn(n) → ℝ) x| ≤
        |A.indicator (fun _ : Rn(n) => (1 : ℝ)) x - (f : Rn(n) → ℝ) x| +
          |(f : Rn(n) → ℝ) x - (φ : Rn(n) → ℝ) x| := by
    intro x
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      (abs_sub_le (A.indicator (fun _ : Rn(n) => (1 : ℝ)) x) (f x) (φ x))

  have hInt0 :
      MeasureTheory.Integrable
        (fun x : Rn(n) => |A.indicator (fun _ : Rn(n) => (1 : ℝ)) x - (f : Rn(n) → ℝ) x|)
        (gaussianPi n) := by
    refine ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := gaussianPi n) (g := fun x =>
      |A.indicator (fun _ : Rn(n) => (1 : ℝ)) x - (f : Rn(n) → ℝ) x|) (C := (2 : ℝ)) ?_ ?_
    · exact (continuous_abs.measurable.comp
        ((measurable_const.indicator hA).sub f.continuous.measurable)).aestronglyMeasurable
    · refine MeasureTheory.ae_of_all _ ?_
      intro x
      have hIA : |A.indicator (fun _ : Rn(n) => (1 : ℝ)) x| ≤ 1 := by
        by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
      have hf' : |(f : Rn(n) → ℝ) x| ≤ 1 := by
        have hx := hfIcc x
        have hx0 : 0 ≤ (f : Rn(n) → ℝ) x := hx.1
        have hx1 : (f : Rn(n) → ℝ) x ≤ 1 := hx.2
        simpa [abs_of_nonneg hx0] using hx1
      have : |A.indicator (fun _ : Rn(n) => (1 : ℝ)) x - (f : Rn(n) → ℝ) x| ≤
          |A.indicator (fun _ : Rn(n) => (1 : ℝ)) x| + |(f : Rn(n) → ℝ) x| := by
        simpa [sub_eq_add_neg] using
          (abs_add_le (A.indicator (fun _ : Rn(n) => (1 : ℝ)) x) (-(f x)))
      have hbound : |A.indicator (fun _ : Rn(n) => (1 : ℝ)) x - (f : Rn(n) → ℝ) x| ≤ 2 := by
        have h' := le_trans this (add_le_add hIA (by simpa [abs_neg] using hf'))
        have h'' :
            |A.indicator (fun _ : Rn(n) => (1 : ℝ)) x - (f : Rn(n) → ℝ) x| ≤ (1 : ℝ) + 1 := h'
        simpa using (le_trans h'' (by norm_num : (1 : ℝ) + 1 ≤ 2))
      -- `integrable_of_ae_abs_le_const` expects a bound on `|g x|`; here `g x` is already an `abs`.
      simpa [abs_abs] using hbound

  have hInt1 :
      MeasureTheory.Integrable (fun x : Rn(n) => |(f : Rn(n) → ℝ) x - (φ : Rn(n) → ℝ) x|) (gaussianPi n) := by
    refine ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := gaussianPi n) (g := fun x =>
      |(f : Rn(n) → ℝ) x - (φ : Rn(n) → ℝ) x|) (C := ‖(ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ‖) ?_ ?_
    · exact (continuous_abs.measurable.comp
        (f.continuous.measurable.sub
          (C1cScalar.toC0 (n := n) φ).continuous.measurable)).aestronglyMeasurable
    · refine MeasureTheory.ae_of_all _ ?_
      intro x
      have hx :=
        BoundedContinuousFunction.norm_coe_le_norm
          (((ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ).toBCF) x
      simpa [Real.norm_eq_abs, Pi.sub_apply, C1cScalar.toC0] using hx

  have hmono :
      (∫ x : Rn(n), |A.indicator (fun _ : Rn(n) => (1 : ℝ)) x - (φ : Rn(n) → ℝ) x| ∂gaussianPi n) ≤
        (∫ x : Rn(n), |A.indicator (fun _ : Rn(n) => (1 : ℝ)) x - (f : Rn(n) → ℝ) x| ∂gaussianPi n) +
          ∫ x : Rn(n), |(f : Rn(n) → ℝ) x - (φ : Rn(n) → ℝ) x| ∂gaussianPi n := by
    have hint : MeasureTheory.Integrable
        (fun x : Rn(n) =>
          |A.indicator (fun _ : Rn(n) => (1 : ℝ)) x - (f : Rn(n) → ℝ) x| +
            |(f : Rn(n) → ℝ) x - (φ : Rn(n) → ℝ) x|) (gaussianPi n) := hInt0.add hInt1
    have hle :
        (∫ x : Rn(n), |A.indicator (fun _ : Rn(n) => (1 : ℝ)) x - (φ : Rn(n) → ℝ) x| ∂gaussianPi n) ≤
          ∫ x : Rn(n),
            (|A.indicator (fun _ : Rn(n) => (1 : ℝ)) x - (f : Rn(n) → ℝ) x| +
              |(f : Rn(n) → ℝ) x - (φ : Rn(n) → ℝ) x|) ∂gaussianPi n := by
      refine MeasureTheory.integral_mono_of_nonneg ?_ hint ?_
      · filter_upwards with x; exact abs_nonneg _
      · filter_upwards with x; exact htri x
    simpa [MeasureTheory.integral_add hInt0 hInt1] using hle

  have hsupL1 :
      (∫ x : Rn(n), |(f : Rn(n) → ℝ) x - (φ : Rn(n) → ℝ) x| ∂gaussianPi n) ≤ ε / 2 := by
    haveI : MeasureTheory.IsProbabilityMeasure (gaussianPi n) := inferInstance
    have hpoint : ∀ x : Rn(n),
        |(f : Rn(n) → ℝ) x - (φ : Rn(n) → ℝ) x| ≤
          ‖(ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ‖ := by
      intro x
      have hx :=
        BoundedContinuousFunction.norm_coe_le_norm
          (((ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ).toBCF) x
      simpa [Real.norm_eq_abs, Pi.sub_apply, C1cScalar.toC0] using hx
    have hle :
        (∫ x : Rn(n), |(f : Rn(n) → ℝ) x - (φ : Rn(n) → ℝ) x| ∂gaussianPi n) ≤
          ∫ _ : Rn(n), ‖(ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ‖ ∂gaussianPi n := by
      refine MeasureTheory.integral_mono_of_nonneg ?_ (MeasureTheory.integrable_const _) ?_
      · filter_upwards with x; exact abs_nonneg _
      · filter_upwards with x; exact hpoint x
    have : (∫ _ : Rn(n), ‖(ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ‖ ∂gaussianPi n) =
        ‖(ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ‖ := by
      simp [MeasureTheory.integral_const]
    have hnorm_le : ‖(ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ‖ ≤ ε / 2 := le_of_lt hφsup
    have : (∫ x : Rn(n), |(f : Rn(n) → ℝ) x - (φ : Rn(n) → ℝ) x| ∂gaussianPi n) ≤ ε / 2 := by
      refine le_trans hle ?_
      simpa [this] using hnorm_le
    exact this

  have htotal :
      (∫ x : Rn(n),
          |A.indicator (fun _ : Rn(n) => (1 : ℝ)) x - (φ : Rn(n) → ℝ) x| ∂gaussianPi n) ≤
        ε / 2 + ε / 2 := by
    exact le_trans hmono (add_le_add hfL1 hsupL1)
  have hhalf : ε / 2 + ε / 2 = ε := by ring
  simpa [hhalf] using htotal

/-! ## P6-GMT-APPROX-2: calibrate symmDiff vs smooth `L²` profile -/

theorem abs_integral_sq_sub_sq_le_two_mul_integral_abs_indicator_errors
    (A B : Set (Rn(n)))
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (v w : Rn(n) → ℝ)
    (hv_meas : Measurable v) (hw_meas : Measurable w)
    (hvIcc : ∀ x, v x ∈ Set.Icc (0 : ℝ) 1)
    (hwIcc : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1) :
    |(∫ x : Rn(n), (v x - w x) ^ 2 ∂gaussianPi n) -
        (∫ x : Rn(n), ((A.indicator (fun _ : Rn(n) => (1 : ℝ)) x) -
            (B.indicator (fun _ : Rn(n) => (1 : ℝ)) x)) ^ 2 ∂gaussianPi n)| ≤
      2 * ((∫ x : Rn(n), |A.indicator (fun _ : Rn(n) => (1 : ℝ)) x - v x| ∂gaussianPi n) +
          (∫ x : Rn(n), |B.indicator (fun _ : Rn(n) => (1 : ℝ)) x - w x| ∂gaussianPi n)) := by
  classical
  -- Definitions used in the algebraic estimate.
  let a : Rn(n) → ℝ := fun x => A.indicator (fun _ : Rn(n) => (1 : ℝ)) x
  let b : Rn(n) → ℝ := fun x => B.indicator (fun _ : Rn(n) => (1 : ℝ)) x
  let F : Rn(n) → ℝ := fun x => (v x - w x) ^ 2
  let G : Rn(n) → ℝ := fun x => (a x - b x) ^ 2

  -- Pointwise inequality: `|F-G| ≤ 2 (|1_A-v| + |1_B-w|)`.
  have hpoint : ∀ x : Rn(n), |F x - G x| ≤ 2 * (|a x - v x| + |b x - w x|) := by
    intro x
    set p : ℝ := v x - w x
    set q : ℝ := a x - b x
    have hp_le : |p| ≤ 1 := by
      have hv : 0 ≤ v x ∧ v x ≤ 1 := hvIcc x
      have hw : 0 ≤ w x ∧ w x ≤ 1 := hwIcc x
      have hup : p ≤ 1 := by simpa [p] using (by linarith [hv.2, hw.1])
      have hlow : -1 ≤ p := by simpa [p] using (by linarith [hv.1, hw.2])
      exact abs_le.2 ⟨hlow, hup⟩
    have hq_le : |q| ≤ 1 := by
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
        simp [a, b, q, Set.indicator, hxA, hxB]
    have hpq_le : |p - q| ≤ |a x - v x| + |b x - w x| := by
      have hpq : p - q = (v x - a x) + (-(w x - b x)) := by
        simp [p, q, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      have hraw : |p - q| ≤ |v x - a x| + |b x - w x| := by
        have h := abs_add_le (v x - a x) (-(w x - b x))
        -- `|-(w-b)| = |b-w|`.
        simpa [hpq, abs_neg, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
      -- flip the first absolute value to match `|a-v| + |b-w|`.
      have habs1 : |v x - a x| = |a x - v x| := by simp [abs_sub_comm]
      simpa [habs1] using hraw
    have hpqsum : |p + q| ≤ 2 := by
      have : |p + q| ≤ |p| + |q| := abs_add_le p q
      have : |p + q| ≤ (1 : ℝ) + 1 := le_trans this (add_le_add hp_le hq_le)
      have : |p + q| ≤ 2 := by simpa using (le_trans this (by norm_num : (1 : ℝ) + 1 ≤ 2))
      exact this
    have hmul : |p ^ 2 - q ^ 2| ≤ 2 * |p - q| := by
      have hfac : p ^ 2 - q ^ 2 = (p - q) * (p + q) := by ring
      calc
        |p ^ 2 - q ^ 2| = |(p - q) * (p + q)| := by simp [hfac]
        _ = |p - q| * |p + q| := by simp [abs_mul]
        _ ≤ |p - q| * 2 := mul_le_mul_of_nonneg_left hpqsum (abs_nonneg (p - q))
        _ = 2 * |p - q| := by ring
    have : |p ^ 2 - q ^ 2| ≤ 2 * (|a x - v x| + |b x - w x|) := by
      have := mul_le_mul_of_nonneg_left hpq_le (by norm_num : (0 : ℝ) ≤ 2)
      exact le_trans hmul (by simpa [mul_add, mul_assoc, mul_left_comm, mul_comm] using this)
    simpa [F, G, a, b, p, q, pow_two] using this

  -- Integrability of the RHS.
  have hIntErrA : MeasureTheory.Integrable (fun x : Rn(n) => |a x - v x|) (gaussianPi n) := by
    refine ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := gaussianPi n)
        (g := fun x : Rn(n) => |a x - v x|) (C := (2 : ℝ)) ?_ ?_
    · exact (continuous_abs.measurable.comp
        ((measurable_const.indicator hA).sub hv_meas)).aestronglyMeasurable
    · refine MeasureTheory.ae_of_all _ ?_
      intro x
      have hIA : |a x| ≤ 1 := by by_cases hx : x ∈ A <;> simp [a, Set.indicator, hx]
      have hv' : |v x| ≤ 1 := by
        have hx := hvIcc x
        have hx0 : 0 ≤ v x := hx.1
        have hx1 : v x ≤ 1 := hx.2
        simpa [abs_of_nonneg hx0] using hx1
      have : |a x - v x| ≤ |a x| + |v x| := by
        simpa [sub_eq_add_neg] using (abs_add_le (a x) (-(v x)))
      have : |a x - v x| ≤ (1 : ℝ) + 1 := le_trans this (add_le_add hIA (by simpa [abs_neg] using hv'))
      have : |a x - v x| ≤ 2 := by simpa using (le_trans this (by norm_num : (1 : ℝ) + 1 ≤ 2))
      simpa [abs_abs] using this

  have hIntErrB : MeasureTheory.Integrable (fun x : Rn(n) => |b x - w x|) (gaussianPi n) := by
    refine ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := gaussianPi n)
        (g := fun x : Rn(n) => |b x - w x|) (C := (2 : ℝ)) ?_ ?_
    · exact (continuous_abs.measurable.comp
        ((measurable_const.indicator hB).sub hw_meas)).aestronglyMeasurable
    · refine MeasureTheory.ae_of_all _ ?_
      intro x
      have hIB : |b x| ≤ 1 := by by_cases hx : x ∈ B <;> simp [b, Set.indicator, hx]
      have hw' : |w x| ≤ 1 := by
        have hx := hwIcc x
        have hx0 : 0 ≤ w x := hx.1
        have hx1 : w x ≤ 1 := hx.2
        simpa [abs_of_nonneg hx0] using hx1
      have : |b x - w x| ≤ |b x| + |w x| := by
        simpa [sub_eq_add_neg] using (abs_add_le (b x) (-(w x)))
      have : |b x - w x| ≤ (1 : ℝ) + 1 := le_trans this (add_le_add hIB (by simpa [abs_neg] using hw'))
      have : |b x - w x| ≤ 2 := by simpa using (le_trans this (by norm_num : (1 : ℝ) + 1 ≤ 2))
      simpa [abs_abs] using this

  have hIntSum :
      MeasureTheory.Integrable (fun x : Rn(n) => |a x - v x| + |b x - w x|) (gaussianPi n) :=
    hIntErrA.add hIntErrB
  have hIntR :
      MeasureTheory.Integrable (fun x : Rn(n) => 2 * (|a x - v x| + |b x - w x|)) (gaussianPi n) := by
    simpa [mul_add, mul_assoc] using hIntSum.const_mul (2 : ℝ)

  -- Integrability of `F` and `G` to use linearity of the integral.
  have hIF : MeasureTheory.Integrable F (gaussianPi n) := by
    refine ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := gaussianPi n) (g := F) (C := (1 : ℝ)) ?_ ?_
    · exact ((hv_meas.sub hw_meas).pow_const 2).aestronglyMeasurable
    · refine MeasureTheory.ae_of_all _ ?_
      intro x
      have hv : 0 ≤ v x ∧ v x ≤ 1 := hvIcc x
      have hw : 0 ≤ w x ∧ w x ≤ 1 := hwIcc x
      have hup : v x - w x ≤ 1 := by linarith [hv.2, hw.1]
      have hlow : -1 ≤ v x - w x := by linarith [hv.1, hw.2]
      have hp : |v x - w x| ≤ 1 := abs_le.2 ⟨hlow, hup⟩
      have : 0 ≤ F x := by simp [F]; nlinarith
      have habs : |F x| = F x := abs_of_nonneg this
      have : F x ≤ 1 := by
        have : (v x - w x) ^ 2 ≤ 1 := by nlinarith [hp]
        simpa [F] using this
      simpa [habs] using this

  have hIG : MeasureTheory.Integrable G (gaussianPi n) := by
    refine ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := gaussianPi n) (g := G) (C := (1 : ℝ)) ?_ ?_
    · have hmeas : Measurable G :=
        (((measurable_const.indicator hA).sub (measurable_const.indicator hB)).pow_const 2)
      exact hmeas.aestronglyMeasurable
    · refine MeasureTheory.ae_of_all _ ?_
      intro x
      have : 0 ≤ G x := by simp [G]; nlinarith
      have habs : |G x| = G x := abs_of_nonneg this
      have : G x ≤ 1 := by
        by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
          simp [G, a, b, Set.indicator, hxA, hxB]
      simpa [habs] using this

  have habs :
      |(∫ x : Rn(n), F x ∂gaussianPi n) - (∫ x : Rn(n), G x ∂gaussianPi n)| ≤
        ∫ x : Rn(n), |F x - G x| ∂gaussianPi n := by
    have hsub : (∫ x : Rn(n), F x - G x ∂gaussianPi n) =
        (∫ x : Rn(n), F x ∂gaussianPi n) - (∫ x : Rn(n), G x ∂gaussianPi n) := by
      simpa using (MeasureTheory.integral_sub hIF hIG)
    have hnorm :=
      (MeasureTheory.norm_integral_le_integral_norm (μ := gaussianPi n) (f := fun x : Rn(n) => F x - G x))
    have : ‖∫ x : Rn(n), F x - G x ∂gaussianPi n‖ ≤ ∫ x : Rn(n), ‖F x - G x‖ ∂gaussianPi n := hnorm
    simpa [Real.norm_eq_abs, hsub] using this

  have hmono :
      (∫ x : Rn(n), |F x - G x| ∂gaussianPi n) ≤
        ∫ x : Rn(n), 2 * (|a x - v x| + |b x - w x|) ∂gaussianPi n := by
    refine MeasureTheory.integral_mono_of_nonneg ?_ hIntR ?_
    · filter_upwards with x; exact abs_nonneg _
    · filter_upwards with x; exact hpoint x

  have hsplit :
      (∫ x : Rn(n), 2 * (|a x - v x| + |b x - w x|) ∂gaussianPi n) =
        2 * ((∫ x : Rn(n), |a x - v x| ∂gaussianPi n) +
          ∫ x : Rn(n), |b x - w x| ∂gaussianPi n) := by
    have hadd :
        (∫ x : Rn(n), |a x - v x| + |b x - w x| ∂gaussianPi n) =
          (∫ x : Rn(n), |a x - v x| ∂gaussianPi n) + ∫ x : Rn(n), |b x - w x| ∂gaussianPi n := by
      simpa using MeasureTheory.integral_add hIntErrA hIntErrB
    calc
      (∫ x : Rn(n), 2 * (|a x - v x| + |b x - w x|) ∂gaussianPi n)
          = 2 * (∫ x : Rn(n), (|a x - v x| + |b x - w x|) ∂gaussianPi n) := by
            simpa [mul_assoc] using
              (MeasureTheory.integral_const_mul (μ := gaussianPi n) (r := (2 : ℝ))
                (f := fun x : Rn(n) => (|a x - v x| + |b x - w x|)))
      _ = 2 * ((∫ x : Rn(n), |a x - v x| ∂gaussianPi n) +
            ∫ x : Rn(n), |b x - w x| ∂gaussianPi n) := by
            simp [hadd, mul_add]

  -- Finish and unwind the definitions.
  have : |(∫ x : Rn(n), F x ∂gaussianPi n) - (∫ x : Rn(n), G x ∂gaussianPi n)| ≤
        2 * ((∫ x : Rn(n), |a x - v x| ∂gaussianPi n) + ∫ x : Rn(n), |b x - w x| ∂gaussianPi n) := by
    refine le_trans habs ?_
    refine le_trans hmono ?_
    exact le_of_eq hsplit
  simpa [F, G, a, b] using this

end BV

end

end Gaussian
