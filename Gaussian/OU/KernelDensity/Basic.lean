import Gaussian.Measure.Range01.Affine
import Gaussian.OU.Interior
import Gaussian.OU.Regularization.GrowthBounds
import Gaussian.OU.Regularization.ExpBounds
import Gaussian.BakryLedoux.Growth.Integrability
import Gaussian.BakryLedoux.AffineTransport
import Gaussian.BakryLedoux.OUDifferentiation
import Gaussian.BakryLedoux.Growth.OUDeriv
import Gaussian.OU.PointwiseComparison
import Gaussian.OU.Range
import Gaussian.Borell.J.Bound
import Gaussian.Integrability.ExpAbs
import ForMathlib.Data.Real.MulCancelCompat
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Algebra.GroupWithZero.Action.Prod
import Mathlib.Algebra.Order.Module.Defs

/-!
# Kernel representation of the Ornstein–Uhlenbeck semigroup

The regularization `regularize ε t f = P_t (ε + (1 - 2ε) f)` of a `[0,1]`-valued function, with
its range `[ε, 1 - ε]` and its Gaussian mean, and the representation
`P_t g(x) = ∫ g(y) K_t(x, y) dy` of the Ornstein–Uhlenbeck (OU) semigroup against Lebesgue
measure, with the Gaussian kernel density `K_t(x, y) = ouKernelDensity t x y`, which is smooth
in `x`. The file starts with the topology, measurability and integrability instances for nested
continuous linear maps that the derivative integrals need.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

lemma withTop_enat_coe_le_top (k : ℕ∞) : (k : WithTop ℕ∞) ≤ (⊤ : WithTop ℕ∞) :=
  le_of_lt (WithTop.coe_lt_top (a := k))

lemma withTop_enat_nat_le_top (k : ℕ) : (k : WithTop ℕ∞) ≤ (⊤ : WithTop ℕ∞) := by
  simp only [le_top]

namespace Regularization

open KernelInterior
/-! ### Topology instances for nested continuous linear map types

For nested `→L` types like `E →L[ℝ] E →L[ℝ] F` there are two topologies in play:
- `ContinuousLinearMap.topologicalSpace` (uniform convergence on bounded sets);
- the topology of the operator norm, via `SeminormedAddCommGroup` and `PseudoMetricSpace`.

They agree (`clm2_topologicalSpace_eq` is `rfl`), but instance search does not always find the
identification, so explicit instances are provided. -/

section MetricTopologyNestedCLM
set_option maxSynthPendingDepth 2

-- Prefer the metric topology induced by the operator norm for these nested `→L` types.
-- In our finite-dimensional setting, this coincides with the bounded-convergence topology,
-- and it avoids instance diamonds in calculus lemmas (`fderiv`, `le_opNorm`, ...).
instance (priority := 1001) instTopologicalSpace_CLM2 {n : ℕ} :
    TopologicalSpace ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) :=
  (PseudoMetricSpace.toUniformSpace.toTopologicalSpace :
    TopologicalSpace ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ))

instance (priority := 1001) instTopologicalSpace_CLM3 {n : ℕ} :
    TopologicalSpace
      ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) :=
  (PseudoMetricSpace.toUniformSpace.toTopologicalSpace :
    TopologicalSpace
      ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ))

end MetricTopologyNestedCLM

/-- `IsTopologicalAddGroup` for singly-nested continuous linear maps.
Needed to build up the topology chain for doubly and triply nested types. -/
instance instIsTopologicalAddGroup_CLM1 {n : ℕ} :
    IsTopologicalAddGroup ((Fin n → ℝ) →L[ℝ] ℝ) :=
  ContinuousLinearMap.isTopologicalAddGroup

/-- `IsTopologicalAddGroup` for doubly-nested continuous linear maps. -/
instance instIsTopologicalAddGroup_CLM2 {n : ℕ} :
    IsTopologicalAddGroup ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) :=
  ContinuousLinearMap.isTopologicalAddGroup

/-- `ContinuousAdd` for doubly-nested continuous linear maps. -/
instance instContinuousAdd_CLM2 {n : ℕ} :
    ContinuousAdd ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) :=
  ContinuousLinearMap.isTopologicalAddGroup.toContinuousAdd

/-- `ContinuousENorm` for doubly-nested continuous linear maps, constructed directly because
instance search does not identify `ContinuousLinearMap.topologicalSpace` with the metric
topology. -/
instance instContinuousENorm_CLM2 {n : ℕ} :
    ContinuousENorm ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) where
  continuous_eNorm := by
    -- The enorm is ‖·‖₊ cast to ℝ≥0∞, which is continuous for any seminormed type
    have h : Continuous (fun (x : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) => (‖x‖₊ : ℝ≥0∞)) := by
      exact ENNReal.continuous_coe.comp continuous_nnnorm
    change Continuous (fun (x : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) =>
      (‖x‖₊ : ℝ≥0∞))
    exact h

section
set_option maxSynthPendingDepth 2

/-- `IsTopologicalAddGroup` for triply-nested continuous linear maps. -/
instance instIsTopologicalAddGroup_CLM3 {n : ℕ} :
    IsTopologicalAddGroup
      ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) :=
  ContinuousLinearMap.isTopologicalAddGroup

/-- `ContinuousAdd` for triply-nested continuous linear maps. -/
instance instContinuousAdd_CLM3 {n : ℕ} :
    ContinuousAdd
      ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) :=
  ContinuousLinearMap.isTopologicalAddGroup.toContinuousAdd

/-- `ContinuousENorm` for triply-nested continuous linear maps.
See `instContinuousENorm_CLM2` for the same topology-diamond issue. -/
instance instContinuousENorm_CLM3 {n : ℕ} :
    ContinuousENorm
      ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) where
  continuous_eNorm := by
    have h :
        Continuous
          (fun x :
            (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ =>
              (‖x‖₊ : ℝ≥0∞)) := by
      exact ENNReal.continuous_coe.comp continuous_nnnorm
    change Continuous
      (fun x :
        (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ =>
          (‖x‖₊ : ℝ≥0∞))
    exact h

end

/-- The norm of scalar smul equals abs times norm for continuous linear maps.
This is the equality `‖c • T‖ = |c| * ‖T‖` for real scalars. -/
lemma norm_smul_clm2 {n : ℕ} (c : ℝ) (T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) :
    ‖c • T‖ = |c| * ‖T‖ := by
  by_cases hc : c = 0
  · rw [hc]
    simp only [abs_zero, zero_mul]
    apply le_antisymm
    · have hle : ‖(0 : ℝ) • T‖ ≤ ‖(0 : ℝ)‖ * ‖T‖ :=
        ContinuousLinearMap.opNorm_smul_le (0 : ℝ) T
      rw [Real.norm_eq_abs] at hle
      simpa using hle
    · exact norm_nonneg ((0 : ℝ) • T)
  · apply le_antisymm
    · calc ‖c • T‖ ≤ ‖c‖ * ‖T‖ := ContinuousLinearMap.opNorm_smul_le c T
        _ = |c| * ‖T‖ := by rw [Real.norm_eq_abs]
    · have key : ‖T‖ ≤ ‖c‖⁻¹ * ‖c • T‖ := by
        have h1 : ‖c⁻¹ • (c • T)‖ ≤ ‖c⁻¹‖ * ‖c • T‖ :=
          ContinuousLinearMap.opNorm_smul_le c⁻¹ (c • T)
        have h2 : c⁻¹ • (c • T) = T := by
          ext v w
          simp only [smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hc]
        rw [h2, norm_inv] at h1
        exact h1
      calc |c| * ‖T‖ ≤ |c| * (‖c‖⁻¹ * ‖c • T‖) := by gcongr
        _ = |c| * (|c|⁻¹ * ‖c • T‖) := by rw [Real.norm_eq_abs]
        _ = ‖c • T‖ := by field_simp [abs_ne_zero.mpr hc]

/-- `MeasurableSpace` (the Borel σ-algebra) on triple-curried continuous linear maps. -/

instance instMeasurableSpace_clm3 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    MeasurableSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) :=
  borel _

instance instBorelSpace_clm3 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    BorelSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) :=
  ⟨rfl⟩

/-! ### Identifying the two topologies

For normed spaces, `ContinuousLinearMap.topologicalSpace` (uniform convergence on bounded sets)
is the topology of the operator norm. The lemmas below convert measurability and integrability
statements between the two instance paths. -/

/-- The two topologies on doubly-nested continuous linear maps agree: the topology
`ContinuousLinearMap.topologicalSpace` is, by definition, the metric topology of the operator
norm. -/
lemma clm2_topologicalSpace_eq {n : ℕ} :
    (ContinuousLinearMap.topologicalSpace :
      TopologicalSpace ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)) =
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace := rfl

/-- Convert `AEStronglyMeasurable` from CLM topology to metric topology for doubly-nested CLMs. -/
lemma aestronglyMeasurable_clm2_convert {n : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α}
    {f : α → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ}
    (hf : @AEStronglyMeasurable _ _ ContinuousLinearMap.topologicalSpace _ _ f μ) :
    @AEStronglyMeasurable _ _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ f μ := by
  rw [← clm2_topologicalSpace_eq]
  exact hf

/-- A doubly-nested CLM-valued function that is a.e. strongly measurable and whose operator norm
is a.e. bounded by a nonnegative integrable function is integrable. -/
lemma integrable_of_norm_le_clm2 {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ}
    {bound : (Fin n → ℝ) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hbound : Integrable bound volume)
    (hbound_nonneg : ∀ᵐ y, 0 ≤ bound y)
    (h_le : ∀ᵐ y, ‖f y‖ ≤ bound y) :
    Integrable f volume := by
  refine ⟨hf_meas, ?_⟩
  -- `∫⁻ ‖f‖₊ ≤ ∫⁻ ‖bound‖₊ < ⊤`
  unfold HasFiniteIntegral
  have step1 : ∫⁻ y, (‖f y‖₊ : ℝ≥0∞) ≤ ∫⁻ y, (‖bound y‖₊ : ℝ≥0∞) := by
    apply MeasureTheory.lintegral_mono_ae
    filter_upwards [h_le, hbound_nonneg] with y hy hnn
    simp only [ENNReal.coe_le_coe]
    have key : ‖f y‖ ≤ ‖bound y‖ := by
      calc ‖f y‖ ≤ bound y := hy
        _ = |bound y| := (abs_of_nonneg hnn).symm
        _ = ‖bound y‖ := (Real.norm_eq_abs _).symm
    exact (NNReal.coe_le_coe.mp (by simp only [coe_nnnorm]; exact key))
  calc ∫⁻ y, (‖f y‖₊ : ℝ≥0∞) ≤ ∫⁻ y, (‖bound y‖₊ : ℝ≥0∞) := step1
    _ < ⊤ := hbound.hasFiniteIntegral

set_option maxSynthPendingDepth 2 in
/-- Convert `Integrable` argument for triply-nested CLMs from a bound on the operator norm. -/
lemma integrable_of_norm_le_clm3 {n : ℕ}
    {f : (Fin n → ℝ) →
      (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ}
    {bound : (Fin n → ℝ) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hbound : Integrable bound volume)
    (hbound_nonneg : ∀ᵐ y, 0 ≤ bound y)
    (h_le : ∀ᵐ y, ‖f y‖ ≤ bound y) :
    Integrable f volume := by
  refine ⟨hf_meas, ?_⟩
  unfold HasFiniteIntegral
  have step1 : ∫⁻ y, (‖f y‖₊ : ℝ≥0∞) ≤ ∫⁻ y, (‖bound y‖₊ : ℝ≥0∞) := by
    apply MeasureTheory.lintegral_mono_ae
    filter_upwards [h_le, hbound_nonneg] with y hy hnn
    simp only [ENNReal.coe_le_coe]
    have key : ‖f y‖ ≤ ‖bound y‖ := by
      calc ‖f y‖ ≤ bound y := hy
        _ = |bound y| := (abs_of_nonneg hnn).symm
        _ = ‖bound y‖ := (Real.norm_eq_abs _).symm
    exact (NNReal.coe_le_coe.mp (by simp only [coe_nnnorm]; exact key))
  calc ∫⁻ y, (‖f y‖₊ : ℝ≥0∞) ≤ ∫⁻ y, (‖bound y‖₊ : ℝ≥0∞) := step1
    _ < ⊤ := hbound.hasFiniteIntegral

section SecondCountableTriple
set_option maxSynthPendingDepth 2

/-- `SecondCountableTopology` for triply-nested CLMs, from finite-dimensionality. The
`maxSynthPendingDepth 2` option is needed because triply-nested `→L` types exceed the default
instance synthesis depth. -/
instance instSecondCountableTopology_clm3 {n : ℕ} :
    SecondCountableTopology
      ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) := by
  infer_instance

lemma secondCountableTopology_clm3 {n : ℕ} :
    SecondCountableTopology
      ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) := by
  infer_instance

end SecondCountableTriple

/-- The regularization

`regularize ε t f := P_t (ε + (1-2ε) f)`.

For `[0,1]`-valued measurable `f` and `0 < ε < 1/2` it takes values in `[ε, 1-ε]`
(`regularize_uniform_interior`); for bounded measurable `f` and `t > 0` it is `C³`
(`regularize_contDiff`).
-/
noncomputable def regularize {n : ℕ} (ε t : ℝ) (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  ornsteinUhlenbeck' n t (epsPerturb (n := n) ε f)

/-! ## Basic properties (range / mean) -/

/-- For measurable `[0,1]`-valued `f` and `0 < ε < 1/2`, `regularize ε t f` takes values in
`[ε, 1-ε]`. -/
lemma regularize_uniform_interior
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {ε : ℝ} (hε : 0 < ε ∧ ε < (1 / 2 : ℝ))
    {t : ℝ} :
    ∀ x, ε ≤ regularize (n := n) ε t f x ∧ regularize (n := n) ε t f x ≤ 1 - ε := by
  intro x
  -- `regularize ε t f x = ε + (1-2ε) * P_t f x`
  unfold regularize
  rw [ornsteinUhlenbeck'_epsPerturb hf_meas hf_range t ε x]
  have hPt_range := ornsteinUhlenbeck'_range_01 f hf_range t x
  exact Gaussian.affine01_interior (le_of_lt hε.2) hPt_range.1 hPt_range.2

/-- The Gaussian mean of `ε + (1-2ε) f` is `ε + (1-2ε) E[f]`. -/
lemma gaussianMean_epsPerturb
    {n : ℕ} (ε : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf_int : Integrable f (Measure.pi (fun _ : Fin n => gaussianReal 0 1))) :
    gaussianMean n (KernelInterior.epsPerturb (n := n) ε f) =
      ε + (1 - 2 * ε) * gaussianMean n f := by
  -- Linearity of Gaussian expectation.
  change
    (∫ x, ε + (1 - 2 * ε) * f x ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) =
      ε + (1 - 2 * ε) * ∫ x, f x ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  rw [integral_add (integrable_const ε) (hf_int.const_mul _)]
  rw [integral_const]
  have hreal :
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).real Set.univ = 1 := by
    simp [MeasureTheory.Measure.real]
  rw [hreal, one_smul]
  rw [integral_const_mul]

/-- For `t ≥ 0`, regularization preserves the Gaussian mean of `ε + (1-2ε) f`. -/
lemma gaussianMean_regularize
    {n : ℕ} (ε t : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf_int : Integrable f (Measure.pi (fun _ : Fin n => gaussianReal 0 1)))
    (ht : 0 ≤ t) :
    gaussianMean n (regularize (n := n) ε t f) =
      gaussianMean n (KernelInterior.epsPerturb (n := n) ε f) := by
  -- `P_t` preserves the Gaussian mean
  unfold regularize
  have heps_int : Integrable (epsPerturb (n := n) ε f)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
    unfold epsPerturb
    exact (integrable_const ε).add (hf_int.const_mul _)
  exact ornsteinUhlenbeck'_preserves_mean (epsPerturb (n := n) ε f) heps_int t ht

/-- For `t ≥ 0`, if `E[f] = 1/2` then `E[regularize ε t f] = 1/2`. -/
lemma gaussianMean_regularize_eq_of_mean_eq_half
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} (ε t : ℝ)
    (hf_int : Integrable f (Measure.pi (fun _ : Fin n => gaussianReal 0 1)))
    (ht : 0 ≤ t)
    (hμ : gaussianMean n f = 1 / 2) :
    gaussianMean n (regularize (n := n) ε t f) = 1 / 2 := by
  rw [gaussianMean_regularize ε t f hf_int ht]
  rw [gaussianMean_epsPerturb ε f hf_int]
  rw [hμ]
  ring

/-- For `t ≥ 0`, if `f` has Gaussian mean `μ` then `regularize ε t f` has mean `ε + (1-2ε)μ`. -/
lemma gaussianMean_regularize_eq
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} (ε t μ : ℝ)
    (hf_int : Integrable f (Measure.pi (fun _ : Fin n => gaussianReal 0 1)))
    (ht : 0 ≤ t)
    (hμ : gaussianMean n f = μ) :
    gaussianMean n (regularize (n := n) ε t f) = ε + (1 - 2 * ε) * μ := by
  rw [gaussianMean_regularize ε t f hf_int ht]
  rw [gaussianMean_epsPerturb ε f hf_int]
  rw [hμ]

/-! ## Kernel representation and smoothing property

The Ornstein-Uhlenbeck semigroup `P_t` can be written in kernel form:

  `P_t f(x) = ∫ f(y) K_t(x, y) dy`

where `K_t(x, y)` is a smooth Gaussian kernel. For `t > 0`, we have:

  `K_t(x, y) = (2πσ²)^{-n/2} exp(-|y - ρx|²/(2σ²))`

with `ρ = e^{-t}` and `σ = √(1 - ρ²)`.

This kernel representation allows us to prove that `P_t f` is smooth even when `f` is merely
bounded measurable: derivatives can be passed under the integral and applied to the smooth kernel.

The map `x ↦ K_t(x, y)` is smooth, with derivatives:
  - `∂ᵢ K_t(x,y) = K_t(x,y) · ρ(y_i - ρx_i)/σ²`
  - Higher derivatives introduce polynomial factors times `K_t`

For bounded `f`, the integral `∫ f(y) (∂ⁿK_t/∂xⁿ)(x,y) dy` converges absolutely because
polynomial growth is dominated by Gaussian decay.
-/


/-! ### Gaussian densities and the kernel identity

`P_t g(x) = ∫ g(ρx + σz) dγ(z) = ∫ g(y) K_t(x,y) dλ(y)`: the pushforward of `N(0,1)ⁿ` under
`z ↦ ρx + σz` is `∏ᵢ N(ρxᵢ, σ²)`, whose density with respect to Lebesgue measure is the product
of one-dimensional Gaussian densities. The section proves the needed facts about
`gaussianDensity1D` and mathlib's `gaussianPDFReal`, the factorization of product densities on
rectangles, and the identity `ornsteinUhlenbeck'_eq_integral_ouKernelDensity`.
-/


/-- The 1D Gaussian density is continuous. -/
lemma gaussianDensity1D_continuous (μ σsq : ℝ) : Continuous (gaussianDensity1D μ σsq) := by
  unfold gaussianDensity1D
  apply Continuous.mul continuous_const
  apply Real.continuous_exp.comp
  apply Continuous.div_const
  apply Continuous.neg
  exact continuous_pow 2 |>.comp (continuous_id.sub continuous_const)

/-- The 1D Gaussian density is continuous in `(μ, y)`. -/
lemma gaussianDensity1D_continuous₂ (σsq : ℝ) :
    Continuous (fun p : ℝ × ℝ => gaussianDensity1D p.1 σsq p.2) := by
  unfold gaussianDensity1D
  have hsub : Continuous fun p : ℝ × ℝ => p.2 - p.1 := continuous_snd.sub continuous_fst
  have hpow : Continuous fun p : ℝ × ℝ => (p.2 - p.1) ^ (2 : ℕ) :=
    (continuous_pow 2).comp hsub
  have hnegdiv : Continuous fun p : ℝ × ℝ => -((p.2 - p.1) ^ (2 : ℕ)) / (2 * σsq) :=
    (hpow.neg.div_const (2 * σsq))
  simpa [Function.comp_def, Pi.mul_def] using
    (continuous_const.mul (Real.continuous_exp.comp hnegdiv))

/-- The 1D Gaussian density is measurable. -/
lemma gaussianDensity1D_measurable (μ σsq : ℝ) : Measurable (gaussianDensity1D μ σsq) :=
  (gaussianDensity1D_continuous μ σsq).measurable

/-- The OU kernel density is measurable in y. -/
lemma ouKernelDensity_measurable_snd {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    Measurable (ouKernelDensity t x) := by
  unfold ouKernelDensity
  apply Finset.measurable_prod
  intro i _
  exact (gaussianDensity1D_measurable _ _).comp (measurable_pi_apply i)

/-- The OU kernel density is continuous in `(y, x)` (jointly). -/
lemma ouKernelDensity_continuous_uncurry {n : ℕ} {t : ℝ} :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ouKernelDensity t p.2 p.1) := by
  -- The kernel is a finite product of continuous 1D Gaussian densities.
  classical
  unfold ouKernelDensity
  refine continuous_finsetProd (s := (Finset.univ : Finset (Fin n))) ?_
  intro i _hi
  have hx : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.2 i :=
    (continuous_apply i).comp continuous_snd
  have hy : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 i :=
    (continuous_apply i).comp continuous_fst
  have hμy : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ((ouRho t * p.2 i), p.1 i) := by
    exact Continuous.prodMk (continuous_const.mul hx) hy
  simpa [Function.comp_def] using
    (gaussianDensity1D_continuous₂ (σsq := (ouSigma t)^2)).comp hμy

/-- The 1D Gaussian density with variance σ² has integral 1 when σ² > 0. -/
lemma gaussianDensity1D_integral_eq_one {μ σsq : ℝ} (hσsq : 0 < σsq) :
    ∫ y, gaussianDensity1D μ σsq y = 1 := by
  -- Our density matches mathlib's gaussianPDFReal up to the variance type
  have h_eq : ∀ y, gaussianDensity1D μ σsq y =
      ProbabilityTheory.gaussianPDFReal μ ⟨σsq, le_of_lt hσsq⟩ y := fun y => by
    unfold gaussianDensity1D ProbabilityTheory.gaussianPDFReal
    rfl
  simp_rw [h_eq]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one μ (ne_of_gt hσsq)

/-- The OU kernel density integrates to 1 when t > 0. -/
lemma ouKernelDensity_integral_eq_one {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    ∫ y, ouKernelDensity t x y = 1 := by
  unfold ouKernelDensity
  have hσsq : 0 < (ouSigma t)^2 := sq_pos_of_pos (ouSigma_pos ht)
  -- Fubini: `∫ ∏ᵢ fᵢ(yᵢ) dy = ∏ᵢ ∫ fᵢ(yᵢ) dyᵢ`
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
  simp_rw [gaussianDensity1D_integral_eq_one hσsq]
  exact Finset.prod_const_one

/-- First spatial derivative of 1D Gaussian density.

`∂/∂μ φ_{μ,σ²}(y) = φ_{μ,σ²}(y) · (y - μ)/σ²` -/
lemma gaussianDensity1D_hasFDerivAt_fst (μ σsq y : ℝ) (hσsq : 0 < σsq) :
    HasDerivAt (fun m => gaussianDensity1D m σsq y)
               (gaussianDensity1D μ σsq y * (y - μ) / σsq) μ := by
  unfold gaussianDensity1D
  -- d/dμ [(2πσ²)^{-1/2} exp(-(y-μ)²/(2σ²))]
  -- = (2πσ²)^{-1/2} · exp(-(y-μ)²/(2σ²)) · (-(y-μ)·(-1))/(σ²)
  -- = (2πσ²)^{-1/2} · exp(-(y-μ)²/(2σ²)) · (y-μ)/σ²
  have h1 : HasDerivAt (fun m => -(y - m)^2 / (2 * σsq)) ((y - μ) / σsq) μ := by
    have h := hasDerivAt_id μ
    have h' := (hasDerivAt_const μ y).sub h
    have h'' := h'.pow 2
    have h''' := h''.neg.div_const (2 * σsq)
    convert h''' using 1
    · rfl
    · field_simp [hσsq.ne']
      simp
      ring
  have h2 : HasDerivAt (fun m => Real.exp (-(y - m)^2 / (2 * σsq)))
      (Real.exp (-(y - μ)^2 / (2 * σsq)) * ((y - μ) / σsq)) μ := by
    exact h1.exp
  convert (hasDerivAt_const μ (Real.sqrt (2 * Real.pi * σsq))⁻¹).mul h2 using 2
  ring

/-- The Ornstein–Uhlenbeck kernel density `x ↦ K_t(x, y)` is `C^∞` for every fixed `y` and
every `t`; this is what allows differentiation under the kernel integral. -/
lemma ouKernelDensity_contDiff_fst {n : ℕ} {t : ℝ} (y : Fin n → ℝ) :
    ContDiff ℝ ⊤ (fun x => ouKernelDensity t x y) := by
  unfold ouKernelDensity
  -- The kernel is a product of functions, each of which is C^∞ in x
  have h_factor : ∀ i : Fin n, ContDiff ℝ ⊤
      (fun x : Fin n → ℝ => gaussianDensity1D (ouRho t * x i) ((ouSigma t)^2) (y i)) := by
    intro i
    unfold gaussianDensity1D
    apply ContDiff.mul contDiff_const
    apply ContDiff.exp
    apply ContDiff.div_const
    apply ContDiff.neg
    apply ContDiff.pow
    apply ContDiff.sub contDiff_const
    exact contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) i)
  exact contDiff_prod (fun i _ => h_factor i)

/-! ### Pushforwards and product densities -/

/-- Pushforward of standard Gaussian under affine map: z ↦ a + b * z gives N(a, b²).

This composes `gaussianReal_map_const_mul` and `gaussianReal_map_add_const`. -/
lemma gaussianReal_map_affine (a b : ℝ) :
    (gaussianReal 0 1).map (fun z => a + b * z) = gaussianReal a ⟨b^2, sq_nonneg b⟩ := by
  -- First apply scaling: N(0,1) → N(0, b²) via z ↦ b*z
  -- Then apply translation: N(0, b²) → N(a, b²) via z ↦ a + z
  have h1 : (gaussianReal 0 1).map (fun z => a + b * z)
      = ((gaussianReal 0 1).map (b * ·)).map (a + ·) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def]
  rw [h1, gaussianReal_map_const_mul, gaussianReal_map_const_add]
  have hvar :
      (NNReal.mk (b ^ 2) (sq_nonneg b) * (1 : NNReal)) = (⟨b ^ 2, sq_nonneg b⟩ : NNReal) := by
    rw [mul_one]
    rfl
  simpa [mul_zero, zero_add] using congrArg (gaussianReal (b * 0 + a)) hvar

/-- `gaussianReal_map_affine` with the scale written `σ`: `z ↦ a + σz` maps `N(0,1)` to
`N(a, σ²)`. -/
lemma gaussianReal_map_affine' (a σ : ℝ) :
    (gaussianReal 0 1).map (fun z => a + σ * z) = gaussianReal a ⟨σ^2, sq_nonneg σ⟩ :=
  gaussianReal_map_affine a σ

/-- Our 1D Gaussian density matches mathlib's `gaussianPDFReal`. -/
lemma gaussianDensity1D_eq_gaussianPDFReal (μ : ℝ) {v : ℝ} (hv : 0 < v) (y : ℝ) :
    gaussianDensity1D μ v y = gaussianPDFReal μ ⟨v, le_of_lt hv⟩ y := by
  unfold gaussianDensity1D gaussianPDFReal
  rfl

/-- Integral over Gaussian measure equals Lebesgue integral weighted by PDF.

This is the scalar version of `integral_gaussianReal_eq_integral_smul`. -/
lemma integral_gaussianReal_eq_integral_mul {f : ℝ → ℝ} {μ : ℝ} {v : NNReal} (hv : v ≠ 0) :
    ∫ x, f x ∂(gaussianReal μ v) = ∫ x, f x * gaussianPDFReal μ v x := by
  rw [integral_gaussianReal_eq_integral_smul hv]
  congr 1
  ext x
  rw [smul_eq_mul, mul_comm]

/-- The affine map `z ↦ ρx + σz` of the Mehler formula `P_t g(x) = E[g(ρx + σZ)]`. -/
noncomputable def ouAffineMap {n : ℕ} (ρ σ : ℝ) (x : Fin n → ℝ) : (Fin n → ℝ) → (Fin n → ℝ) :=
  fun z i => ρ * x i + σ * z i

lemma ouAffineMap_def {n : ℕ} (ρ σ : ℝ) (x z : Fin n → ℝ) :
    ouAffineMap ρ σ x z = fun i => ρ * x i + σ * z i := rfl

lemma ouAffineMap_measurable {n : ℕ} (ρ σ : ℝ) (x : Fin n → ℝ) :
    Measurable (ouAffineMap ρ σ x) := by
  unfold ouAffineMap
  apply Measurable.of_eval
  intro i
  exact measurable_const.add (measurable_const.mul (measurable_pi_apply i))

/-- `piFinSuccAbove` at `0` maps `y` to `(y 0, fun j => y (succ j))`. -/
lemma piFinSuccAbove_zero_fst {n : ℕ} (y : Fin (n + 1) → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 y).1 = y 0 := rfl

lemma piFinSuccAbove_zero_snd {n : ℕ} (y : Fin (n + 1) → ℝ) (j : Fin n) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 y).2 j = y (Fin.succ j) := rfl

/-- The image of a box `∏ᵢ sᵢ` under `piFinSuccAbove` at `0` is `s 0 ×ˢ ∏ⱼ s (succ j)`. -/
lemma piFinSuccAbove_image_pi {n : ℕ} (s : Fin (n + 1) → Set ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) '' (Set.pi Set.univ s) =
      (s 0) ×ˢ Set.pi Set.univ (s ∘ Fin.succ) := by
  -- piFinSuccAbove _ 0 maps y to (y 0, tail y), where tail y = fun j => y (succ j)
  -- Its inverse maps (x₀, xrest) to cons x₀ xrest
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  ext ⟨x₀, xrest⟩
  simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
    Function.comp_apply]
  constructor
  · intro ⟨y, hy, heq⟩
    have h1 : x₀ = y 0 := by rw [← piFinSuccAbove_zero_fst y, heq]
    have h2 : ∀ j, xrest j = y (Fin.succ j) := fun j => by
      rw [← piFinSuccAbove_zero_snd y j]
      exact (congr_arg (fun z => z.2 j) heq).symm
    exact ⟨h1 ▸ hy 0, fun j => h2 j ▸ hy (Fin.succ j)⟩
  · intro ⟨hx0, hxrest⟩
    use e.symm (x₀, xrest)
    constructor
    · intro i
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      by_cases hi : i = 0
      · subst hi; exact hx0
      · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi
        exact hxrest j
    · exact e.apply_symm_apply _

/-- Fubini factorization for set integrals of product Gaussian densities: for measurable sets
`sᵢ`, the lower integral of `∏ᵢ gaussianPDF (μ i) v (yᵢ)` over the box `∏ᵢ sᵢ` equals
`∏ᵢ ∫⁻_{sᵢ} gaussianPDF (μ i) v`.

**Proof** (by induction on `n`): the case `n = 0` is trivial. For `n + 1`,
`volume_preserving_piFinSuccAbove` splits Lebesgue measure into a product of the first
coordinate and the rest, `setLIntegral_prod` factorizes the two-factor integral, and the
induction hypothesis handles the remaining `n` factors. -/
lemma set_lintegral_prod_gaussianPDF {n : ℕ} (μ : Fin n → ℝ) (v : NNReal) (hv : v ≠ 0)
    (s : Fin n → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    ∫⁻ y in Set.pi Set.univ s, ∏ i : Fin n, gaussianPDF (μ i) v (y i) ∂volume =
      ∏ i : Fin n, ∫⁻ x in s i, gaussianPDF (μ i) v x ∂volume := by
  induction n with
  | zero =>
    -- `n = 0`: both products are empty and the box is `Set.univ`
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hpi : Set.pi Set.univ s = Set.univ := by
      ext x; simp only [Set.mem_pi, Set.mem_univ, true_implies, iff_true]
      exact fun i => i.elim0
    rw [hpi, setLIntegral_const, one_mul, volume_pi, Measure.pi_empty_univ]
  | succ n n_ih =>
    simp_rw [Fin.prod_univ_succ]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let f : ℝ × (Fin n → ℝ) → ℝ≥0∞ := fun z =>
      gaussianPDF (μ 0) v z.1 * ∏ j : Fin n, gaussianPDF (μ (Fin.succ j)) v (z.2 j)
    have hf_meas : Measurable f := by
      apply Measurable.mul
      · exact (measurable_gaussianPDF (μ 0) v).comp measurable_fst
      · apply Finset.measurable_prod; intro j _
        exact (measurable_gaussianPDF (μ (Fin.succ j)) v).comp
          ((measurable_pi_apply j).comp measurable_snd)
    have hcomp : ∀ y : Fin (n + 1) → ℝ,
        gaussianPDF (μ 0) v (y 0) * ∏ j : Fin n, gaussianPDF (μ (Fin.succ j)) v (y (Fin.succ j)) =
        f (e y) := fun y => rfl
    have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    calc ∫⁻ y in Set.pi Set.univ s, gaussianPDF (μ 0) v (y 0) *
            ∏ j : Fin n, gaussianPDF (μ (Fin.succ j)) v (y (Fin.succ j)) ∂volume
        = ∫⁻ y in Set.pi Set.univ s, f (e y) ∂volume := rfl
      _ = ∫⁻ z in e '' (Set.pi Set.univ s), f z ∂(volume.prod volume) :=
          hp.setLIntegral_comp_emb e.measurableEmbedding f (Set.pi Set.univ s)
      _ = ∫⁻ z in (s 0) ×ˢ Set.pi Set.univ (s ∘ Fin.succ), f z ∂(volume.prod volume) := by
          rw [piFinSuccAbove_image_pi]
      _ = ∫⁻ x₀ in s 0, ∫⁻ xrest in Set.pi Set.univ (s ∘ Fin.succ),
            gaussianPDF (μ 0) v x₀ * ∏ j : Fin n, gaussianPDF (μ (Fin.succ j)) v (xrest j)
            ∂volume ∂volume :=
          setLIntegral_prod _ hf_meas.aemeasurable
      _ = ∫⁻ x₀ in s 0, gaussianPDF (μ 0) v x₀ *
            ∫⁻ xrest in Set.pi Set.univ (s ∘ Fin.succ),
              ∏ j : Fin n, gaussianPDF (μ (Fin.succ j)) v (xrest j) ∂volume ∂volume := by
          congr 1; ext x₀
          rw [lintegral_const_mul']
          exact gaussianPDF_lt_top.ne
      _ = (∫⁻ x₀ in s 0, gaussianPDF (μ 0) v x₀ ∂volume) *
            ∫⁻ xrest in Set.pi Set.univ (s ∘ Fin.succ),
              ∏ j : Fin n, gaussianPDF (μ (Fin.succ j)) v (xrest j) ∂volume := by
          rw [lintegral_mul_const']
          -- the inner integral is at most the full integral, which is 1
          apply ne_top_of_le_ne_top ENNReal.one_ne_top
          have hfin : ∫⁻ (w : Fin n → ℝ), ∏ j : Fin n, gaussianPDF (μ (Fin.succ j)) v (w j) ∂volume = 1 := by
            have huniv := n_ih (μ ∘ Fin.succ) (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
            simp only [Function.comp_apply, Set.pi_univ, setLIntegral_univ] at huniv
            rw [huniv]
            simp only [lintegral_gaussianPDF_eq_one _ hv, Finset.prod_const_one]
          calc ∫⁻ (w : Fin n → ℝ) in Set.pi Set.univ (s ∘ Fin.succ),
                 ∏ j : Fin n, gaussianPDF (μ (Fin.succ j)) v (w j) ∂volume
              ≤ ∫⁻ (w : Fin n → ℝ), ∏ j : Fin n, gaussianPDF (μ (Fin.succ j)) v (w j) ∂volume :=
                setLIntegral_le_lintegral _ _
            _ = 1 := hfin
      _ = (∫⁻ x in s 0, gaussianPDF (μ 0) v x ∂volume) *
            ∏ j : Fin n, ∫⁻ x in (s ∘ Fin.succ) j, gaussianPDF (μ (Fin.succ j)) v x ∂volume := by
          congr 1
          exact n_ih (μ ∘ Fin.succ) (s ∘ Fin.succ) (fun i => hs (Fin.succ i))
      _ = (∫⁻ x in s 0, gaussianPDF (μ 0) v x ∂volume) *
            ∏ i : Fin n, ∫⁻ x in s (Fin.succ i), gaussianPDF (μ (Fin.succ i)) v x ∂volume := rfl

/-- The product of Gaussian measures `∏ᵢ N(μᵢ, v)` (with `v ≠ 0`) is Lebesgue measure with the
product density `∏ᵢ gaussianPDF (μ i) v (yᵢ)`.

**Proof**: by `Measure.pi_eq` it suffices to compare the two measures on boxes, where
`gaussianReal_apply` writes each factor as a set integral of `gaussianPDF` and
`set_lintegral_prod_gaussianPDF` factorizes the left side. -/
lemma pi_gaussianReal_eq_withDensity {n : ℕ} (μ : Fin n → ℝ) (v : NNReal) (hv : v ≠ 0) :
    Measure.pi (fun i => gaussianReal (μ i) v) =
      volume.withDensity (fun y => ∏ i : Fin n, gaussianPDF (μ i) v (y i)) := by
  let : ∀ i, SigmaFinite (gaussianReal (μ i) v) := fun _ => inferInstance
  -- `Measure.pi_eq`: it suffices to agree with `∏ᵢ μᵢ` on boxes
  refine Measure.pi_eq (μ := fun i => gaussianReal (μ i) v) (fun s hs => ?_)
  simp [MeasureTheory.withDensity_apply, MeasurableSet.univ_pi hs]
  simp_rw [gaussianReal_apply _ hv]
  -- Fubini factorization on boxes
  exact set_lintegral_prod_gaussianPDF μ v hv s hs

/-- If `g · ∏ᵢ gaussianPDFReal (μ i) v` is Lebesgue integrable (with `v ≠ 0`), then `g` is
integrable for the product Gaussian measure `∏ᵢ N(μᵢ, v)`; via
`integrable_withDensity_iff_integrable_smul'`. -/
lemma integrable_pi_gaussianReal_of_integrable_mul_density {n : ℕ}
    (μ : Fin n → ℝ) (v : NNReal) (hv : v ≠ 0) (g : (Fin n → ℝ) → ℝ)
    (hg_int : Integrable (fun y => g y * ∏ i, gaussianPDFReal (μ i) v (y i)) volume) :
    Integrable g (Measure.pi (fun i => gaussianReal (μ i) v)) := by
  rw [pi_gaussianReal_eq_withDensity μ v hv]
  let f : (Fin n → ℝ) → ℝ≥0∞ := fun y => ∏ i : Fin n, gaussianPDF (μ i) v (y i)
  have hf_meas : Measurable f := by
    apply Finset.measurable_prod
    intro i _
    exact (measurable_gaussianPDF (μ i) v).comp (measurable_pi_apply i)
  have hf_lt_top : ∀ y, f y < ⊤ := fun y => by
    apply ENNReal.prod_lt_top
    intro i _
    exact gaussianPDF_lt_top
  have hflt : ∀ᵐ y ∂volume, f y < ⊤ := Filter.Eventually.of_forall hf_lt_top
  refine (MeasureTheory.integrable_withDensity_iff_integrable_smul' hf_meas hflt).2 ?_
  have h_eq : ∀ y, (f y).toReal = ∏ i : Fin n, gaussianPDFReal (μ i) v (y i) := fun y => by
    simp only [f, ENNReal.toReal_prod, toReal_gaussianPDF]
  have h_smul : (fun x => (f x).toReal • g x) = (fun x => g x * (f x).toReal) := by
    ext x
    rw [smul_eq_mul, mul_comm]
  rw [h_smul]
  simp_rw [h_eq]
  exact hg_int

/-- Integrability conversion (reverse direction): if `g` is integrable w.r.t. a product Gaussian
measure, then `g * density` is Lebesgue integrable. -/
lemma integrable_mul_density_of_integrable_pi_gaussianReal {n : ℕ}
    (μ : Fin n → ℝ) (v : NNReal) (hv : v ≠ 0) (g : (Fin n → ℝ) → ℝ)
    (_hg_meas : Measurable g)
    (hg_int : Integrable g (Measure.pi (fun i => gaussianReal (μ i) v))) :
    Integrable (fun y => g y * ∏ i, gaussianPDFReal (μ i) v (y i)) volume := by
  have hg_int' := hg_int
  rw [pi_gaussianReal_eq_withDensity μ v hv] at hg_int'
  let f : (Fin n → ℝ) → ℝ≥0∞ := fun y => ∏ i : Fin n, gaussianPDF (μ i) v (y i)
  have hf_meas : Measurable f := by
    apply Finset.measurable_prod
    intro i _
    exact (measurable_gaussianPDF (μ i) v).comp (measurable_pi_apply i)
  have hf_lt_top : ∀ y, f y < ⊤ := fun y => by
    apply ENNReal.prod_lt_top
    intro i _
    exact gaussianPDF_lt_top
  have hg_int_vol :
      Integrable (fun y => (f y).toReal • g y) volume := by
    simpa [_hg_meas.aestronglyMeasurable] using
      (show Integrable (fun y => (f y).toReal • g y) volume from by
        simpa using
          ((integrable_withDensity_iff_integrable_smul' (μ := volume) (f := f) hf_meas
              (Filter.Eventually.of_forall hf_lt_top)).1 hg_int'))
  have h_smul : (fun y => (f y).toReal • g y) = fun y => g y * (f y).toReal := by
    ext y
    rw [smul_eq_mul, mul_comm]
  have h_toReal : ∀ y, (f y).toReal = ∏ i : Fin n, gaussianPDFReal (μ i) v (y i) := fun y => by
    simp [f, ENNReal.toReal_prod, toReal_gaussianPDF]
  simpa [h_smul, h_toReal, mul_assoc, mul_left_comm, mul_comm] using hg_int_vol

/-- The integral against `∏ᵢ N(μᵢ, v)` (with `v ≠ 0`) is the Lebesgue integral against the
product density `∏ᵢ gaussianPDFReal (μ i) v`. -/
lemma integral_pi_gaussianReal_eq_integral_prod_density {n : ℕ}
    (μ : Fin n → ℝ) (v : NNReal) (hv : v ≠ 0) (f : (Fin n → ℝ) → ℝ) :
    ∫ y, f y ∂(Measure.pi (fun i => gaussianReal (μ i) v)) =
      ∫ y, f y * ∏ i, gaussianPDFReal (μ i) v (y i) := by
  rw [pi_gaussianReal_eq_withDensity μ v hv]
  let dens : (Fin n → ℝ) → ℝ≥0∞ := fun y => ∏ i : Fin n, gaussianPDF (μ i) v (y i)
  have hdens_meas : Measurable dens := by
    apply Finset.measurable_prod
    intro i _
    exact (measurable_gaussianPDF (μ i) v).comp (measurable_pi_apply i)
  have hdens_lt_top : ∀ᵐ y ∂volume, dens y < ⊤ := by
    apply Filter.Eventually.of_forall
    intro y
    apply ENNReal.prod_lt_top
    intro i _
    exact gaussianPDF_lt_top
  have h_eq : ∀ y, (dens y).toReal = ∏ i : Fin n, gaussianPDFReal (μ i) v (y i) := fun y => by
    simp only [dens, ENNReal.toReal_prod, toReal_gaussianPDF]
  calc
    (∫ y, f y ∂volume.withDensity dens) =
        ∫ y, (dens y).toReal • f y ∂volume := by
          simpa using
            (integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt_top (g := f))
    _ = ∫ y, f y * ∏ i, gaussianPDFReal (μ i) v (y i) := by
          congr 1
          ext y
          simp only [h_eq, smul_eq_mul, mul_comm]

/-- The pushforward of the product Gaussian under the affine map equals a product of
shifted Gaussians. -/
lemma pi_gaussianReal_map_ouAffine {n : ℕ} {t : ℝ} (x : Fin n → ℝ) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (ouAffineMap (ouRho t) (ouSigma t) x) =
      Measure.pi (fun i => gaussianReal (ouRho t * x i) ⟨(ouSigma t)^2, sq_nonneg _⟩) := by
  -- reduce to the one-dimensional pushforwards
  have h_aemeas : ∀ i : Fin n, AEMeasurable (fun z => ouRho t * x i + ouSigma t * z)
      (gaussianReal 0 1) := fun i => by measurability
  have h_map := Measure.pi_map_pi h_aemeas
  have h_eq : ouAffineMap (ouRho t) (ouSigma t) x =
      (fun z i => (fun zi => ouRho t * x i + ouSigma t * zi) (z i)) := by
    ext z i
    simp only [ouAffineMap]
  rw [h_eq, h_map]
  congr 1
  funext i
  exact gaussianReal_map_affine' (ouRho t * x i) (ouSigma t)

/-- Kernel form of the Ornstein–Uhlenbeck semigroup: for `t > 0`, measurable `g`, and `x` such
that `y ↦ g(y) K_t(x,y)` is Lebesgue integrable,

`P_t g(x) = ∫ g(ρx + σz) dγ(z) = ∫ g(y) K_t(x,y) dλ(y)`,

where `K_t(x,y) = ouKernelDensity t x y`. This lets derivatives in `x` fall on the smooth kernel
when `g` is only bounded measurable. -/
lemma ornsteinUhlenbeck'_eq_integral_ouKernelDensity {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    (x : Fin n → ℝ)
    (hg_int : Integrable (fun y => g y * ouKernelDensity t x y) volume) :
    ornsteinUhlenbeck' n t g x = ∫ y, g y * ouKernelDensity t x y := by
  unfold ornsteinUhlenbeck' gaussianNoiseOp
  simp only []

  -- `exp(-t) = ouRho t` and `√(1 - exp(-t)²) = ouSigma t`
  have hρ_def : Real.exp (-t) = ouRho t := rfl
  have hσ_def : Real.sqrt (1 - (ouRho t)^2) = ouSigma t := by
    rw [← ouSigma_sq_of_nonneg (le_of_lt ht), Real.sqrt_sq (ouSigma_nonneg t)]

  -- Step 1: the integrand is `g ∘ ouAffineMap`
  have h_integrand_eq : (fun z : Fin n → ℝ => g (fun i => Real.exp (-t) * x i +
      Real.sqrt (1 - Real.exp (-t) ^ 2) * z i)) =
      (fun z => g (ouAffineMap (ouRho t) (ouSigma t) x z)) := by
    ext z
    unfold ouAffineMap
    simp only [hρ_def, hσ_def]

  rw [h_integrand_eq]

  -- Step 2: change variables to the pushforward measure
  have h_meas_affine : Measurable (ouAffineMap (ouRho t) (ouSigma t) x) :=
    ouAffineMap_measurable (ouRho t) (ouSigma t) x
  rw [← integral_map h_meas_affine.aemeasurable hg_meas.aestronglyMeasurable]

  -- Step 3: the pushforward is `∏ᵢ N(ρxᵢ, σ²)` (`pi_gaussianReal_map_ouAffine`)
  rw [pi_gaussianReal_map_ouAffine x]

  -- Step 4: pass to the Lebesgue integral with the product density
  have hv : (⟨(ouSigma t)^2, sq_nonneg _⟩ : NNReal) ≠ 0 := by
    simp only [ne_eq]
    intro h
    have : (ouSigma t)^2 = 0 := by simpa using h
    exact pow_ne_zero 2 (ne_of_gt (ouSigma_pos ht)) this
  have h_density_eq : ∀ y, (∏ i : Fin n, gaussianPDFReal (ouRho t * x i)
      ⟨(ouSigma t)^2, sq_nonneg _⟩ (y i)) = ouKernelDensity t x y := by
    intro y
    unfold ouKernelDensity
    apply Finset.prod_congr rfl
    intro i _
    rw [← gaussianDensity1D_eq_gaussianPDFReal _ (sq_pos_of_pos (ouSigma_pos ht))]
  have hg_int' : Integrable g (Measure.pi fun i => gaussianReal (ouRho t * x i)
      ⟨(ouSigma t)^2, sq_nonneg _⟩) := by
    apply integrable_pi_gaussianReal_of_integrable_mul_density _ _ hv _
    simp only [h_density_eq]
    exact hg_int
  rw [integral_pi_gaussianReal_eq_integral_prod_density (fun i => ouRho t * x i) _ hv g]
  simp only [h_density_eq]

end Regularization

end
end Gaussian
