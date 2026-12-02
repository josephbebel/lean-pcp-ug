import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Gaussian.Measure.StdNormal
import Gaussian.Measure.Basic

import Gaussian.Isoperimetry.BasicLemmas
import Gaussian.Isoperimetry.PolynomialNorms
import Gaussian.Borell.GradientBounds.Arithmetic
import Gaussian.Borell.GradientBounds.DifferentialRules
import Gaussian.Borell.GradientBounds.FStructural
import Gaussian.Borell.GradientBounds.FPoly
import Gaussian.Borell.GradientBounds.FContinuity
import Gaussian.Borell.GradientBounds.Vt
import Gaussian.Borell.GradientBounds.GStructural
import Gaussian.Borell.GradientBounds.GPoly
import Gaussian.Borell.GradientBounds.GContinuity
import Gaussian.Isoperimetry.ProfileLemmas
import Gaussian.Isoperimetry.Euclidean.LinearFunctional
import Gaussian.CDF.Measurability
open Finset
namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open Classical BobkovHelpers

noncomputable section

/-!
# The one-dimensional Gaussian first-moment bound

This file proves `|∫ z · 1_A(z) dγ(z)| ≤ I(γ(A))` for measurable `A ⊆ ℝ`, where `γ` is the
standard Gaussian measure and `I` the Gaussian isoperimetric profile, with equality for
half-lines (`abs_integral_id_indicator_le_gaussianIsoProfile`). Among sets of given Gaussian
measure, `{z ≥ t}` maximizes `∫_A z dγ` and `{z ≤ s}` minimizes it.

`abs_integral_mul_id_le_gaussianIsoProfile_of_mem_Icc` extends the bound to measurable
integrable `g : ℝ → [0,1]`: `|∫ g(z) · z dγ(z)| ≤ I(∫ g dγ)`. The proof writes `g` as the
integral of its level-set indicators (layer cake), interchanges the integrals by Fubini, applies
the bound for sets and the triangle inequality, and finishes with Jensen's inequality for the
concave profile `I`.

The multidimensional bounds built on this are in
`Gaussian.RobustBorell.FirstMoment.HalfspaceConditioning` and
`Gaussian.RobustBorell.FirstMoment.HalfspaceGradient`.
-/

namespace HalfspaceFirstMoment

/-! ## The first moment of a half-line

For `A = {z ≥ t}`, `∫_A z dγ(z) = φ(t)`. -/

/-- Half-lines attain the bound `|∫ z·1_A dγ| ≤ I(γ(A))`: for `A = {z ≥ t}`, with
`γ(A) = 1 - Φ(t)`, `∫ z·1_A dγ = φ(t) = I(1 - Φ(t))`. -/
lemma halfspace_achieves_first_moment_bound (t : ℝ) :
    ∫ z, z * (Set.Ici t).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) =
    gaussianIsoProfile (1 - stdNormalCDF t) := by
  rw [integral_id_mul_indicator_Ici]
  -- I(u) = φ(Φ⁻¹(u)) for u ∈ (0,1), and 1 - Φ(t) ∈ (0,1);
  -- Φ⁻¹(1 - Φ(t)) = -t, so I(1 - Φ(t)) = φ(-t) = φ(t)
  have h01 : 1 - stdNormalCDF t ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · linarith [stdNormalCDF_lt_one t]
    · linarith [stdNormalCDF_pos t]
  rw [gaussianIsoProfile_of_mem_Ioo h01]
  have hquant : stdNormalQuantile (1 - stdNormalCDF t) = -t := by
    have h1 : 0 < stdNormalCDF t := stdNormalCDF_pos t
    have h2 : stdNormalCDF t < 1 := stdNormalCDF_lt_one t
    rw [stdNormalQuantile_one_sub (stdNormalCDF t) h1 h2]
    rw [stdNormalCDF_quantile t]
  rw [hquant]
  -- φ is even
  unfold stdNormalPDF
  ring_nf

/-! ## The first-moment bound for sets

For measurable `A ⊆ ℝ`: `|∫_A z dγ| ≤ I(γ(A))`. -/

/-- First-moment bound for sets: for measurable `A ⊆ ℝ`, `|∫ z·1_A(z) dγ(z)| ≤ I(γ(A))`,
with equality for half-lines.

Among measurable sets of given Gaussian measure, upper half-lines maximize the first moment and
lower half-lines minimize it (`integral_id_indicator_le_integral_halfspace` and
`integral_halfspace_le_integral_id_indicator`); with the half-line moments computed above, this
gives the bound. -/
theorem abs_integral_id_indicator_le_gaussianIsoProfile (A : Set ℝ)
    (hA : MeasurableSet A) :
    |∫ z, z * A.indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1)| ≤
    gaussianIsoProfile ((gaussianReal 0 1).real A) := by
  /-
  If `γ(A) ∈ {0, 1}` both sides vanish. For `γ(A) = μ ∈ (0,1)`, compare `A` with the lower
  half-line `{z ≤ Φ⁻¹(μ)}` and the upper half-line `{z ≥ Φ⁻¹(1-μ)}`, whose first moments are
  `-I(μ)` and `I(μ)`.
  -/
  set μ := (gaussianReal 0 1).real A with hμ_def
  have hμ_nonneg : 0 ≤ μ := MeasureTheory.measureReal_nonneg
  have hμ_le_one : μ ≤ 1 := by
    rw [hμ_def]
    exact MeasureTheory.measureReal_le_one (μ := gaussianReal 0 1) (s := A)
  by_cases hμ_pos : 0 < μ
  · by_cases hμ_lt_one : μ < 1
    · have hμ_mem : μ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hμ_pos, hμ_lt_one⟩
      have hI_pos : 0 < gaussianIsoProfile μ := gaussianIsoProfile_pos hμ_mem
      -- -I(μ) ≤ ∫_A z dγ ≤ I(μ)
      rw [abs_le]
      constructor
      · -- lower bound: ∫_A z dγ ≥ ∫_{z ≤ s} z dγ = -I(μ) for s = Φ⁻¹(μ)
        set s := stdNormalQuantile μ with hs_def
        -- γ(Iic s) = μ
        have h_meas_Iic : (gaussianReal 0 1).real (Set.Iic s) = μ := by
          simp only [MeasureTheory.Measure.real]
          have h_iic_eq : (gaussianReal 0 1) (Set.Iic s) = ENNReal.ofReal (stdNormalCDF s) := by
            simp [stdNormalCDF, ProbabilityTheory.cdf_eq_real, MeasureTheory.Measure.real]
          have h_cdf_val : stdNormalCDF s = μ := stdNormalQuantile_spec μ hμ_pos hμ_lt_one
          rw [h_iic_eq, ENNReal.toReal_ofReal (stdNormalCDF_nonneg s), h_cdf_val]
        -- ∫_{z ≤ s} z dγ = -φ(s) = -I(μ)
        have h_halfspace_val : ∫ z, z * (Set.Iic s).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) =
            -gaussianIsoProfile μ := by
          rw [integral_id_mul_indicator_Iic s]
          rw [gaussianIsoProfile_of_mem_Ioo hμ_mem]
        -- the lower half-line minimizes the first moment
        have h_meas_eq : (gaussianReal 0 1).real A = (gaussianReal 0 1).real (Set.Iic s) := by
          rw [← hμ_def, h_meas_Iic]
        have h_rearr := integral_halfspace_le_integral_id_indicator A hA s h_meas_eq
        rw [h_halfspace_val] at h_rearr
        linarith
      · -- upper bound: ∫_A z dγ ≤ ∫_{z ≥ t} z dγ = I(μ) for t = Φ⁻¹(1-μ)
        set t := stdNormalQuantile (1 - μ) with ht_def
        -- γ(Ici t) = μ
        have h1μ_mem : 1 - μ ∈ Set.Ioo (0 : ℝ) 1 := by
          constructor
          · linarith [hμ_lt_one]
          · linarith [hμ_pos]
        have h_meas_Ioi : (gaussianReal 0 1).real (Set.Ioi t) = μ := by
          rw [stdNormalCDF_Ioi]
          rw [stdNormalQuantile_spec (1 - μ) h1μ_mem.1 h1μ_mem.2]
          ring
        -- γ(Ici t) = γ(Ioi t), as γ has no atoms
        have h_meas_Ici : (gaussianReal 0 1).real (Set.Ici t) = μ := by
          have h_ae : Set.Ici t =ᵐ[gaussianReal 0 1] Set.Ioi t := by
            have _h_noatoms : MeasureTheory.NullSingletonClass (gaussianReal 0 1) :=
              ProbabilityTheory.nullSingletonClass_gaussianReal (one_ne_zero : (1 : NNReal) ≠ 0)
            exact MeasureTheory.Ioi_ae_eq_Ici.symm
          rw [← h_meas_Ioi]
          exact MeasureTheory.measureReal_congr h_ae
        -- ∫_{z ≥ t} z dγ = I(1 - Φ(t)) = I(μ)
        have h_halfspace_val : ∫ z, z * (Set.Ici t).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) =
            gaussianIsoProfile μ := by
          rw [halfspace_achieves_first_moment_bound t]
          congr 1
          rw [stdNormalQuantile_spec (1 - μ) h1μ_mem.1 h1μ_mem.2]
          ring
        -- the upper half-line maximizes the first moment, since it selects the largest values
        -- of z
        rw [← h_halfspace_val]
        have h_meas_eq : (gaussianReal 0 1).real A = (gaussianReal 0 1).real (Set.Ici t) := by
          rw [← hμ_def, h_meas_Ici]
        exact integral_id_indicator_le_integral_halfspace A hA t h_meas_eq
    · -- case μ = 1: I(1) = 0, and A has full measure, so ∫_A z dγ = ∫ z dγ = 0
      push Not at hμ_lt_one
      have hμ_eq_one : μ = 1 := le_antisymm hμ_le_one hμ_lt_one
      rw [hμ_eq_one]
      rw [gaussianIsoProfile_eq_zero_of_le (Or.inr (le_refl 1))]
      -- γ(Aᶜ) = 0
      have h_compl_real : (gaussianReal 0 1).real Aᶜ = 0 := by
        have h_prob := MeasureTheory.measureReal_add_measureReal_compl hA
            (μ := gaussianReal 0 1)
        have h_univ : (gaussianReal 0 1).real Set.univ = 1 := MeasureTheory.probReal_univ
        rw [h_univ] at h_prob
        linarith [hμ_eq_one]
      have h_compl_ennreal : (gaussianReal 0 1) Aᶜ = 0 := by
        rw [MeasureTheory.Measure.real] at h_compl_real
        rcases (ENNReal.toReal_eq_zero_iff _).mp h_compl_real with h | h
        · exact h
        · exact absurd h (MeasureTheory.measure_ne_top _ _)
      have h_int_eq : ∫ z, z * A.indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) =
          ∫ z, z ∂(gaussianReal 0 1) := by
        apply MeasureTheory.integral_congr_ae
        have h_ae : ∀ᵐ z ∂(gaussianReal 0 1), z ∈ A := by
          rw [MeasureTheory.ae_iff]
          simpa [Set.compl_def] using h_compl_ennreal
        filter_upwards [h_ae] with z hz
        simp only [Set.indicator, Pi.one_apply, ite_eq_left hz, mul_one]
      rw [h_int_eq]
      rw [ProbabilityTheory.integral_id_gaussianReal, abs_zero]
  · -- case μ = 0: I(0) = 0 and the indicator vanishes a.e.
    push Not at hμ_pos
    have hμ_eq_zero : μ = 0 := le_antisymm hμ_pos hμ_nonneg
    rw [hμ_eq_zero]
    rw [gaussianIsoProfile_eq_zero_of_le (Or.inl (le_refl 0))]
    have h_A_null : (gaussianReal 0 1) A = 0 := by
      have h_not_top : (gaussianReal 0 1) A ≠ ⊤ := MeasureTheory.measure_ne_top _ _
      rw [hμ_def, MeasureTheory.Measure.real] at hμ_eq_zero
      rcases (ENNReal.toReal_eq_zero_iff _).mp hμ_eq_zero with h | h
      · exact h
      · exact absurd h h_not_top
    have h_int_eq : ∫ z, z * A.indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) = 0 := by
      have h_ae : ∀ᵐ z ∂(gaussianReal 0 1), z ∉ A := by
        rw [MeasureTheory.ae_iff]
        convert h_A_null using 2
        ext z
        simp only [Set.mem_ofPred_eq, not_not]
      have h_zero_ae : ∀ᵐ z ∂(gaussianReal 0 1), z * A.indicator (1 : ℝ → ℝ) z = 0 := by
        filter_upwards [h_ae] with z hz
        simp only [Set.indicator, Pi.one_apply, ite_eq_right hz, mul_zero]
      exact MeasureTheory.integral_eq_zero_of_ae h_zero_ae
    rw [h_int_eq, abs_zero]

/-! ## Extension to `[0,1]`-valued functions

By the layer-cake decomposition `g(z) = ∫₀¹ 1_{g(z) > λ} dλ` and Jensen's inequality for the
concave `I`. -/

/-! ### Level sets, layer cake and Fubini -/

/-- Level sets of measurable functions are measurable. -/
lemma measurableSet_levelSet (g : ℝ → ℝ) (hg_meas : Measurable g) (lam : ℝ) :
    MeasurableSet {z | lam < g z} :=
  hg_meas measurableSet_Ioi

/-- The Gaussian measure of a level set `{z | λ < g z}` is in `[0,1]`. -/
lemma levelSet_measureReal_mem_Icc (g : ℝ → ℝ) (lam : ℝ) :
    (gaussianReal 0 1).real {z | lam < g z} ∈ Set.Icc 0 1 := by
  constructor
  · exact MeasureTheory.measureReal_nonneg
  · exact MeasureTheory.measureReal_le_one

/-- For `[0,1]`-valued `g`, the level sets `{z | λ < g z}` with `λ ≥ 1` are empty. -/
lemma levelSet_empty_of_ge_one (g : ℝ → ℝ) (hg_bound : ∀ z, g z ∈ Set.Icc 0 1)
    (lam : ℝ) (hlam : 1 ≤ lam) : {z | lam < g z} = ∅ := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
  exact le_trans (hg_bound z).2 hlam

/-- For `[0,1]`-valued `g`, the level sets `{z | λ < g z}` with `λ ≥ 1` have measure 0. -/
lemma levelSet_measureReal_zero_of_ge_one (g : ℝ → ℝ) (hg_bound : ∀ z, g z ∈ Set.Icc 0 1)
    (lam : ℝ) (hlam : 1 ≤ lam) : (gaussianReal 0 1).real {z | lam < g z} = 0 := by
  rw [levelSet_empty_of_ge_one g hg_bound lam hlam]
  simp only [MeasureTheory.measureReal_empty]

/-- The first moment of the level set `{z | λ < g z}`: `∫ z · 1_{λ < g(z)} dγ`. -/
def innerIntegral (g : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ z, z * ({w | lam < g w}.indicator (1 : ℝ → ℝ)) z ∂(gaussianReal 0 1)

/-- The first moment of a level set is at most `I` of its measure
(`abs_integral_id_indicator_le_gaussianIsoProfile`). -/
lemma abs_innerIntegral_le_gaussianIsoProfile (g : ℝ → ℝ) (hg_meas : Measurable g) (lam : ℝ) :
    |innerIntegral g lam| ≤ gaussianIsoProfile ((gaussianReal 0 1).real {z | lam < g z}) := by
  unfold innerIntegral
  exact abs_integral_id_indicator_le_gaussianIsoProfile _ (measurableSet_levelSet g hg_meas lam)

/-- The Gaussian measure `γ({z | λ < g z})` of a level set of `g`. -/
def levelSetMeasure (g : ℝ → ℝ) (lam : ℝ) : ℝ :=
  (gaussianReal 0 1).real {z | lam < g z}

/-- Level set measure is nonnegative. -/
lemma levelSetMeasure_nonneg (g : ℝ → ℝ) (lam : ℝ) : 0 ≤ levelSetMeasure g lam := by
  unfold levelSetMeasure
  exact MeasureTheory.measureReal_nonneg

/-- Level set measure is at most 1. -/
lemma levelSetMeasure_le_one (g : ℝ → ℝ) (lam : ℝ) : levelSetMeasure g lam ≤ 1 := by
  unfold levelSetMeasure
  exact MeasureTheory.measureReal_le_one

/-- Level set measure is in [0,1]. -/
lemma levelSetMeasure_mem_Icc (g : ℝ → ℝ) (lam : ℝ) :
    levelSetMeasure g lam ∈ Set.Icc 0 1 :=
  ⟨levelSetMeasure_nonneg g lam, levelSetMeasure_le_one g lam⟩

/-- Pointwise layer cake: `g(z) = ∫_{(0,1]} 1_{λ < g(z)} dλ` for `[0,1]`-valued `g`. -/
lemma layercake_pointwise (g : ℝ → ℝ) (hg_bound : ∀ z, g z ∈ Set.Icc 0 1) (z : ℝ) :
    g z = ∫ lam in Set.Ioc 0 1, ({w | lam < g w}.indicator (1 : ℝ → ℝ)) z := by
  -- the indicator is 1 exactly when λ ∈ Iio (g z)
  have h_eq : (∫ lam in Set.Ioc 0 1, ({w | lam < g w}.indicator (1 : ℝ → ℝ)) z) =
      ∫ lam in Set.Ioc 0 1, (Set.Iio (g z)).indicator (fun _ => (1 : ℝ)) lam := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro lam _
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, Set.mem_Iio]
  rw [h_eq]
  have hg0 := (hg_bound z).1
  have hg1 := (hg_bound z).2
  rw [setIntegral_indicator measurableSet_Iio]
  -- (0,1] ∩ (-∞, g z) = (0, g z) since g z ∈ [0,1]
  have h_inter : Set.Ioc 0 1 ∩ Set.Iio (g z) = Set.Ioo 0 (g z) := by
    ext lam
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
    constructor
    · intro ⟨⟨h01, _⟩, h2⟩
      exact ⟨h01, h2⟩
    · intro ⟨h1, h2⟩
      exact ⟨⟨h1, le_of_lt (lt_of_lt_of_le h2 hg1)⟩, h2⟩
  rw [h_inter, MeasureTheory.setIntegral_one_eq_measureReal]
  simp only [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hg0]

/-- The joint integrand `(λ, z) ↦ z * 1_{λ < g(z)}` of the Fubini argument. -/
def fubiniIntegrandL3 (g : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun ⟨lam, z⟩ => z * ({w | lam < g w}.indicator (1 : ℝ → ℝ)) z

/-- The joint integrand is strongly measurable. -/
lemma stronglyMeasurable_fubiniIntegrandL3 (g : ℝ → ℝ) (hg_meas : Measurable g) :
    StronglyMeasurable (fubiniIntegrandL3 g) := by
  unfold fubiniIntegrandL3
  -- {(λ, z) | λ < g(z)} is measurable in the product
  have h_set_meas : MeasurableSet {p : ℝ × ℝ | p.1 < g p.2} := by
    apply measurableSet_lt measurable_fst (hg_meas.comp measurable_snd)
  have h_ind_meas : Measurable (fun p : ℝ × ℝ =>
      ({w | p.1 < g w}.indicator (1 : ℝ → ℝ)) p.2) := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    exact Measurable.ite h_set_meas measurable_const measurable_const
  exact (measurable_snd.stronglyMeasurable.mul h_ind_meas.stronglyMeasurable)

/-- `|z|` is integrable for the standard Gaussian. -/
lemma integrable_abs_id_gaussianReal01 : Integrable (fun z => |z|) (gaussianReal 0 1) :=
  integrable_id_gaussianReal01.norm

/-- For fixed `λ`, `z ↦ z * 1_{λ < g(z)}` is Gaussian-integrable. -/
lemma integrable_inner_L3 (g : ℝ → ℝ) (hg_meas : Measurable g) (lam : ℝ) :
    Integrable (fun z => z * ({w | lam < g w}.indicator (1 : ℝ → ℝ)) z) (gaussianReal 0 1) := by
  have h_ms : MeasurableSet {w | lam < g w} := measurableSet_levelSet g hg_meas lam
  have h_ind_meas : Measurable (({w | lam < g w}.indicator (1 : ℝ → ℝ))) :=
    Measurable.indicator measurable_const h_ms
  have h_aesm : AEStronglyMeasurable (fun z => z * ({w | lam < g w}.indicator (1 : ℝ → ℝ)) z) (gaussianReal 0 1) :=
    (measurable_id.mul (h_ind_meas.comp measurable_id)).aestronglyMeasurable
  exact integrable_id_gaussianReal01.mono h_aesm (Filter.Eventually.of_forall (fun z => by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    by_cases h : lam < g z
    · simp [h]
    · simp [h, abs_nonneg z]))

/-- The product measure of the Fubini argument: Lebesgue measure on `(0,1]` times `γ`. -/
abbrev prodMeasure_L3 : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioc 0 1)).prod (gaussianReal 0 1)

/-- `prodMeasure_L3` is s-finite. -/
instance : SFinite prodMeasure_L3 := by
  unfold prodMeasure_L3
  infer_instance

/-- The joint integrand `(λ, z) ↦ z * 1_{λ < g(z)}`, written with projections. -/
def uncurriedIntegrand_L3 (g : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => p.2 * ({w | p.1 < g w}.indicator (1 : ℝ → ℝ)) p.2

/-- `uncurriedIntegrand_L3` equals `fubiniIntegrandL3`. -/
lemma uncurriedIntegrand_eq_fubiniIntegrand (g : ℝ → ℝ) :
    uncurriedIntegrand_L3 g = fubiniIntegrandL3 g := by
  ext ⟨lam, z⟩
  rfl

/-- The joint integrand is bounded by `|z|`. -/
lemma norm_uncurriedIntegrand_le (g : ℝ → ℝ) (p : ℝ × ℝ) :
    ‖uncurriedIntegrand_L3 g p‖ ≤ ‖p.2‖ := by
  unfold uncurriedIntegrand_L3
  simp only [Real.norm_eq_abs, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  by_cases h : p.1 < g p.2
  · simp [h]
  · simp [h]

/-- The uncurried integrand is measurable. -/
lemma measurable_uncurriedIntegrand_L3 (g : ℝ → ℝ) (hg_meas : Measurable g) :
    Measurable (uncurriedIntegrand_L3 g) := by
  unfold uncurriedIntegrand_L3
  have h_set_meas : MeasurableSet {p : ℝ × ℝ | p.1 < g p.2} := by
    apply measurableSet_lt measurable_fst (hg_meas.comp measurable_snd)
  have h_ind_meas : Measurable (fun p : ℝ × ℝ =>
      ({w | p.1 < g w}.indicator (1 : ℝ → ℝ)) p.2) := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    exact Measurable.ite h_set_meas measurable_const measurable_const
  exact measurable_snd.mul h_ind_meas

/-- `|z|` is integrable for `prodMeasure_L3`. -/
lemma integrable_snd_norm_prodMeasure_L3 :
    Integrable (fun p : ℝ × ℝ => ‖p.2‖) prodMeasure_L3 := by
  unfold prodMeasure_L3
  -- |z| is γ-integrable and (0,1] has measure 1
  have h_int_gamma : Integrable (fun z => ‖z‖) (gaussianReal 0 1) :=
    integrable_abs_id_gaussianReal01
  rw [← integrable_norm_iff (measurable_snd.norm.aestronglyMeasurable)]
  simp only [norm_norm]
  have h_eq : (fun p : ℝ × ℝ => ‖p.2‖) = (fun z : ℝ => ‖z‖) ∘ Prod.snd := rfl
  rw [h_eq]
  exact h_int_gamma.comp_snd (volume.restrict (Set.Ioc 0 1))

/-- The joint integrand is integrable for `prodMeasure_L3`. -/
lemma integrable_uncurriedIntegrand_L3 (g : ℝ → ℝ) (hg_meas : Measurable g) :
    Integrable (uncurriedIntegrand_L3 g) prodMeasure_L3 := by
  have h_meas := measurable_uncurriedIntegrand_L3 g hg_meas
  have h_bound : ∀ p : ℝ × ℝ, ‖uncurriedIntegrand_L3 g p‖ ≤ ‖p.2‖ := by
    intro p
    rw [Real.norm_eq_abs]
    exact norm_uncurriedIntegrand_le g p
  have h_bound' : ∀ p : ℝ × ℝ, ‖uncurriedIntegrand_L3 g p‖ ≤ ‖(fun q : ℝ × ℝ => ‖q.2‖) p‖ := by
    intro p
    simp only [norm_norm]
    exact h_bound p
  exact integrable_snd_norm_prodMeasure_L3.mono h_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall h_bound')

/-- Integrating the joint integrand over `z` gives `innerIntegral g λ`. -/
lemma integral_uncurried_eq_innerIntegral (g : ℝ → ℝ) (lam : ℝ) :
    ∫ z, uncurriedIntegrand_L3 g (lam, z) ∂(gaussianReal 0 1) = innerIntegral g lam := by
  unfold uncurriedIntegrand_L3 innerIntegral
  rfl

/-- Layer cake for `g(z) * z`: `g(z) * z = ∫_{(0,1]} z * 1_{λ < g(z)} dλ`. -/
lemma mul_id_eq_integral_inner (g : ℝ → ℝ) (hg_bound : ∀ z, g z ∈ Set.Icc 0 1) (z : ℝ) :
    g z * z = ∫ lam in Set.Ioc 0 1, z * ({w | lam < g w}.indicator (1 : ℝ → ℝ)) z := by
  have h_lc := layercake_pointwise g hg_bound z
  calc g z * z = (∫ lam in Set.Ioc 0 1, ({w | lam < g w}.indicator (1 : ℝ → ℝ)) z) * z := by
          rw [h_lc]
    _ = ∫ lam in Set.Ioc 0 1, ({w | lam < g w}.indicator (1 : ℝ → ℝ)) z * z := by
          have h_smul : ∀ lam, ({w | lam < g w}.indicator (1 : ℝ → ℝ)) z * z =
              ({w | lam < g w}.indicator (1 : ℝ → ℝ)) z • z := fun _ => (smul_eq_mul _ _).symm
          simp_rw [h_smul, ← smul_eq_mul]
          exact (integral_smul_const _ z).symm
    _ = ∫ lam in Set.Ioc 0 1, z * ({w | lam < g w}.indicator (1 : ℝ → ℝ)) z := by
          congr 1; ext lam; ring

/-- Fubini for the layer cake: `∫ g(z)·z dγ = ∫_{(0,1]} (∫ z·1_{λ < g(z)} dγ) dλ` for
measurable `[0,1]`-valued `g`. Write `g(z)` as `∫₀¹ 1_{λ < g(z)} dλ` and swap the integrals; the
joint integrand is bounded by `|z|`, which is integrable for `γ × Lebesgue|_{(0,1]}`. -/
lemma fubini_swap_L3 (g : ℝ → ℝ) (hg_meas : Measurable g)
    (hg_bound : ∀ z, g z ∈ Set.Icc 0 1) (_hg_int : Integrable g (gaussianReal 0 1)) :
    ∫ z, g z * z ∂(gaussianReal 0 1) = ∫ lam in Set.Ioc 0 1, innerIntegral g lam := by
  -- pointwise layer cake
  have h_rewrite : (fun z => g z * z) =
      (fun z => ∫ lam in Set.Ioc 0 1, z * ({w | lam < g w}.indicator (1 : ℝ → ℝ)) z) := by
    ext z
    exact mul_id_eq_integral_inner g hg_bound z
  rw [h_rewrite]
  -- Fubini (`integral_integral_swap`) for f(z, λ) = z * 1_{λ < g(z)}
  let f : ℝ → ℝ → ℝ := fun z lam => z * ({w | lam < g w}.indicator (1 : ℝ → ℝ)) z
  have h_int := integrable_uncurriedIntegrand_L3 g hg_meas
  have h_eq_swap : Function.uncurry f = uncurriedIntegrand_L3 g ∘ Prod.swap := by
    ext ⟨z, lam⟩
    simp only [Function.uncurry_apply_pair, f, Function.comp_apply, Prod.swap_prod_mk,
      uncurriedIntegrand_L3]
  have h_f_int : Integrable (Function.uncurry f)
      ((gaussianReal 0 1).prod (volume.restrict (Set.Ioc 0 1))) := by
    unfold prodMeasure_L3 at h_int
    rw [h_eq_swap]
    exact h_int.swap
  have h_swap := MeasureTheory.integral_integral_swap (f := f) h_f_int
  simp only [f] at h_swap
  simpa [innerIntegral] using h_swap

/-- Layer cake for the mean: `∫ g dγ = ∫_{(0,1]} γ({g > λ}) dλ` for integrable `[0,1]`-valued
`g`, the formula `∫ g dγ = ∫_0^∞ γ({g > λ}) dλ` with the integrand vanishing for `λ ≥ 1`. -/
lemma mean_eq_integral_levelSetMeasure (g : ℝ → ℝ)
    (hg_bound : ∀ z, g z ∈ Set.Icc 0 1) (hg_int : Integrable g (gaussianReal 0 1)) :
    ∫ z, g z ∂(gaussianReal 0 1) = ∫ lam in Set.Ioc 0 1, levelSetMeasure g lam := by
  have hg_nn : 0 ≤ᵐ[gaussianReal 0 1] g := Filter.Eventually.of_forall (fun z => (hg_bound z).1)
  rw [hg_int.integral_eq_integral_meas_lt hg_nn]
  -- the layer-cake integral over Ioi 0 equals the one over Ioc 0 1, since the integrand
  -- vanishes for λ > 1
  have h_vanish : ∀ t ∈ Set.Ioi 0 \ Set.Ioc 0 1, (gaussianReal 0 1).real {a | t < g a} = 0 := by
    intro t ⟨ht_pos, ht_not_Ioc⟩
    simp only [Set.mem_Ioc, not_and, not_le] at ht_not_Ioc
    have ht1 : 1 ≤ t := le_of_lt (ht_not_Ioc ht_pos)
    exact levelSet_measureReal_zero_of_ge_one g hg_bound t ht1
  have h_set :
      (∫ t in Set.Ioi (0 : ℝ), (gaussianReal 0 1).real {a | t < g a}) =
        ∫ t in Set.Ioc (0 : ℝ) 1, (gaussianReal 0 1).real {a | t < g a} := by
    simpa using
      (MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (μ := (volume : Measure ℝ)) (f := fun t : ℝ => (gaussianReal 0 1).real {a | t < g a})
        measurableSet_Ioi Set.Ioc_subset_Ioi_self h_vanish)
  simp [h_set, levelSetMeasure]

/-- `|I(t)| ≤ 1` for all `t`. -/
lemma gaussianIsoProfile_abs_le_one' {t : ℝ} : |gaussianIsoProfile t| ≤ 1 := by
  have h_nonneg : 0 ≤ gaussianIsoProfile t := gaussianIsoProfile_nonneg t
  rw [abs_of_nonneg h_nonneg]
  by_cases ht_interior : 0 < t ∧ t < 1
  · rw [gaussianIsoProfile_of_mem_Ioo ⟨ht_interior.1, ht_interior.2⟩]
    exact stdNormalPDF_le_one _
  · push Not at ht_interior
    have ht_bdry : t ≤ 0 ∨ 1 ≤ t := by
      rcases le_or_gt t 0 with h | h
      · left; exact h
      · right; exact ht_interior h
    rw [gaussianIsoProfile_eq_zero_of_le ht_bdry]
    norm_num

/-- `I(t) ≤ 1` for all `t`. -/
lemma gaussianIsoProfile_le_one' {t : ℝ} : gaussianIsoProfile t ≤ 1 := by
  have h := @gaussianIsoProfile_abs_le_one' t
  rw [abs_of_nonneg (gaussianIsoProfile_nonneg t)] at h
  exact h

/-- `|innerIntegral g λ| ≤ 1`, by the first-moment bound for sets and `I ≤ 1`. -/
lemma abs_innerIntegral_le_one (g : ℝ → ℝ) (hg_meas : Measurable g) (lam : ℝ) :
    |innerIntegral g lam| ≤ 1 := by
  calc |innerIntegral g lam|
      ≤ gaussianIsoProfile ((gaussianReal 0 1).real {z | lam < g z}) :=
          abs_innerIntegral_le_gaussianIsoProfile g hg_meas lam
    _ ≤ 1 := gaussianIsoProfile_le_one'

/-- `innerIntegral g` is integrable on `(0,1]`: it is bounded by 1 and, as a parametric
integral of a jointly measurable function, strongly measurable. -/
lemma innerIntegral_integrableOn (g : ℝ → ℝ) (hg_meas : Measurable g) :
    IntegrableOn (innerIntegral g) (Set.Ioc 0 1) := by
  apply Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
  -- innerIntegral g is strongly measurable as a parametric integral of the jointly
  -- measurable integrand (`StronglyMeasurable.integral_prod_right'`)
  · have h_eq : innerIntegral g = fun lam => ∫ z, fubiniIntegrandL3 g (lam, z) ∂(gaussianReal 0 1) := by
      ext lam
      unfold innerIntegral fubiniIntegrandL3
      simp only
    rw [h_eq]
    have h_sm := stronglyMeasurable_fubiniIntegrandL3 g hg_meas
    have h_int_sm : StronglyMeasurable (fun lam : ℝ =>
        ∫ z : ℝ, fubiniIntegrandL3 g (lam, z) ∂(gaussianReal 0 1)) :=
      h_sm.integral_prod_right' (ν := gaussianReal 0 1)
    exact h_int_sm.aestronglyMeasurable
  · apply Filter.Eventually.of_forall; intro lam
    simp only [Real.norm_eq_abs]
    exact abs_innerIntegral_le_one g hg_meas lam

/-- The Gaussian isoperimetric profile is measurable. -/
lemma gaussianIsoProfile_measurable : Measurable gaussianIsoProfile := by
  unfold gaussianIsoProfile
  apply Measurable.ite
  · exact measurableSet_Ioo
  · exact stdNormalPDF_continuous.measurable.comp measurable_stdNormalQuantile
  · exact measurable_const

/-- `λ ↦ I(γ({g > λ}))` is integrable on `(0,1]`. -/
lemma gaussianIsoProfile_levelSetMeasure_integrableOn (g : ℝ → ℝ) :
    IntegrableOn (fun lam => gaussianIsoProfile (levelSetMeasure g lam)) (Set.Ioc 0 1) := by
  apply Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
  -- λ ↦ γ({g > λ}) is antitone, hence measurable
  · have h_levelSet_meas : Measurable (levelSetMeasure g) := by
      unfold levelSetMeasure
      exact Measurable.ennreal_toReal (Antitone.measurable (fun lam1 lam2 hlam12 =>
        measure_mono (fun z hz => lt_of_le_of_lt hlam12 hz)))
    exact (gaussianIsoProfile_measurable.comp h_levelSet_meas).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro lam
    exact gaussianIsoProfile_abs_le_one'

/-- `λ ↦ γ({g > λ})` is integrable on `(0,1]`. -/
lemma levelSetMeasure_integrableOn (g : ℝ → ℝ) :
    IntegrableOn (levelSetMeasure g) (Set.Ioc 0 1) := by
  apply Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
  -- λ ↦ γ({g > λ}) is antitone, hence measurable
  · unfold levelSetMeasure
    apply (Measurable.ennreal_toReal (Antitone.measurable ?_)).aestronglyMeasurable
    intro lam1 lam2 hlam12
    exact measure_mono (fun z hz => lt_of_le_of_lt hlam12 hz)
  · apply Filter.Eventually.of_forall
    intro lam
    unfold levelSetMeasure
    rw [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg (μ := gaussianReal 0 1))]
    exact measureReal_le_one (μ := gaussianReal 0 1)

/-- The Lebesgue measure restricted to `Ioc 0 1` is a probability measure. -/
lemma isProbabilityMeasure_volume_restrict_Ioc_01 :
    IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  rw [isProbabilityMeasure_iff]
  simp only [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]

/-- Jensen's inequality for the concave profile `I` on `(0,1]`:
`∫_{(0,1]} I(h(λ)) dλ ≤ I(∫_{(0,1]} h(λ) dλ)` when `h` is integrable with values in `[0,1]`. -/
lemma jensen_gaussianIsoProfile (h : ℝ → ℝ)
    (hh_bound : ∀ lam ∈ Set.Ioc 0 1, h lam ∈ Set.Icc 0 1)
    (hh_int : IntegrableOn h (Set.Ioc 0 1))
    (hIh_int : IntegrableOn (gaussianIsoProfile ∘ h) (Set.Ioc 0 1)) :
    ∫ lam in Set.Ioc 0 1, gaussianIsoProfile (h lam) ≤
    gaussianIsoProfile (∫ lam in Set.Ioc 0 1, h lam) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Ioc_01
  -- Jensen for concave functions (`ConcaveOn.le_map_integral`)
  have h_concave : ConcaveOn ℝ (Set.Icc 0 1) gaussianIsoProfile := gaussianIsoProfile_concaveOn
  have h_cont : ContinuousOn gaussianIsoProfile (Set.Icc 0 1) := gaussianIsoProfile_continuousOn
  have h_closed : IsClosed (Set.Icc (0 : ℝ) 1) := isClosed_Icc
  have h_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), h x ∈ Set.Icc 0 1 := by
    rw [Filter.eventually_iff_exists_mem]
    use Set.Ioc 0 1
    constructor
    · exact ae_restrict_mem measurableSet_Ioc
    · exact fun x hx => hh_bound x hx
  exact ConcaveOn.le_map_integral h_concave h_cont h_closed h_ae hh_int hIh_int

/-- First-moment bound for `[0,1]`-valued functions: for measurable integrable
`g : ℝ → [0,1]`, `|∫ g(z)·z dγ(z)| ≤ I(∫ g dγ)`. This extends
`abs_integral_id_indicator_le_gaussianIsoProfile` from indicators to `[0,1]`-valued functions.

Proof outline:
1. Layer cake and Fubini (`fubini_swap_L3`): `∫ g(z)·z dγ(z) = ∫₀¹ (∫ 1_{g > λ}·z dγ) dλ`.
2. The bound for sets at each `λ` and the triangle inequality:
   `|∫ g·z dγ| ≤ ∫₀¹ I(γ({g > λ})) dλ`.
3. Jensen for the concave `I` (`jensen_gaussianIsoProfile`):
   `∫₀¹ I(γ({g > λ})) dλ ≤ I(∫₀¹ γ({g > λ}) dλ)`.
4. Layer cake for the mean (`mean_eq_integral_levelSetMeasure`): `∫₀¹ γ({g > λ}) dλ = ∫ g dγ`. -/
theorem abs_integral_mul_id_le_gaussianIsoProfile_of_mem_Icc
    (g : ℝ → ℝ) (hg_meas : Measurable g) (hg_bound : ∀ z, g z ∈ Set.Icc 0 1)
    (hg_int : Integrable g (gaussianReal 0 1)) :
    |∫ z, g z * z ∂(gaussianReal 0 1)| ≤
    gaussianIsoProfile (∫ z, g z ∂(gaussianReal 0 1)) := by
  -- layer cake and Fubini
  rw [fubini_swap_L3 g hg_meas hg_bound hg_int]
  -- triangle inequality and the bound for sets
  have h_tri : |∫ lam in Set.Ioc 0 1, innerIntegral g lam| ≤
      ∫ lam in Set.Ioc 0 1, |innerIntegral g lam| := by
    calc |∫ lam in Set.Ioc 0 1, innerIntegral g lam|
        = ‖∫ lam in Set.Ioc 0 1, innerIntegral g lam‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ lam in Set.Ioc 0 1, ‖innerIntegral g lam‖ := norm_integral_le_integral_norm _
      _ = ∫ lam in Set.Ioc 0 1, |innerIntegral g lam| := by simp only [Real.norm_eq_abs]
  have h_lsm_bound : ∀ lam ∈ Set.Ioc 0 1, levelSetMeasure g lam ∈ Set.Icc 0 1 := fun lam _ =>
    levelSetMeasure_mem_Icc g lam
  have h_lsm_int : IntegrableOn (levelSetMeasure g) (Set.Ioc 0 1) :=
    levelSetMeasure_integrableOn g
  have h_Ilsm_int : IntegrableOn (gaussianIsoProfile ∘ levelSetMeasure g) (Set.Ioc 0 1) :=
    gaussianIsoProfile_levelSetMeasure_integrableOn g
  have h_avg_mem : (∫ lam in Set.Ioc 0 1, levelSetMeasure g lam) ∈ Set.Icc 0 1 := by
    rw [← mean_eq_integral_levelSetMeasure g hg_bound hg_int]
    constructor
    · exact integral_nonneg (fun z => (hg_bound z).1)
    · calc ∫ z, g z ∂(gaussianReal 0 1)
          ≤ ∫ z, (1 : ℝ) ∂(gaussianReal 0 1) := by
            apply integral_mono hg_int (integrable_const 1) (fun z => (hg_bound z).2)
        _ = 1 := by rw [integral_const]; simp
  calc |∫ lam in Set.Ioc 0 1, innerIntegral g lam|
      ≤ ∫ lam in Set.Ioc 0 1, |innerIntegral g lam| := h_tri
    _ ≤ ∫ lam in Set.Ioc 0 1, gaussianIsoProfile (levelSetMeasure g lam) := by
        apply MeasureTheory.setIntegral_mono_on
        · exact (innerIntegral_integrableOn g hg_meas).norm
        · exact h_Ilsm_int
        · exact measurableSet_Ioc
        · intro lam _
          calc |innerIntegral g lam|
              ≤ gaussianIsoProfile ((gaussianReal 0 1).real {z | lam < g z}) :=
                  abs_innerIntegral_le_gaussianIsoProfile g hg_meas lam
            _ = gaussianIsoProfile (levelSetMeasure g lam) := by rfl
    -- Jensen for the concave I
    _ ≤ gaussianIsoProfile (∫ lam in Set.Ioc 0 1, levelSetMeasure g lam) := by
        exact jensen_gaussianIsoProfile (levelSetMeasure g) h_lsm_bound h_lsm_int h_Ilsm_int
    -- layer cake for the mean
    _ = gaussianIsoProfile (∫ z, g z ∂(gaussianReal 0 1)) := by
        rw [← mean_eq_integral_levelSetMeasure g hg_bound hg_int]

/-! ## The contraction parameter

`ou_rho` is the Ornstein–Uhlenbeck contraction parameter `ouRho t = e^{-t}` under the name used
in `HalfspaceFirstMoment`.
-/

section L4_Helpers

variable {n : ℕ}


/-- The contraction parameter ρ = e^{-t}. -/
abbrev ou_rho := ouRho

end L4_Helpers

end HalfspaceFirstMoment

end

end Gaussian.RobustBorell
