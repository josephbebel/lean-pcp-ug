import Gaussian.RobustBorell.Function.Model
import Gaussian.NoiseStability.BorellDefs
import Gaussian.RobustBorell.Base.HalfspaceIndicatorFacts
import Gaussian.Borell.Crossing
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Half-space indicators in the closed Borell family

This module proves that indicators of half-spaces through the origin, `1{⟪a, x⟫ ≥ 0}` with
`a ≠ 0`, belong to `IsBorellTexModel`, the Gaussian `L¹`-closure of the models `Φ(⟪a, x⟫)`.
It is separate from `Gaussian.RobustBorell.Function.Model`, so that the definition of the model
family does not import the half-space approximation argument.
-/

namespace Gaussian.RobustBorell

namespace OneFunc
open ForMathlib

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

/-- Indicators of half-spaces through the origin belong to `IsBorellTexModel`: they are
Gaussian `L¹` limits of the models `Φ(⟪a, x⟫)`. -/
lemma isBorellTexModel_gaussianHalfspaceIndicator_zero
    {n : ℕ} (a : Fin n → ℝ) (ha : a ≠ 0) :
    IsBorellTexModel n (gaussianHalfspaceIndicator' n a 0) := by
  let μ : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let H : Set (Fin n → ℝ) := {x | ∑ i : Fin n, a i * x i = 0}
  have hH0 : gaussianMeasure' n H = 0 := by
    simpa [H, gaussianMeasure] using hyperplane_gaussianMeasure_zero (n := n) a 0 ha
  have hH0_enn : μ H = 0 := by
    have hne : μ H ≠ ⊤ := MeasureTheory.measure_ne_top _ _
    have : (μ H).toReal = 0 := by
      simpa [μ, gaussianMeasure', gaussianPi, H] using hH0
    rcases (ENNReal.toReal_eq_zero_iff (μ H)).1 this with h0 | htop
    · exact h0
    · exact False.elim (hne htop)
  have hH_ae : ∀ᵐ x : Fin n → ℝ ∂μ, x ∉ H := by
    exact (MeasureTheory.ae_iff).2 (by simpa [H] using hH0_enn)
  intro τ hτ
  let F : ℕ → (Fin n → ℝ) → ℝ := fun k x =>
    |gaussianHalfspaceIndicator' n a 0 x - cdfAffine (n := n) (((k : ℝ) + 1) • a) 0 x|
  have hF_meas : ∀ k, MeasureTheory.AEStronglyMeasurable (F k) μ := by
    intro k
    have hcdf : Measurable (cdfAffine (n := n) (((k : ℝ) + 1) • a) 0) := by
      have hterm : ∀ i : Fin n, Measurable fun x : Fin n → ℝ => (((k : ℝ) + 1) • a) i * x i :=
        fun i => measurable_const.mul (measurable_pi_apply i)
      have hsum : Measurable fun x : Fin n → ℝ => ∑ i : Fin n, (((k : ℝ) + 1) • a) i * x i := by
        classical
        refine Finset.measurable_sum _ fun i _ => hterm i
      exact stdNormalCDF_continuous.measurable.comp (hsum.sub measurable_const)
    have hnorm :=
      (measurable_gaussianHalfspaceIndicator' (n := n) (a := a) (b := 0)).sub hcdf
    simpa only [F, Pi.sub_apply, Real.norm_eq_abs] using
      (hnorm.norm.aestronglyMeasurable)
  have hbound_int : MeasureTheory.Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) μ := by
    exact MeasureTheory.integrable_const (1 : ℝ)
  have hbound : ∀ k, ∀ᵐ x ∂μ, ‖F k x‖ ≤ (1 : ℝ) := by
    intro k
    exact Filter.Eventually.of_forall fun x => by
      have hind := range01_gaussianHalfspaceIndicator' (n := n) (a := a) (b := 0) x
      have hcdf : 0 ≤ cdfAffine (n := n) (((k : ℝ) + 1) • a) 0 x ∧
          cdfAffine (n := n) (((k : ℝ) + 1) • a) 0 x ≤ 1 := by
        exact ⟨stdNormalCDF_nonneg _, stdNormalCDF_le_one _⟩
      simpa [F, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] using
        abs_sub_le_one_of_zero_le_le_one hind.1 hind.2 hcdf.1 hcdf.2
  have hlim : ∀ᵐ x ∂μ, Filter.Tendsto (fun k => F k x) Filter.atTop (nhds (0 : ℝ)) := by
    filter_upwards [hH_ae] with x hx
    let s : ℝ := ∑ i : Fin n, a i * x i
    have hs_ne : s ≠ 0 := by
      intro hs
      exact hx (by simpa [H, s] using hs)
    have hnat : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1)) Filter.atTop Filter.atTop := by
      exact Filter.atTop.tendsto_atTop_add_const_right (1 : ℝ) tendsto_natCast_atTop_atTop
    have hsum_scaled :
        ∀ k : ℕ,
          (∑ i : Fin n, ((((k : ℝ) + 1) • a) i) * x i) = (((k : ℝ) + 1) * s) := by
      intro k
      simp [s, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    rcases lt_or_gt_of_ne hs_ne with hs | hs
    · have hmul :
          Filter.Tendsto (fun k : ℕ => (((k : ℝ) + 1) * s)) Filter.atTop Filter.atBot := by
        exact hnat.atTop_mul_const_of_neg hs
      have hcdf :
          Filter.Tendsto (fun k : ℕ => cdfAffine (n := n) (((k : ℝ) + 1) • a) 0 x)
            Filter.atTop (nhds 0) := by
        have hcdf' : Filter.Tendsto (fun k : ℕ => stdNormalCDF (((k : ℝ) + 1) * s))
            Filter.atTop (nhds 0) := by
          exact stdNormalCDF_tendsto_atBot.comp hmul
        have hfun :
            (fun k : ℕ => cdfAffine (n := n) (((k : ℝ) + 1) • a) 0 x) =
              fun k : ℕ => stdNormalCDF (((k : ℝ) + 1) * s) := by
          funext k
          rw [cdfAffine, hsum_scaled k]
          simp
        rw [hfun]
        exact hcdf'
      have hs' : ∑ i : Fin n, a i * x i < 0 := by
        simpa [s] using hs
      have hhalf : gaussianHalfspaceIndicator' n a 0 x = 0 := by
        simp [gaussianHalfspaceIndicator', hs'.not_ge]
      have hF_eq :
          (fun k : ℕ => F k x) =
            fun k : ℕ => |cdfAffine (n := n) (((k : ℝ) + 1) • a) 0 x| := by
        funext k
        simp [F, hhalf]
      rw [hF_eq]
      have habs :
          Filter.Tendsto (fun k : ℕ => |cdfAffine (n := n) (((k : ℝ) + 1) • a) 0 x|)
            Filter.atTop (nhds |(0 : ℝ)|) := by
        exact continuous_abs.continuousAt.tendsto.comp hcdf
      simpa using habs
    · have hmul :
          Filter.Tendsto (fun k : ℕ => (((k : ℝ) + 1) * s)) Filter.atTop Filter.atTop := by
        exact hnat.atTop_mul_const hs
      have hcdf :
          Filter.Tendsto (fun k : ℕ => cdfAffine (n := n) (((k : ℝ) + 1) • a) 0 x)
            Filter.atTop (nhds 1) := by
        have hcdf' : Filter.Tendsto (fun k : ℕ => stdNormalCDF (((k : ℝ) + 1) * s))
            Filter.atTop (nhds 1) := by
          exact stdNormalCDF_tendsto_atTop.comp hmul
        have hfun :
            (fun k : ℕ => cdfAffine (n := n) (((k : ℝ) + 1) • a) 0 x) =
              fun k : ℕ => stdNormalCDF (((k : ℝ) + 1) * s) := by
          funext k
          rw [cdfAffine, hsum_scaled k]
          simp
        rw [hfun]
        exact hcdf'
      have hs' : 0 ≤ ∑ i : Fin n, a i * x i := by
        have hs'' : 0 < ∑ i : Fin n, a i * x i := by
          simpa [s] using hs
        linarith
      have hhalf : gaussianHalfspaceIndicator' n a 0 x = 1 := by
        simp [gaussianHalfspaceIndicator', hs']
      have hsub :
          Filter.Tendsto (fun k : ℕ => 1 - cdfAffine (n := n) (((k : ℝ) + 1) • a) 0 x)
            Filter.atTop (nhds 0) := by
        have hconst : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) :=
          tendsto_const_nhds
        simpa using hconst.sub hcdf
      have hF_eq :
          (fun k : ℕ => F k x) =
            fun k : ℕ => |1 - cdfAffine (n := n) (((k : ℝ) + 1) • a) 0 x| := by
        funext k
        simp [F, hhalf]
      rw [hF_eq]
      have habs :
          Filter.Tendsto (fun k : ℕ => |1 - cdfAffine (n := n) (((k : ℝ) + 1) • a) 0 x|)
            Filter.atTop (nhds |(0 : ℝ)|) := by
        exact continuous_abs.continuousAt.tendsto.comp hsub
      simpa using habs
  have htend :
      Filter.Tendsto (fun k : ℕ => ∫ x, F k x ∂μ) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ : Fin n → ℝ => (1 : ℝ)) hF_meas hbound_int hbound hlim
  have hEvent :
      ∀ᶠ k : ℕ in Filter.atTop, ∫ x, F k x ∂μ < τ := by
    exact htend (Iio_mem_nhds hτ)
  rcases Filter.Eventually.exists hEvent with ⟨k, hk⟩
  refine ⟨(((k : ℝ) + 1) • a), ?_⟩
  simpa [gaussianL1Distance', μ, F] using le_of_lt hk

end

end OneFunc

end Gaussian.RobustBorell
