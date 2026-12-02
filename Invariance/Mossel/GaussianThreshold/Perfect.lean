import Invariance.Mossel.GaussianThreshold.Defs
import Gaussian.Bivariate.Properties

/-!
# Gaussian threshold formulas at perfect correlation

This file evaluates the two-function Gaussian thresholds of Mossel, *Gaussian bounds for noise
correlation of functions*, at `ρ = 1`. Under `bivariateGaussian 1` the two coordinates are equal
almost surely, so for means `μ, ν ∈ [0, 1]` the upper threshold `stabThrMax₂ 1 μ ν` is `min μ ν`
and the lower threshold `stabThrMin₂ 1 μ ν` is the Fréchet lower bound `max 0 (μ + ν - 1)`.
-/

namespace Invariance.Mossel
open Gaussian

open Real MeasureTheory ProbabilityTheory

noncomputable section

/-- Under perfect correlation, a lower-left rectangle has standard Gaussian mass at `min a b`. -/
lemma bivariateGaussian_one_real_Iic_prod_Iic (a b : ℝ) :
    (bivariateGaussian (1 : ℝ)).real (Set.Iic a ×ˢ Set.Iic b) =
      stdNormalCDF (min a b) := by
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have hmeas : Measurable (gaussianCoupling (1 : ℝ)) :=
    (gaussianCoupling (1 : ℝ)).continuous.measurable
  have hset : MeasurableSet (Set.Iic a ×ˢ Set.Iic b) :=
    measurableSet_Iic.prod measurableSet_Iic
  have hpre :
      gaussianCoupling (1 : ℝ) ⁻¹' (Set.Iic a ×ˢ Set.Iic b) =
        Prod.fst ⁻¹' Set.Iic (min a b) := by
    ext z
    rcases z with ⟨z₁, z₂⟩
    simp [gaussianCoupling]
  calc
    (bivariateGaussian (1 : ℝ)).real (Set.Iic a ×ˢ Set.Iic b)
        = ((γ.prod γ).map (gaussianCoupling (1 : ℝ))).real
            (Set.Iic a ×ˢ Set.Iic b) := by
            rfl
    _ = (γ.prod γ).real (Prod.fst ⁻¹' Set.Iic (min a b)) := by
          rw [Measure.real, Measure.real]
          rw [Measure.map_apply hmeas hset, hpre]
    _ = γ.real (Set.Iic (min a b)) := by
          rw [Measure.real, Measure.real]
          rw [← Measure.fst_apply measurableSet_Iic]
          simp [γ]
    _ = stdNormalCDF (min a b) := by
          simp [stdNormalCDF, γ, ProbabilityTheory.cdf_eq_real]

/-- `Φ(min a b) = min (Φ a) (Φ b)` for the standard normal CDF. -/
lemma stdNormalCDF_min (a b : ℝ) :
    stdNormalCDF (min a b) = min (stdNormalCDF a) (stdNormalCDF b) := by
  by_cases hab : a ≤ b
  · have hcdf : stdNormalCDF a ≤ stdNormalCDF b :=
      stdNormalCDF_strictMono.monotone hab
    simp [min_eq_left hab, min_eq_left hcdf]
  · have hba : b ≤ a := le_of_not_ge hab
    have hcdf : stdNormalCDF b ≤ stdNormalCDF a :=
      stdNormalCDF_strictMono.monotone hba
    simp [min_eq_right hba, min_eq_right hcdf]

/-- At perfect correlation, `J_1(μ,ν)` is `min μ ν` on the unit square. -/
theorem borellJ_one_eq_min
    (μ ν : ℝ) (hμ : 0 ≤ μ ∧ μ ≤ 1) (hν : 0 ≤ ν ∧ ν ≤ 1) :
    borellJ μ ν 1 = min μ ν := by
  by_cases hμ0 : μ ≤ 0
  · have hμeq : μ = 0 := le_antisymm hμ0 hμ.1
    simp [borellJ, hμeq, hν.1]
  · have hμpos : 0 < μ := lt_of_not_ge hμ0
    by_cases hν0 : ν ≤ 0
    · have hνeq : ν = 0 := le_antisymm hν0 hν.1
      simp [borellJ, hνeq, hμpos.le]
    · have hνpos : 0 < ν := lt_of_not_ge hν0
      by_cases hμ1 : μ ≥ 1
      · have hμeq : μ = 1 := le_antisymm hμ.2 hμ1
        by_cases hν1 : ν ≥ 1
        · have hνeq : ν = 1 := le_antisymm hν.2 hν1
          simp [borellJ, hμeq, hνeq]
        · have hlower : ¬ ((1 : ℝ) ≤ 0 ∨ ν ≤ 0) := by
            intro h
            rcases h with h | h
            · norm_num at h
            · linarith
          simp [borellJ, hμeq, hlower, hν1, min_eq_right hν.2]
      · have hμlt : μ < 1 := lt_of_not_ge hμ1
        by_cases hν1 : ν ≥ 1
        · have hνeq : ν = 1 := le_antisymm hν.2 hν1
          have hlower : ¬ (μ ≤ 0 ∨ (1 : ℝ) ≤ 0) := by
            intro h
            rcases h with h | h
            · linarith
            · norm_num at h
          simp [borellJ, hνeq, hlower, hμ1, min_eq_left hμ.2]
        · have hνlt : ν < 1 := lt_of_not_ge hν1
          have hlower : ¬ (μ ≤ 0 ∨ ν ≤ 0) := by
            intro h
            rcases h with h | h <;> linarith
          have hμcdf :
              stdNormalCDF (stdNormalQuantile μ) = μ :=
            stdNormalQuantile_spec μ hμpos hμlt
          have hνcdf :
              stdNormalCDF (stdNormalQuantile ν) = ν :=
            stdNormalQuantile_spec ν hνpos hνlt
          calc
            borellJ μ ν 1
                = (bivariateGaussian (1 : ℝ)).real
                    (Set.Iic (stdNormalQuantile μ) ×ˢ
                      Set.Iic (stdNormalQuantile ν)) := by
                    simp [borellJ, hlower, hμ1, hν1]
            _ = stdNormalCDF (min (stdNormalQuantile μ) (stdNormalQuantile ν)) :=
                    bivariateGaussian_one_real_Iic_prod_Iic
                      (stdNormalQuantile μ) (stdNormalQuantile ν)
            _ = min μ ν := by
                    rw [stdNormalCDF_min, hμcdf, hνcdf]

/-- At perfect correlation, the upper two-function threshold is `min μ ν`. -/
theorem stabThrMax₂_one
    (μ ν : ℝ) (hμ : 0 ≤ μ ∧ μ ≤ 1) (hν : 0 ≤ ν ∧ ν ≤ 1) :
    stabThrMax₂ 1 μ ν = min μ ν := by
  exact borellJ_one_eq_min μ ν hμ hν

/-- `μ - min μ (1 - ν) = max 0 (μ + ν - 1)`, the arithmetic form of the Fréchet lower bound. -/
lemma sub_min_eq_max_zero_add_sub_one
    (μ ν : ℝ) :
    μ - min μ (1 - ν) = max 0 (μ + ν - 1) := by
  by_cases hle : μ ≤ 1 - ν
  · have hsum_nonpos : μ + ν - 1 ≤ 0 := by linarith
    simp [min_eq_left hle, max_eq_left hsum_nonpos]
  · have hle' : 1 - ν ≤ μ := le_of_not_ge hle
    have hsum_nonneg : 0 ≤ μ + ν - 1 := by linarith
    rw [min_eq_right hle', max_eq_right hsum_nonneg]
    ring

/-- At perfect correlation, the lower two-function threshold is the Fréchet lower bound
`max 0 (μ + ν - 1)`. -/
theorem stabThrMin₂_one
    (μ ν : ℝ) (hμ : 0 ≤ μ ∧ μ ≤ 1) (hν : 0 ≤ ν ∧ ν ≤ 1) :
    stabThrMin₂ 1 μ ν = max 0 (μ + ν - 1) := by
  have hνc : 0 ≤ 1 - ν ∧ 1 - ν ≤ 1 := by
    constructor <;> linarith
  rw [stabThrMin₂, borellJ_one_eq_min μ (1 - ν) hμ hνc]
  exact sub_min_eq_max_zero_add_sub_one μ ν

end

end Invariance.Mossel
