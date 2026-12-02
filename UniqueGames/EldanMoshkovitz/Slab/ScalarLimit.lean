import UniqueGames.EldanMoshkovitz.Slab.Equator
import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The scalar limit in the one-slab argument

The last analytic step of the one-slab argument in Proposition 6.2.2 of Eldan–Moshkovitz,
*Reduction From Non-Unique Games To Boolean Unique Games*, is a normalized integral over a
shrinking symmetric interval.  This file proves that for continuous `φ`,
`ε⁻¹ ∫_{-ε}^{ε} φ → 2 φ(0)` as `ε → 0⁺`: after scaling the interval to `[-1, 1]`, dominated
convergence applies to the continuous integrand.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators Interval Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Set Filter

noncomputable section

/-- For continuous `φ`, `ε⁻¹ ∫_{-ε}^{ε} φ → 2 φ(0)` as `ε → 0⁺`. -/
theorem tendsto_symmetric_slab_integral_of_continuous
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun ε : ℝ => (1 / ε) * ∫ t in -ε..ε, φ t)
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 (2 * φ 0)) := by
  have hlim_integral :
      Tendsto (fun ε : ℝ => ∫ x in (-1 : ℝ)..1, φ (x * ε))
        (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
        (𝓝 (∫ x in (-1 : ℝ)..1, φ 0)) := by
    simp_rw [intervalIntegral.integral_of_le (a := (-1 : ℝ)) (b := 1) (by norm_num)]
    apply tendsto_integral_filter_of_norm_le_const
    · filter_upwards [] with ε
      exact (hφ.measurable.comp (measurable_id.mul measurable_const)).aestronglyMeasurable
    · rcases isCompact_Icc.bddAbove_image hφ.norm.continuousOn with ⟨C, hC⟩
      refine ⟨C, ?_⟩
      have hev : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) := by
        refine mem_nhdsWithin.2 ⟨Set.Iio 1, isOpen_Iio, ?_, ?_⟩
        · exact mem_Iio.2 one_pos
        · intro ε hε
          exact ⟨hε.2, hε.1⟩
      filter_upwards [hev] with ε hε
      apply (ae_restrict_iff' measurableSet_Ioc).2
      filter_upwards [] with x hx
      have hx' : x * ε ∈ Set.Icc (-2 : ℝ) 2 := by
        constructor <;> nlinarith [hx.1, hx.2, hε.1, hε.2]
      exact hC (mem_image_of_mem (fun y : ℝ => ‖φ y‖) hx')
    · filter_upwards [] with x
      have hε : Tendsto (fun ε : ℝ => ε)
          (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hxe : Tendsto (fun ε : ℝ => x * ε)
          (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 (x * 0)) :=
        (tendsto_const_nhds (x := x)).mul hε
      simpa [Function.comp_def] using hφ.continuousAt.tendsto.comp hxe
  have hconst : (∫ x in (-1 : ℝ)..1, φ 0) = 2 * φ 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_const]
    norm_num [smul_eq_mul]
  have hlim_rhs :
      Tendsto (fun ε : ℝ => ∫ x in (-1 : ℝ)..1, φ (x * ε))
        (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 (2 * φ 0)) := by
    rw [hconst] at hlim_integral
    exact hlim_integral
  apply hlim_rhs.congr'
  have hev : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) := by
    refine mem_nhdsWithin.2 ⟨Set.Iio 1, isOpen_Iio, ?_, ?_⟩
    · exact mem_Iio.2 one_pos
    · intro ε hε
      exact ⟨hε.2, hε.1⟩
  filter_upwards [hev] with ε hε
  have hε0 : ε ≠ 0 := ne_of_gt hε.1
  have hcomp := intervalIntegral.integral_comp_mul_right φ hε0
    (a := (-1 : ℝ)) (b := 1) (c := ε)
  have hcomp' :
      ∫ x in (-1 : ℝ)..1, φ (x * ε) =
        (1 / ε) * ∫ t in -ε..ε, φ t := by
    simpa [smul_eq_mul, div_eq_mul_inv] using hcomp
  exact hcomp'

end
end UniqueGames.EldanMoshkovitz
