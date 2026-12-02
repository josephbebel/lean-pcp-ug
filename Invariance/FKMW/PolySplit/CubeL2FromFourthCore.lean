import Invariance.FKMW.PolySplit.ThirdMomentBridge

/-!
# Third moments of `polySplitB` from second and fourth moments at `p = 1/2`

This file proves the `3 = 1 + 2` Hölder split `(∫ |u|³)² ≤ (∫ |u|²) (∫ |u|⁴)` on a probability
space, and applies it in the Lindeberg replacement argument of the cube→Gaussian invariance
principle. A *stage* `s` there is the hybrid vector `replaceOn X Y s` whose coordinates in `s` are
Gaussian and whose other coordinates are standardized `p`-biased bits; `polySplitB q k` is the
coefficient of `x_k` in the multilinear polynomial `q`. At `p = 1/2`, an `L²` identity and an `L⁴`
bound for `polySplitB` at every stage, both in terms of `cubeL2Sq (harmonicBoolDeriv f k)`, give
the stage third-moment bound `√(9^d · cubeL2Sq(…)³)`
(`stage_cubeL2_bound_half_lowDegree_of_stageL2_and_stageL4`). The `L²` identity assumed there
omits the factor `1/4` that the true stage second moment carries; see that lemma's docstring.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

namespace CubeGaussian
open Boolean Slice

variable {α : Type*} [MeasurableSpace α]

/-- The Cauchy–Schwarz inequality in integral form:
`∫ |f||g| ≤ √(∫ f²) * √(∫ g²)`. -/
lemma integral_abs_mul_le_sqrt_mul_sqrt_local''
    (μ : MeasureTheory.Measure α)
    (f g : α → ℝ)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f μ)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g μ)
    (hf_sq_int : MeasureTheory.Integrable (fun ω => (f ω)^2) μ)
    (hg_sq_int : MeasureTheory.Integrable (fun ω => (g ω)^2) μ) :
    ∫ ω, |f ω| * |g ω| ∂μ ≤
      Real.sqrt (∫ ω, (f ω)^2 ∂μ) * Real.sqrt (∫ ω, (g ω)^2 ∂μ) := by
  have hsq_f : ∀ ω, |f ω|^2 = (f ω)^2 := fun ω => sq_abs (f ω)
  have hsq_g : ∀ ω, |g ω|^2 = (g ω)^2 := fun ω => sq_abs (g ω)
  have hf_memLp : MeasureTheory.MemLp f 2 μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq hf_meas).mpr hf_sq_int
  have hg_memLp : MeasureTheory.MemLp g 2 μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq hg_meas).mpr hg_sq_int
  have hf_abs_meas : MeasureTheory.AEStronglyMeasurable (fun ω => |f ω|) μ :=
    hf_meas.norm
  have hg_abs_meas : MeasureTheory.AEStronglyMeasurable (fun ω => |g ω|) μ :=
    hg_meas.norm
  have hf_abs_memLp : MeasureTheory.MemLp (fun ω => |f ω|) 2 μ := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq hf_abs_meas]
    convert hf_sq_int using 1
    funext ω
    exact hsq_f ω
  have hg_abs_memLp : MeasureTheory.MemLp (fun ω => |g ω|) 2 μ := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq hg_abs_meas]
    convert hg_sq_int using 1
    funext ω
    exact hsq_g ω
  have hf_nonneg : 0 ≤ᵐ[μ] (fun ω => |f ω|) := by
    filter_upwards with ω
    exact abs_nonneg _
  have hg_nonneg : 0 ≤ᵐ[μ] (fun ω => |g ω|) := by
    filter_upwards with ω
    exact abs_nonneg _
  have h_two_eq : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
  rw [h_two_eq] at hf_abs_memLp hg_abs_memLp
  have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    hf_nonneg hg_nonneg hf_abs_memLp hg_abs_memLp
  calc ∫ ω, |f ω| * |g ω| ∂μ
      ≤ (∫ ω, |f ω|^2 ∂μ)^(1/2 : ℝ) * (∫ ω, |g ω|^2 ∂μ)^(1/2 : ℝ) := h
    _ = (∫ ω, (f ω)^2 ∂μ)^(1/2 : ℝ) * (∫ ω, (g ω)^2 ∂μ)^(1/2 : ℝ) := by
        congr 1 <;> congr 1 <;> exact MeasureTheory.integral_congr_ae
          (Filter.Eventually.of_forall (by simp [sq_abs]))
    _ = Real.sqrt (∫ ω, (f ω)^2 ∂μ) * Real.sqrt (∫ ω, (g ω)^2 ∂μ) := by
        simp only [Real.sqrt_eq_rpow, one_div]

/-- Hölder's inequality in the `3 = 1 + 2` split on a probability space:
`(∫ |u|³)² ≤ (∫ |u|²) * (∫ |u|⁴)`, for measurable `u` with `|u|²` and `|u|⁴` integrable. -/
lemma integral_abs_pow_three_sq_le_mul_integral_abs_pow_two_integral_abs_pow_four
    (μ : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure μ]
    (u : α → ℝ)
    (hu_meas : Measurable u)
    (hu_abs2_int : MeasureTheory.Integrable (fun ω => |u ω| ^ (2 : ℕ)) μ)
    (hu_abs4_int : MeasureTheory.Integrable (fun ω => |u ω| ^ (4 : ℕ)) μ) :
    ((∫ ω, |u ω| ^ (3 : ℕ) ∂μ) ^ (2 : ℕ))
      ≤
      (∫ ω, |u ω| ^ (2 : ℕ) ∂μ) * (∫ ω, |u ω| ^ (4 : ℕ) ∂μ) := by
  have hu_abs_sq_int : MeasureTheory.Integrable (fun ω => (|u ω|) ^ (2 : ℕ)) μ := by
    simpa using hu_abs2_int
  have hu_abs2_sq_int : MeasureTheory.Integrable (fun ω => (|u ω| ^ (2 : ℕ)) ^ (2 : ℕ)) μ := by
    convert hu_abs4_int using 1 with ω
    ring_nf
  have hcs :=
    integral_abs_mul_le_sqrt_mul_sqrt_local
      (μ := μ)
      (f := fun ω => |u ω|)
      (g := fun ω => |u ω| ^ (2 : ℕ))
      ((hu_meas.abs).aestronglyMeasurable)
      (((hu_meas.abs).pow_const 2).aestronglyMeasurable)
      hu_abs_sq_int
      hu_abs2_sq_int
  have hleft_eq :
      (∫ ω, |u ω| * (u ω) ^ (2 : ℕ) ∂μ) = (∫ ω, |u ω| ^ (3 : ℕ) ∂μ) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with ω
    have hsq : (u ω) ^ (2 : ℕ) = |u ω| ^ (2 : ℕ) := by
      simp [pow_two]
    rw [hsq]
    ring
  have hI2_eq :
      (∫ ω, (u ω) ^ (2 : ℕ) ∂μ) = (∫ ω, |u ω| ^ (2 : ℕ) ∂μ) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with ω
    simp [pow_two]
  have hI4_eq :
      (∫ ω, ((u ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂μ) = (∫ ω, |u ω| ^ (4 : ℕ) ∂μ) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with ω
    have hsq : (u ω) ^ (2 : ℕ) = |u ω| ^ (2 : ℕ) := by
      simp [pow_two]
    rw [hsq]
    ring
  have hI2_nonneg : 0 ≤ (∫ ω, |u ω| ^ (2 : ℕ) ∂μ) := by
    refine MeasureTheory.integral_nonneg ?_
    intro ω
    positivity
  have hI4_nonneg : 0 ≤ (∫ ω, |u ω| ^ (4 : ℕ) ∂μ) := by
    refine MeasureTheory.integral_nonneg ?_
    intro ω
    positivity
  have hI3_nonneg : 0 ≤ (∫ ω, |u ω| ^ (3 : ℕ) ∂μ) := by
    refine MeasureTheory.integral_nonneg ?_
    intro ω
    positivity
  have hcs' :
      (∫ ω, |u ω| ^ (3 : ℕ) ∂μ)
        ≤
      Real.sqrt (∫ ω, |u ω| ^ (2 : ℕ) ∂μ) *
        Real.sqrt (∫ ω, |u ω| ^ (4 : ℕ) ∂μ) := by
    have hcs_base :
        (∫ ω, |u ω| * (u ω) ^ (2 : ℕ) ∂μ)
          ≤
        Real.sqrt (∫ ω, (u ω) ^ (2 : ℕ) ∂μ) *
          Real.sqrt (∫ ω, ((u ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂μ) := by
      simpa using hcs
    calc
      (∫ ω, |u ω| ^ (3 : ℕ) ∂μ)
          = (∫ ω, |u ω| * (u ω) ^ (2 : ℕ) ∂μ) := by rw [hleft_eq]
      _ ≤
        Real.sqrt (∫ ω, (u ω) ^ (2 : ℕ) ∂μ) *
          Real.sqrt (∫ ω, ((u ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂μ) := hcs_base
      _ =
        Real.sqrt (∫ ω, |u ω| ^ (2 : ℕ) ∂μ) *
          Real.sqrt (∫ ω, ((u ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂μ) := by rw [hI2_eq]
      _ =
        Real.sqrt (∫ ω, |u ω| ^ (2 : ℕ) ∂μ) *
          Real.sqrt (∫ ω, |u ω| ^ (4 : ℕ) ∂μ) := by rw [hI4_eq]
  have hpow :
      ((∫ ω, |u ω| ^ (3 : ℕ) ∂μ) ^ (2 : ℕ))
        ≤
      (Real.sqrt (∫ ω, |u ω| ^ (2 : ℕ) ∂μ) *
        Real.sqrt (∫ ω, |u ω| ^ (4 : ℕ) ∂μ)) ^ (2 : ℕ) := by
    exact pow_le_pow_left₀ hI3_nonneg hcs' 2
  have hsqrt :
      (Real.sqrt (∫ ω, |u ω| ^ (2 : ℕ) ∂μ) *
          Real.sqrt (∫ ω, |u ω| ^ (4 : ℕ) ∂μ)) ^ (2 : ℕ)
        =
      (∫ ω, |u ω| ^ (2 : ℕ) ∂μ) * (∫ ω, |u ω| ^ (4 : ℕ) ∂μ) := by
    calc
      (Real.sqrt (∫ ω, |u ω| ^ (2 : ℕ) ∂μ) *
          Real.sqrt (∫ ω, |u ω| ^ (4 : ℕ) ∂μ)) ^ (2 : ℕ)
          =
        (Real.sqrt (∫ ω, |u ω| ^ (2 : ℕ) ∂μ)) ^ (2 : ℕ) *
          (Real.sqrt (∫ ω, |u ω| ^ (4 : ℕ) ∂μ)) ^ (2 : ℕ) := by
            ring
      _ =
        (∫ ω, |u ω| ^ (2 : ℕ) ∂μ) * (∫ ω, |u ω| ^ (4 : ℕ) ∂μ) := by
          have hsq2 :
              (Real.sqrt (∫ ω, |u ω| ^ (2 : ℕ) ∂μ)) ^ (2 : ℕ)
                = (∫ ω, |u ω| ^ (2 : ℕ) ∂μ) := by
            simpa [pow_two] using (Real.sq_sqrt hI2_nonneg)
          have hsq4 :
              (Real.sqrt (∫ ω, |u ω| ^ (4 : ℕ) ∂μ)) ^ (2 : ℕ)
                = (∫ ω, |u ω| ^ (4 : ℕ) ∂μ) := by
            simpa [pow_two] using (Real.sq_sqrt hI4_nonneg)
          rw [hsq2, hsq4]
  calc
    ((∫ ω, |u ω| ^ (3 : ℕ) ∂μ) ^ (2 : ℕ))
        ≤
      (Real.sqrt (∫ ω, |u ω| ^ (2 : ℕ) ∂μ) *
        Real.sqrt (∫ ω, |u ω| ^ (4 : ℕ) ∂μ)) ^ (2 : ℕ) := hpow
    _ = (∫ ω, |u ω| ^ (2 : ℕ) ∂μ) * (∫ ω, |u ω| ^ (4 : ℕ) ∂μ) := hsqrt

variable {n r : ℕ}

/-- At `p = 1/2`: if at every stage `s` with `k ∉ s` the `polySplitB` term `B` satisfies
`∫ |B|² = cubeL2Sq (harmonicBoolDeriv f k)` and `∫ |B|⁴ ≤ 9^d · cubeL2Sq(…)²` (and is measurable
with `|B|²`, `|B|⁴` integrable), then the stage third moment satisfies
`polySplitBStageThirdMoment f (1/2) k s ≤ √(9^d · cubeL2Sq (harmonicBoolDeriv f k)³)`.

The stage second moment is in fact `(1/4) · cubeL2Sq (harmonicBoolDeriv f k)`
(`integral_polySplitB_abs_pow_two_replaceOn_half_eq_quarter_cubeL2_harmonicBoolDeriv`), so the
`L²` hypothesis `h_stage_sq` holds only when every `harmonicBoolDeriv f k` vanishes. -/
lemma stage_cubeL2_bound_half_lowDegree_of_stageL2_and_stageL4
    (f : Slice n r → ℝ) (d : ℕ)
    (h_stage_sq :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        (∫ ω : Ω n,
          |Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (2 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ)))
          =
        cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k))
    (h_stage_fourth :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        (∫ ω : Ω n,
          |Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (4 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        ((9 : ℝ) ^ d) *
          (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ))
    (h_stage_meas :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        Measurable (fun ω : Ω n =>
          Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)))
    (h_stage_abs2_int :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        MeasureTheory.Integrable (fun ω : Ω n =>
          |Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (2 : ℕ))
          (μΩ (n := n) (1 / 2 : ℝ)))
    (h_stage_abs4_int :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        MeasureTheory.Integrable (fun ω : Ω n =>
          |Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (4 : ℕ))
          (μΩ (n := n) (1 / 2 : ℝ))) :
    ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
      polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
        ≤
      Real.sqrt (((9 : ℝ) ^ d) *
          (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (3 : ℕ)) := by
  intro k s hk
  have : MeasureTheory.IsProbabilityMeasure (μΩ (n := n) (1 / 2 : ℝ)) :=
    μ_isProbabilityMeasure (n := n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  let B : Ω n → ℝ := fun ω =>
    Lindeberg.polySplitB
      (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
        (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
      (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)
  have h23_sq :
      ((∫ ω : Ω n, |B ω| ^ (3 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) ^ (2 : ℕ))
        ≤
      (∫ ω : Ω n, |B ω| ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) *
        (∫ ω : Ω n, |B ω| ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
    exact integral_abs_pow_three_sq_le_mul_integral_abs_pow_two_integral_abs_pow_four
      (μ := μΩ (n := n) (1 / 2 : ℝ))
      (u := B)
      (h_stage_meas k s hk) (h_stage_abs2_int k s hk) (h_stage_abs4_int k s hk)
  have hI4 :
      (∫ ω : Ω n, |B ω| ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
        ≤
      ((9 : ℝ) ^ d) *
        (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ) := by
    simpa [B] using h_stage_fourth k s hk
  have hI2 :
      (∫ ω : Ω n, |B ω| ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
        =
      cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k) := by
    simpa [B] using h_stage_sq k s hk
  have hsq :
      ((∫ ω : Ω n, |B ω| ^ (3 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) ^ (2 : ℕ))
        ≤
      ((9 : ℝ) ^ d) *
        (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (3 : ℕ) := by
    calc
      ((∫ ω : Ω n, |B ω| ^ (3 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) ^ (2 : ℕ))
          ≤
        (∫ ω : Ω n, |B ω| ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) *
          (∫ ω : Ω n, |B ω| ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := h23_sq
      _ ≤
        (∫ ω : Ω n, |B ω| ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) *
          (((9 : ℝ) ^ d) *
            (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ)) := by
            exact mul_le_mul_of_nonneg_left hI4 (by
              refine MeasureTheory.integral_nonneg ?_
              intro ω
              positivity)
      _ =
        ((9 : ℝ) ^ d) *
          (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (3 : ℕ) := by
            rw [hI2]
            ring
  have hnonneg :
      0 ≤ (∫ ω : Ω n, |B ω| ^ (3 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
    refine MeasureTheory.integral_nonneg ?_
    intro ω
    positivity
  have hroot :
      (∫ ω : Ω n, |B ω| ^ (3 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
        ≤
      Real.sqrt (((9 : ℝ) ^ d) *
        (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (3 : ℕ)) := by
    exact Real.le_sqrt_of_sq_le (by simpa [pow_two] using hsq)
  simpa [polySplitBStageThirdMoment, B] using hroot

end CubeGaussian

end Invariance.FKMW
