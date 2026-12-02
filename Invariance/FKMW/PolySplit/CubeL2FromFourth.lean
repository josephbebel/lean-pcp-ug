import Invariance.FKMW.PolySplit.ThirdMomentBridge
import Gaussian.Measure.CauchySchwarz

/-!
# Third moments of Lindeberg hybrids from second and fourth moments

The Hölder split `3 = 1 + 2`, `(∫ |u|³)² ≤ (∫ |u|²)(∫ |u|⁴)`, proved with the Cauchy–Schwarz
inequality of `Gaussian.Measure.CauchySchwarz`, and its use at `p = 1/2` in the Lindeberg
replacement argument of the invariance principle (Filmus–Kindler–Mossel–Wimmer, *Invariance
principle on the slice*). For coordinate `k` and replacement set `s` (`k ∉ s`), the *stage third
moment* `polySplitBStageThirdMoment f (1/2) k s` is the third absolute moment of the `k`-part
`polySplitB … k` of the scaled harmonic extension, evaluated on the hybrid vector
`replaceOn X Y s`. If its second moment equals `cubeL2Sq (harmonicBoolDeriv f k)` and its fourth
moment is at most `9^d` times the square of that quantity, the third moment is at most
`√(9^d · cubeL2Sq(harmonicBoolDeriv f k)³)`.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

namespace CubeGaussian
open Gaussian Boolean Slice

variable {α : Type*} [MeasurableSpace α]

/-- Hölder (Cauchy–Schwarz) in the `3 = 1 + 2` split, on a probability space:
`(∫ |u|³)² ≤ (∫ |u|²)(∫ |u|⁴)`. -/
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
    integral_abs_mul_le_sqrt_mul_sqrt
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
      simp only [pow_two, abs_mul_abs_self]
    rw [hsq]
    ring
  have hI2_eq :
      (∫ ω, (u ω) ^ (2 : ℕ) ∂μ) = (∫ ω, |u ω| ^ (2 : ℕ) ∂μ) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with ω
    simp only [pow_two, abs_mul_abs_self]
  have hI4_eq :
      (∫ ω, ((u ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂μ) = (∫ ω, |u ω| ^ (4 : ℕ) ∂μ) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with ω
    have hsq : (u ω) ^ (2 : ℕ) = |u ω| ^ (2 : ℕ) := by
      simp only [pow_two, abs_mul_abs_self]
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

/-- At `p = 1/2`, for every coordinate `k` and replacement set `s ∌ k`: if the hybrid `k`-part
`polySplitB … k (replaceOn X Y s)` has second moment `cubeL2Sq (harmonicBoolDeriv f k)` and fourth
moment at most `9^d` times its square (and the measurability and integrability hypotheses hold),
then `polySplitBStageThirdMoment f (1/2) k s ≤ √(9^d · cubeL2Sq(harmonicBoolDeriv f k)³)`. -/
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
