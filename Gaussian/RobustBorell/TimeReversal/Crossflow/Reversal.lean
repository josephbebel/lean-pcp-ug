import Gaussian.RobustBorell.TimeReversal.Crossflow.ConstHalfspace
import Gaussian.RobustBorell.TimeReversal.Crossflow.LowerBound

/-!
# Time reversal in `L¹` for a halfspace

The time-reversal proposition of Mossel–Neeman: if `B` is a halfspace and `A` is measurable,
then `γ(A △ B) ≤ 8 · max δ ((e^{2t} - 1)^{1/4} √δ)`, where
`δ = ‖P_t 1_A - P_t 1_B‖₁`. The proof splits `A △ B` into `A \ B` and `B \ A`, applies the
cross-flow lower bound `crossflow_lower_bound` and inverts it with `crossflow_inversion`.
-/

open Finset

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- Time reversal in `L¹` (Mossel–Neeman): for a measurable `A`, a halfspace `B` and `t > 0`,
`γ(A △ B) ≤ 8 · max δ ((e^{2t} - 1)^{1/4} · √δ)` with `δ = ‖P_t 1_A - P_t 1_B‖₁`. -/
theorem time_reversal_l1_C8
    (A : Set (Fin n → ℝ)) (B : Set (Fin n → ℝ))
    (hA_meas : MeasurableSet A)
    (hB : IsHalfspace B)
    (t : ℝ) (ht : 0 < t) :
    gaussianMeasure' n (symmDiff A B) ≤
    8 * max (l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator A)) (ornsteinUhlenbeck' n t (gaussianIndicator B)))
            ((Real.exp (2*t) - 1)^((1 : ℝ)/4) * (l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator A)) (ornsteinUhlenbeck' n t (gaussianIndicator B))).sqrt) := by

  obtain ⟨a, b, hB_eq⟩ := hB

  let δ := l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator A))
                  (ornsteinUhlenbeck' n t (gaussianIndicator B))

  -- If `a = 0`, then `B` is either `Set.univ` or `∅` and the bound is trivial.
  by_cases ha0 : a = 0
  · have hB0' : B = {x : Fin n → ℝ | (0 : ℝ) ≥ b} := by
      simp [hB_eq, ha0]
    by_cases hb : (0 : ℝ) ≥ b
    · have hB_univ : B = (Set.univ : Set (Fin n → ℝ)) := by
        ext x
        simp [hB0', hb]
      subst hB_univ
      simpa [δ] using time_reversal_l1_C8_univ (n := n) A hA_meas t ht
    · have hB_empty : B = (∅ : Set (Fin n → ℝ)) := by
        ext x
        simp [hB0', hb]
      subst hB_empty
      simpa [δ] using time_reversal_l1_C8_empty (n := n) A hA_meas t ht

  -- `γ(A △ B) = γ(A ∖ B) + γ(B ∖ A)`.
  have hB_meas : MeasurableSet B := by
    rw [hB_eq]
    apply measurableSet_le measurable_const
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have h_symm_decomp : gaussianMeasure' n (symmDiff A B) =
      gaussianMeasure' n (A \ B) + gaussianMeasure' n (B \ A) :=
    symmDiff_measure_eq_sum A B hA_meas hB_meas

  -- `δ = ‖P_t 1_{A∖B} - P_t 1_{B∖A}‖₁` (`l1Dist_ornsteinUhlenbeck_indicators`).


  -- Crossflow lower bound: `δ ≥ min (c S²/D) (S/8)` with `c ≥ 1/64`, where
  -- `S = γ(A ∖ B) + γ(B ∖ A)` and `D = √(e^{2t} - 1)`.
  -- `crossflow_lower_bound` needs `a ≠ 0`; the case `a = 0` is handled above.
  have ha : a ≠ 0 := ha0
  have h_crossflow := crossflow_lower_bound a b A B ha hA_meas hB_eq t ht

  let S := gaussianMeasure' n (A \ B) + gaussianMeasure' n (B \ A)
  let D := Real.sqrt (Real.exp (2*t) - 1)

  -- Inversion (`crossflow_inversion`): if `c·S²/D ≤ S/8`, then `S² ≤ D·δ/c ≤ 64·D·δ`, so
  -- `S ≤ 8·√D·√δ`; otherwise `δ ≥ S/8`, so `S ≤ 8·δ`. Here `√D = (e^{2t} - 1)^{1/4}`.


  rw [h_symm_decomp]

  have h_l1_eq : l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator A))
                        (ornsteinUhlenbeck' n t (gaussianIndicator B)) =
                 l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator (A \ B)))
                        (ornsteinUhlenbeck' n t (gaussianIndicator (B \ A))) :=
    l1Dist_ornsteinUhlenbeck_indicators A B t hA_meas hB_meas

  set δ_AB := l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator (A \ B)))
                     (ornsteinUhlenbeck' n t (gaussianIndicator (B \ A))) with hδ_AB




  rw [← h_l1_eq] at h_crossflow




  have h_2t_pos : 0 < 2 * t := by linarith
  have h_exp_gt_one : Real.exp (2*t) > 1 := Real.one_lt_exp_iff.mpr h_2t_pos
  have h_exp_pos : Real.exp (2*t) - 1 > 0 := by linarith
  have hD_pos : D > 0 := Real.sqrt_pos.mpr h_exp_pos

  have hS_nonneg : S ≥ 0 := by
    simp only [S, gaussianMeasure']
    apply add_nonneg <;> exact ENNReal.toReal_nonneg

  have hδ_nonneg : δ ≥ 0 := by
    simp only [δ, gaussianL1Distance']
    apply MeasureTheory.integral_nonneg
    intro x; exact abs_nonneg _

  obtain ⟨c_cross, hc_cross_pos, hc_cross_ge, h_crossflow_bound⟩ := h_crossflow

  have h_crossflow' : δ ≥ min (c_cross * S^2 / D) (S / 8) := by
    convert h_crossflow_bound using 2; simp only [S]; ring

  -- Invert with `crossflow_inversion`.
  have h_inv := crossflow_inversion δ S D c_cross hc_cross_pos hS_nonneg hD_pos hδ_nonneg h_crossflow' hc_cross_ge

  -- `√D = (e^{2t} - 1)^{1/4}`.
  have h_sqrt_eq : Real.sqrt D = (Real.exp (2*t) - 1)^((1 : ℝ)/4) := by
    simp only [D]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul (le_of_lt h_exp_pos)]
    norm_num

  rw [h_sqrt_eq] at h_inv
  exact h_inv

/-- `time_reversal_l1_C8` in existential form: there is `C > 0` with
`γ(A △ B) ≤ C · max δ ((e^{2t} - 1)^{1/4} √δ)`, `δ = ‖P_t 1_A - P_t 1_B‖₁` (the proof takes
`C = 8`). -/
theorem time_reversal_l1
    (A : Set (Fin n → ℝ)) (B : Set (Fin n → ℝ))
    (hA_meas : MeasurableSet A)
    (hB : IsHalfspace B)
    (t : ℝ) (ht : 0 < t) :
    ∃ (C : ℝ), 0 < C ∧
      gaussianMeasure' n (symmDiff A B) ≤
        C * max (l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator A))
                  (ornsteinUhlenbeck' n t (gaussianIndicator B)))
              ((Real.exp (2*t) - 1)^((1 : ℝ)/4) *
                (l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator A))
                  (ornsteinUhlenbeck' n t (gaussianIndicator B))).sqrt) := by
  refine ⟨8, by norm_num, ?_⟩
  simpa using time_reversal_l1_C8 (n := n) A B hA_meas hB t ht

end Gaussian.RobustBorell
