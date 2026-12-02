import Slice.EnergyUpper.ProfileSumThreshold
import Slice.Fiber.EnergyThreshold
import Slice.Fiber.MomentObstruction
import Slice.Profile.Residual

/-!
# Energy and profile deficit for left-compressed families

The first two fiber moments determine indicator energy. The two
eleven-triple families therefore have the same energy and different
profile deficits. Both deficits are strictly positive.
-/

namespace Slice

open scoped BigOperators
open Probability

/-- Expand the exact fiber energy formula into the first two moments. -/
theorem energy_indicator_eq_fiber_moments {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r)) (N : ℕ) (hN : N = n - r + 1) :
    energy (indicator U) = (1 / ((N : ℝ) * ((N - 1) : ℝ))) *
      ((N : ℝ) * avg (fun F : Slice n (r - 1) => (fiberCount hr U F : ℝ)) -
        avg (fun F : Slice n (r - 1) => (fiberCount hr U F : ℝ) ^ 2)) := by
  rw [energy_threshold_identity hr hrn U N hN]
  congr 1
  unfold avg
  rw [← mul_div_assoc, ← sub_div]
  simp_rw [mul_sub, pow_two, mul_comm (fiberCount hr U _ : ℝ) (N : ℝ),
    Finset.sum_sub_distrib, Finset.mul_sum]

/-- The profile variance of a left-compressed family uses intersections of pairs
of threshold segments, together with the mean of the indicator. -/
theorem profileVariance_indicator_eq_threshold_intersections {n r : ℕ}
    (hr : 0 < r) (hrn : r < n) (U : Finset (Slice n r)) (hU : LeftCompressed U) :
    profileVariance (indicator U) =
      (n : ℝ) * ((∑ F : Slice n (r - 1), ∑ G : Slice n (r - 1),
        ((thresholdPositions hr U F ∩ thresholdPositions hr U G).card : ℝ)) /
          (((n - 1).choose (r - 1) : ℝ) ^ 2)) - ((n : ℝ) * mean (indicator U)) ^ 2 := by
  rw [profileVariance, sum_pairwise_diff_sq, UniqueTester.profile_sum_threshold hr hrn U]
  simp only [pow_two]
  have h := sum_conditionalExpectation_indicator_mul_eq_sum_threshold_inter_card
    hr hrn.le U U hU hU
  rw [h, pow_two]

theorem fiberMomentWitnesses_energy :
    energy (indicator fiberMomentWitnessA) = 11 / 70 ∧
      energy (indicator fiberMomentWitnessB) = 11 / 70 := by
  have h (U : Finset (Slice 7 3))
      (h₁ : ∑ F : Slice 7 2, fiberCount (by decide : 0 < 3) U F = 33)
      (h₂ : ∑ F : Slice 7 2, fiberCount (by decide : 0 < 3) U F ^ 2 = 99) :
      energy (indicator U) = 11 / 70 := by
    have hs₁ : ∑ F : Slice 7 2, (fiberCount (by decide : 0 < 3) U F : ℝ) = 33 := by
      exact_mod_cast h₁
    have hs₂ : ∑ F : Slice 7 2, (fiberCount (by decide : 0 < 3) U F : ℝ) ^ 2 = 99 := by
      exact_mod_cast h₂
    rw [energy_indicator_eq_fiber_moments (by decide) (by decide) U 5 (by decide)]
    simp only [avg, hs₁, hs₂, Slice.card]
    norm_num [Nat.choose]
  exact ⟨h _ fiberMomentWitnesses_first_moments.1 fiberMomentWitnesses_second_moments.1,
    h _ fiberMomentWitnesses_first_moments.2 fiberMomentWitnesses_second_moments.2⟩

theorem fiberMomentWitnesses_profileVariance :
    profileVariance (indicator fiberMomentWitnessA) = 374 / 225 ∧
      profileVariance (indicator fiberMomentWitnessB) = 8 / 5 := by
  have h (U : Finset (Slice 7 3))
      (hcount : ∑ i : Fin 7, (U.filter (fun S => i ∈ S.val)).card = 33) :
      ∑ i : Fin 7, conditionalExpectation (indicator U) i = 11 / 5 := by
    have hreal : (∑ i : Fin 7, ((U.filter (fun S => i ∈ S.val)).card : ℝ)) = 33 := by
      exact_mod_cast hcount
    simp_rw [conditionalExpectation_indicator_eq_card_filter (by decide : 0 < 3)
      (by decide : 3 ≤ 7), ← Finset.sum_div, hreal]
    norm_num [Nat.choose]
  unfold profileVariance
  rw [sum_pairwise_diff_sq, sum_pairwise_diff_sq, fiberMomentWitnesses_profile_norms.1,
    fiberMomentWitnesses_profile_norms.2, h fiberMomentWitnessA (by decide),
    h fiberMomentWitnessB (by decide)]
  norm_num

theorem fiberMomentWitnesses_profile_residual_energy :
    energy (profileResidual (indicator fiberMomentWitnessA)) = 143 / 2100 ∧
      energy (profileResidual (indicator fiberMomentWitnessB)) = 1 / 14 := by
  have hA := energy_eq_profile_add_residual (by decide : 1 < 3) (by decide : 3 < 7)
    (indicator fiberMomentWitnessA)
  have hB := energy_eq_profile_add_residual (by decide : 1 < 3) (by decide : 3 < 7)
    (indicator fiberMomentWitnessB)
  rw [fiberMomentWitnesses_energy.1, fiberMomentWitnesses_profileVariance.1] at hA
  rw [fiberMomentWitnesses_energy.2, fiberMomentWitnesses_profileVariance.2] at hB
  norm_num at hA hB
  exact ⟨by linarith, by linarith⟩

/-- Left compression alone allows a strict profile inequality. -/
theorem exists_leftCompressed_strict_profile_inequality :
    ∃ U : Finset (Slice 7 3), LeftCompressed U ∧
      (3 / 56 : ℝ) * profileVariance (indicator U) < energy (indicator U) := by
  refine ⟨fiberMomentWitnessA, fiberMomentWitnessA_leftCompressed, ?_⟩
  rw [fiberMomentWitnesses_profileVariance.1, fiberMomentWitnesses_energy.1]
  norm_num

end Slice
