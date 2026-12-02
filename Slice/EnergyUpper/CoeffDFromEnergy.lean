import Slice.EnergyUpper.Kr2.R1Decomposition
import Slice.Profile.VarianceFormula
import Slice.Fiber.MeanThreshold

/-!
# The constant coefficient `D` from the energy identity

`coeff_D_from_energy_profile` solves for the constant term `D` of a decomposition
`∑ᵢ αᵢ² = A · E[T²] + B · E[T] + D` (with `αᵢ` the conditional expectations of `1_U` and `T` the
fiber thresholds) once the coefficients `A` and `B` satisfy their identities and the energy of
`1_U` is given both by the threshold moments and by the pairwise profile sum.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester
open Probability

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- Given `∑ᵢ αᵢ² = A · E[T²] + B · E[T] + D`, the identities
`C_full · n · A = -1 / (N (N - 1))` and `C_full · n · B = 1 / N`, and the energy-profile identity
`energy 1_U = C_full · ∑_{p < q} (α_p - α_q)²`, the constant coefficient satisfies
`C_full · n · D = E[T] / (N (N - 1)) + C_full · n² / N² · E[T]²`. -/
lemma _root_.Slice.UniqueTester.coeff_D_from_energy_profile
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (hr_pos : 0 < r)
    (N_local : ℕ) (hN_local : N_local = n - r + 1)
    (C_full_local : ℝ)
    (A_final B_final D_final : ℝ)
    (h_satisfies_identity : ∑ i : Fin n, (conditionalExpectation (indicator U) i) ^ 2 =
      A_final * avgThresholdSq hr_pos U +
      B_final * avgThreshold hr_pos U +
      D_final)
    (h_coeff_A_identity : C_full_local * (n : ℝ) * A_final = -(1 : ℝ) / ((N_local : ℝ) * ((N_local - 1) : ℝ)))
    (h_coeff_B_identity : C_full_local * (n : ℝ) * B_final = (1 : ℝ) / (N_local : ℝ))
    (h_energy_profile : energy (indicator U) =
      C_full_local * (∑ p : Fin n, ∑ q : Fin n,
        if p < q then (conditionalExpectation (indicator U) p - conditionalExpectation (indicator U) q) ^ 2 else 0)) :
    C_full_local * (n : ℝ) * D_final =
      avg (fun F => (fiberCount hr_pos U F : ℝ)) / ((N_local : ℝ) * ((N_local - 1) : ℝ)) +
      C_full_local * (n : ℝ) ^ 2 / (N_local : ℝ) ^ 2 *
        (avg (fun F => (fiberCount hr_pos U F : ℝ))) ^ 2 := by

  set E_T := avgThreshold hr_pos U with hE_T_def
  set E_T_sq := avgThresholdSq hr_pos U with hE_T_sq_def
  set α := fun i => conditionalExpectation (indicator U) i with hα_def

  -- Energy of `1_U` via the threshold moments (`energy_indicator_threshold_moments`).
  have h_energy : energy (indicator U) =
      (1 / ((N_local : ℝ) * ((N_local - 1) : ℝ))) * ((N_local : ℝ) * E_T - E_T_sq) := by
    have h := @energy_indicator_threshold_moments n r _ hr hrn U
    simp only [] at h
    have hN_eq : n - r + 1 = N_local := hN_local.symm
    rw [hN_eq] at h
    rw [h]
    simp [hE_T_def, hE_T_sq_def, avgThreshold, avgThresholdSq, sumThreshold, avg]

  -- `∑ᵢ αᵢ = n · E[T] / N` (`profile_sum_threshold`, `mean_threshold_identity`).
  have h_sum_alpha : ∑ i : Fin n, α i = (n : ℝ) * E_T / (N_local : ℝ) := by
    have h1 := profile_sum_threshold hr_pos hrn U
    have h2 := @mean_threshold_identity n r _ hr_pos (by omega : r ≤ n) U N_local hN_local
    calc ∑ i : Fin n, α i
        = (n : ℝ) * mean (indicator U) := by rw [hα_def, h1]
      _ = (n : ℝ) * avg (fun F => (fiberCount hr_pos U F : ℝ) / (N_local : ℝ)) := by rw [h2]
      _ = (n : ℝ) * (avg (fun F => (fiberCount hr_pos U F : ℝ)) / (N_local : ℝ)) := by
          apply congrArg ((n : ℝ) * ·)
          simp only [avg, div_eq_mul_inv]
          rw [← Finset.sum_mul]
          ring
      _ = (n : ℝ) * (avgThreshold hr_pos U / (N_local : ℝ)) := by rfl
      _ = (n : ℝ) * E_T / (N_local : ℝ) := by rw [← hE_T_def]; ring

  have h_sum_sq : ∑ i : Fin n, α i ^ 2 = A_final * E_T_sq + B_final * E_T + D_final := by
    exact h_satisfies_identity

  -- `∑_{p<q} (α_p - α_q)² = n ∑ αᵢ² - (∑ αᵢ)²`, expressed through `E[T²]`, `E[T]` and `D`.
  have h_pairwise : (∑ p : Fin n, ∑ q : Fin n, if p < q then (α p - α q) ^ 2 else 0) =
      (n : ℝ) * (∑ i : Fin n, α i ^ 2) - (∑ i : Fin n, α i) ^ 2 := by
    exact sum_pairwise_diff_sq α

  have h_pairwise_expanded : (∑ p : Fin n, ∑ q : Fin n, if p < q then (α p - α q) ^ 2 else 0) =
      (n : ℝ) * (A_final * E_T_sq + B_final * E_T + D_final) - ((n : ℝ) * E_T / (N_local : ℝ)) ^ 2 := by
    rw [h_pairwise, h_sum_sq, h_sum_alpha]

  have h_energy_profile_α : energy (indicator U) =
      C_full_local * (∑ p : Fin n, ∑ q : Fin n, if p < q then (α p - α q) ^ 2 else 0) := by
    convert h_energy_profile using 2

  -- Equate the two expressions for the energy and solve for `C_full · n · D`.
  have h_energy_eq : (1 / ((N_local : ℝ) * ((N_local - 1) : ℝ))) *
        ((N_local : ℝ) * E_T - E_T_sq) =
      C_full_local * ((n : ℝ) * (A_final * E_T_sq + B_final * E_T + D_final) -
        ((n : ℝ) * E_T / (N_local : ℝ)) ^ 2) := by
    rw [← h_energy, h_energy_profile_α, h_pairwise_expanded]

  have h_rhs_expanded : C_full_local * ((n : ℝ) * (A_final * E_T_sq + B_final * E_T + D_final) -
        ((n : ℝ) * E_T / (N_local : ℝ)) ^ 2) =
      C_full_local * (n : ℝ) * A_final * E_T_sq +
      C_full_local * (n : ℝ) * B_final * E_T +
      C_full_local * (n : ℝ) * D_final -
      C_full_local * (n : ℝ) ^ 2 * E_T ^ 2 / (N_local : ℝ) ^ 2 := by
    ring

  have h_with_AB : C_full_local * (n : ℝ) * A_final * E_T_sq +
      C_full_local * (n : ℝ) * B_final * E_T =
      -(1 : ℝ) / ((N_local : ℝ) * ((N_local - 1) : ℝ)) * E_T_sq +
      (1 : ℝ) / (N_local : ℝ) * E_T := by
    rw [h_coeff_A_identity, h_coeff_B_identity]

  calc C_full_local * (n : ℝ) * D_final
      = (1 / ((N_local : ℝ) * ((N_local - 1) : ℝ))) * ((N_local : ℝ) * E_T - E_T_sq) -
        (C_full_local * (n : ℝ) * A_final * E_T_sq + C_full_local * (n : ℝ) * B_final * E_T) +
        C_full_local * (n : ℝ) ^ 2 * E_T ^ 2 / (N_local : ℝ) ^ 2 := by
          calc C_full_local * (n : ℝ) * D_final
              = C_full_local * ((n : ℝ) * (A_final * E_T_sq + B_final * E_T + D_final) - ((n : ℝ) * E_T / (N_local : ℝ)) ^ 2) -
                (C_full_local * (n : ℝ) * A_final * E_T_sq + C_full_local * (n : ℝ) * B_final * E_T) +
                C_full_local * (n : ℝ) ^ 2 * E_T ^ 2 / (N_local : ℝ) ^ 2 := by
                  have := h_rhs_expanded
                  ring_nf at this ⊢
            _ = (1 / ((N_local : ℝ) * ((N_local - 1) : ℝ))) * ((N_local : ℝ) * E_T - E_T_sq) -
                (C_full_local * (n : ℝ) * A_final * E_T_sq + C_full_local * (n : ℝ) * B_final * E_T) +
                C_full_local * (n : ℝ) ^ 2 * E_T ^ 2 / (N_local : ℝ) ^ 2 := by
                  rw [← h_energy_eq]
    _ = (1 / ((N_local : ℝ) * ((N_local - 1) : ℝ))) * ((N_local : ℝ) * E_T - E_T_sq) -
        (-(1 : ℝ) / ((N_local : ℝ) * ((N_local - 1) : ℝ)) * E_T_sq + (1 : ℝ) / (N_local : ℝ) * E_T) +
        C_full_local * (n : ℝ) ^ 2 * E_T ^ 2 / (N_local : ℝ) ^ 2 := by
          rw [h_with_AB]
    _ = E_T / ((N_local : ℝ) * ((N_local - 1) : ℝ)) +
        C_full_local * (n : ℝ) ^ 2 / (N_local : ℝ) ^ 2 * E_T ^ 2 := by
          -- `E[T]/(N - 1) - E[T]/N = E[T]/(N (N - 1))`.
          have hN_ne : (N_local : ℝ) ≠ 0 := by norm_cast; omega
          have hN1_ne : ((N_local - 1 : ℕ) : ℝ) ≠ 0 := by norm_cast; omega
          have hN_sub_1 : (N_local : ℝ) - 1 ≠ 0 := by
            have : 1 < (N_local : ℝ) := by
              have : N_local ≥ 2 := by omega
              norm_cast
            linarith
          field_simp [hN_ne, hN1_ne, hN_sub_1]
          ring


end
end Slice
