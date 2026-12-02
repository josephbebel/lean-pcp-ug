import Slice.EnergyUpper.Kr2.TotalContribution
import Slice.Fiber.EnergyThreshold

/-!
# Energy of an indicator via threshold moments

`energy_indicator_threshold_moments` writes the energy of `1_U` through the first two moments of
the fiber thresholds `T(F) = fiberCount U F` over `F : Slice n (r - 1)`:
`ℰ(1_U) = (N · E[T] - E[T²]) / (N (N - 1))` with `N = n - r + 1`. The structure
`ProfileCoefficients` records coefficients `A, B, D` with `∑ᵢ αᵢ² = A · E[T²] + B · E[T] + D`
together with the values of `C_full · n · A`, `C_full · n · B` and `C_full · n · D`.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester
open Probability

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/--
The energy of an indicator in terms of the first two moments of the fiber thresholds: for
`1 < r < n` and `N = n - r + 1`,
  `ℰ(1_U) = (1/(N(N-1))) · (N·E[T] - E[T²])`,
where the expectation is over fibers `F : Slice n (r-1)` and `T = fiberCount hr_pos U F`.
It follows from `energy_threshold_identity` by linearity of `avg`.
-/
lemma _root_.Slice.UniqueTester.energy_indicator_threshold_moments
    (hr : 1 < r) (hrn : r < n)
    (U : Finset (Slice n r)) :
    let N := n - r + 1
    let hr_pos : 0 < r := by omega
    energy (indicator U) =
      (1 / ((N : ℝ) * ((N - 1) : ℝ))) *
        ((N : ℝ) *
          avg (fun F : Slice n (r - 1) =>
            (fiberCount hr_pos U F : ℝ)) -
         avg (fun F : Slice n (r - 1) =>
            (fiberCount hr_pos U F : ℝ) ^ 2)) := by
  classical
  intro N hr_pos
  -- Start from the threshold identity.
  have h_energy := energy_threshold_identity
    (hr:=hr_pos) (hrn:=hrn) (U:=U) (N:=N) (hN:=rfl)
  -- Rewrite the average of T·(N-T) as N·E[T] - E[T²].
  have h_avg :
      avg (fun F : Slice n (r - 1) =>
        let T := (fiberCount hr_pos U F : ℝ)
        T * ((N : ℝ) - T))
        =
      (N : ℝ) *
        avg (fun F : Slice n (r - 1) =>
          (fiberCount hr_pos U F : ℝ)) -
      avg (fun F : Slice n (r - 1) =>
        (fiberCount hr_pos U F : ℝ) ^ 2) := by
    -- Pointwise identity: T·(N-T) = N·T - T².
    have h_point :
        (fun F : Slice n (r - 1) =>
          let T := (fiberCount hr_pos U F : ℝ)
          T * ((N : ℝ) - T))
          =
        (fun F : Slice n (r - 1) =>
          let T := (fiberCount hr_pos U F : ℝ)
          (N : ℝ) * T - T ^ 2) := by
      funext F
      simp only [pow_two]
      ring
    have := congrArg (fun x => avg (α:=Slice n (r - 1)) x) h_point
    -- Split the difference and pull out the constant N.
    have h_split :
        avg (fun F : Slice n (r - 1) =>
          let T := (fiberCount hr_pos U F : ℝ)
          (N : ℝ) * T - T ^ 2)
          =
        (N : ℝ) *
          avg (fun F : Slice n (r - 1) =>
            (fiberCount hr_pos U F : ℝ)) -
        avg (fun F : Slice n (r - 1) =>
          (fiberCount hr_pos U F : ℝ) ^ 2) := by
      unfold avg
      have h_sum :
          (∑ F : Slice n (r - 1),
              ((N : ℝ) * (fiberCount hr_pos U F : ℝ) -
               (fiberCount hr_pos U F : ℝ) ^ 2))
            =
          (N : ℝ) * sumThreshold hr_pos U -
          sumThresholdSq hr_pos U := by
        simp [Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [sumThreshold, sumThresholdSq] at h_sum ⊢
      rw [h_sum, sub_div, mul_div_assoc]
    simpa [h_split] using this
  have : energy (indicator U) =
      (1 / ((N : ℝ) * ((N - 1) : ℝ))) *
        ((N : ℝ) *
          avg (fun F : Slice n (r - 1) =>
            (fiberCount hr_pos U F : ℝ)) -
         avg (fun F : Slice n (r - 1) =>
            (fiberCount hr_pos U F : ℝ) ^ 2)) := by
    simpa [h_avg] using h_energy
  exact this

/-- Coefficients `A`, `B`, `D` expressing the sum of squared conditional expectations of `1_U`
through the threshold moments, `∑ᵢ αᵢ² = A · E[T²] + B · E[T] + D`. With `N = n - r + 1` and
`C_full = (n - 1) / (n (n - r)²)`, the remaining fields record
`C_full · n · A = -1 / (N (N - 1))`, `C_full · n · B = 1 / N` and
`C_full · n · D = E[T] / (N (N - 1)) + C_full · n² / N² · E[T]²`.
The left-compression hypothesis `hLC` is a parameter only; no field mentions it.
-/
structure _root_.Slice.UniqueTester.ProfileCoefficients {n r : ℕ} [DecidableEq (Fin n)] (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U) where
  A : ℝ
  B : ℝ
  D : ℝ
  satisfies_identity : ∀ (hr_pos : 0 < r),
    ∑ i : Fin n, (conditionalExpectation (indicator U) i) ^ 2 =
      A * avgThresholdSq hr_pos U +
      B * avgThreshold hr_pos U +
      D
  coeff_A_identity :
    let N := n - r + 1
    let C_full := ((n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2))
    C_full * (n : ℝ) * A = -(1 : ℝ) / ((N : ℝ) * ((N - 1) : ℝ))
  coeff_B_identity :
    let N := n - r + 1
    let C_full := ((n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2))
    C_full * (n : ℝ) * B = (1 : ℝ) / (N : ℝ)
  coeff_D_identity :
    let N := n - r + 1
    let C_full := ((n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2))
    ∀ (hr_pos : 0 < r),
      C_full * (n : ℝ) * D =
        avgThreshold hr_pos U / ((N : ℝ) * ((N - 1) : ℝ)) +
        C_full * (n : ℝ) ^ 2 / (N : ℝ) ^ 2 *
          (avgThreshold hr_pos U) ^ 2

end
end Slice
