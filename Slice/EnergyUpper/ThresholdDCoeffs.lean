import Slice.EnergyUpper.DeficitBound

/-!
# Coefficient identities for the threshold decomposition

`threshold_D_coeff_A` and `threshold_D_coeff_B` prove, for `1 < r < n` and the explicit
coefficients `A_final` and `B_final` built from `C = (n-1 choose r-1)` and `C' = (n choose r-1)`,
the identities `C_full · n · A_final = -1 / (N (N - 1))` and `C_full · n · B_final = 1 / N`, where
`C_full = (n - 1) / (n (n - r)²)` and `N = n - r + 1`. They are the same identities as
`threshold_coeff_A_identity` and `threshold_coeff_B_identity`, with `n - r` in `C_full` taken as a
real subtraction instead of a cast natural subtraction.
-/

open Finset
namespace Slice
section

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- For `1 < r < n`: `C_full · n · A_final = -1 / (N (N - 1))`, with
`A_final = -C² (n - r)² / (C' (n - 1) N (N - 1)) · C' / C²`. -/
lemma _root_.Slice.UniqueTester.threshold_D_coeff_A
    {n r : ℕ} (hr : 1 < r) (hrn : r < n) :
    let N := n - r + 1
    let C := Nat.choose (n - 1) (r - 1)
    let C_n_r1 := Nat.choose n (r - 1)
    let C_full := ((n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2))
    let A' := -(C : ℝ)^2 * ((n - r : ℕ) : ℝ)^2 /
              ((C_n_r1 : ℝ) * ((n - 1 : ℕ) : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ))
    let A_final := (A' * (C_n_r1 : ℝ)) / ((C : ℝ) ^ 2)
    C_full * (n : ℝ) * A_final = -(1 : ℝ) / ((N : ℝ) * ((N - 1) : ℝ)) := by
  intro N C C_n_r1 C_full A' A_final
  show ((n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2)) * (n : ℝ) *
       ((-(C : ℝ)^2 * ((n - r : ℕ) : ℝ)^2 / ((C_n_r1 : ℝ) * ((n - 1 : ℕ) : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ)) * (C_n_r1 : ℝ)) / ((C : ℝ) ^ 2))
       = -(1 : ℝ) / ((N : ℝ) * ((N - 1) : ℝ))
  have h_C_ne_zero : (C : ℝ) ≠ 0 := by
    norm_cast
    exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))
  have h_C_n_r1_ne_zero : (C_n_r1 : ℝ) ≠ 0 := by
    norm_cast
    exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))
  have h_N_ne_zero : (N : ℝ) ≠ 0 := by
    have : N > 0 := by omega
    norm_cast
  have h_N_minus_1_ne_zero : ((N - 1) : ℝ) ≠ 0 := by
    have : 1 < (N : ℝ) := by
      have : N ≥ 2 := by omega
      norm_cast
    linarith
  have h_n_ne_zero : (n : ℝ) ≠ 0 := by
    norm_cast; omega
  have h_n_minus_1_ne_zero : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    norm_cast; omega
  have h_n_minus_r_ne_zero : ((n - r : ℕ) : ℝ) ≠ 0 := by
    norm_cast; omega
  have h_n_minus_r_cast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := by
    have h1 : r ≤ n := by omega
    norm_cast
  have h_n_minus_1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have h1 : 1 ≤ n := by omega
    norm_cast
  rw [h_n_minus_1_cast, h_n_minus_r_cast]
  have h_N_minus_1_cast : ((N - 1 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := by
    have : 1 ≤ N := by omega
    have : (N - 1 : ℕ) = n - r := by omega
    rw [this]
    have : r ≤ n := by omega
    norm_cast
  have h_N_cast : (N : ℝ) = (n : ℝ) - (r : ℝ) + 1 := by
    have : r ≤ n := by omega
    simp only [N]
    norm_cast
  rw [h_N_minus_1_cast, h_N_cast]
  have h_n_minus_r_ne : (n : ℝ) - (r : ℝ) ≠ 0 := by
    have : r < n := hrn
    simp only [sub_ne_zero]
    norm_cast
    omega
  have h_n_minus_r_plus_1_ne : (n : ℝ) - (r : ℝ) + 1 ≠ 0 := by
    have : r < n := hrn
    linarith [show (0 : ℝ) < 1 by norm_num]
  have h_n_minus_1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : 1 < n := by omega
    simp only [sub_ne_zero]
    norm_cast
    omega
  field_simp [h_C_ne_zero, h_C_n_r1_ne_zero, h_n_ne_zero, h_n_minus_r_ne, h_n_minus_r_plus_1_ne, h_n_minus_1_ne]
  ring

/-- For `1 < r < n`: `C_full · n · B_final = 1 / N`, with
`B_final = C² (n - r)² / (C' (n - 1) N) · C' / C²`. -/
lemma _root_.Slice.UniqueTester.threshold_D_coeff_B
    {n r : ℕ} (hr : 1 < r) (hrn : r < n) :
    let N := n - r + 1
    let C := Nat.choose (n - 1) (r - 1)
    let C_n_r1 := Nat.choose n (r - 1)
    let C_full := ((n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2))
    let B' := (C : ℝ)^2 * ((n - r : ℕ) : ℝ)^2 /
              ((C_n_r1 : ℝ) * ((n - 1 : ℕ) : ℝ) * (N : ℝ))
    let B_final := (B' * (C_n_r1 : ℝ)) / ((C : ℝ) ^ 2)
    C_full * (n : ℝ) * B_final = (1 : ℝ) / (N : ℝ) := by
  intro N C C_n_r1 C_full B' B_final
  show ((n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2)) * (n : ℝ) *
       (((C : ℝ)^2 * ((n - r : ℕ) : ℝ)^2 / ((C_n_r1 : ℝ) * ((n - 1 : ℕ) : ℝ) * (N : ℝ)) * (C_n_r1 : ℝ)) / ((C : ℝ) ^ 2))
       = (1 : ℝ) / (N : ℝ)
  have h_C_ne_zero : (C : ℝ) ≠ 0 := by
    norm_cast
    exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))
  have h_C_n_r1_ne_zero : (C_n_r1 : ℝ) ≠ 0 := by
    norm_cast
    exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))
  have h_N_ne_zero : (N : ℝ) ≠ 0 := by
    have : N > 0 := by omega
    norm_cast
  have h_n_ne_zero : (n : ℝ) ≠ 0 := by
    norm_cast; omega
  have h_n_minus_1_ne_zero : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    norm_cast; omega
  have h_n_minus_r_ne_zero : ((n - r : ℕ) : ℝ) ≠ 0 := by
    norm_cast; omega
  have h_n_minus_r_cast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := by
    have h1 : r ≤ n := by omega
    norm_cast
  have h_n_minus_1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have h1 : 1 ≤ n := by omega
    norm_cast
  have h_N_cast : (N : ℝ) = (n : ℝ) - (r : ℝ) + 1 := by
    have : r ≤ n := by omega
    simp only [N]
    norm_cast
  rw [h_n_minus_1_cast, h_n_minus_r_cast, h_N_cast]
  have h_n_minus_r_ne : (n : ℝ) - (r : ℝ) ≠ 0 := by
    have : r < n := hrn
    simp only [sub_ne_zero]
    norm_cast
    omega
  have h_n_minus_r_plus_1_ne : (n : ℝ) - (r : ℝ) + 1 ≠ 0 := by
    have : r < n := hrn
    linarith [show (0 : ℝ) < 1 by norm_num]
  have h_n_minus_1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : 1 < n := by omega
    simp only [sub_ne_zero]
    norm_cast
    omega
  field_simp [h_C_ne_zero, h_C_n_r1_ne_zero, h_n_ne_zero, h_n_minus_r_ne, h_n_minus_r_plus_1_ne, h_n_minus_1_ne]


end
end Slice
