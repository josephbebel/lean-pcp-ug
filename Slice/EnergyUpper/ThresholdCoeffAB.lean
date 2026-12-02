import Slice.EnergyUpper.CoeffDFromEnergy

/-!
# Identities for the threshold coefficients `A` and `B`

For the explicit coefficients `A_final` and `B_final` built from binomial coefficients, with
`C_full = (n - 1) / (n (n - r)²)` and `N = n - r + 1`:
`C_full · n · A_final = -1 / (N (N - 1))` and `C_full · n · B_final = 1 / N`.
-/

open Finset
namespace Slice
section

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- For `1 < r < n`, with `C = (n-1 choose r-1)`, `C' = (n choose r-1)`, `N = n - r + 1`,
`C_full = (n - 1) / (n (n - r)²)` and
`A_final = -C² (n - r)² / (C' (n - 1) N (N - 1)) · C' / C²`, we have
`C_full · n · A_final = -1 / (N (N - 1))`. -/
lemma _root_.Slice.UniqueTester.threshold_coeff_A_identity
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (hrn : r < n) :
    let N := n - r + 1
    let C_full := ((n - 1 : ℝ) / ((n : ℝ) * ((n - r : ℕ) : ℝ) ^ 2))
    let C := Nat.choose (n - 1) (r - 1)
    let C_n_r1 := Nat.choose n (r - 1)
    let A' := -(C : ℝ)^2 * ((n - r : ℕ) : ℝ)^2 / ((C_n_r1 : ℝ) * ((n - 1 : ℕ) : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ))
    let A_final := (A' * (C_n_r1 : ℝ)) / ((C : ℝ) ^ 2)
    C_full * (n : ℝ) * A_final = -(1 : ℝ) / ((N : ℝ) * ((N - 1) : ℝ)) := by
  intro N C_full C C_n_r1 A' A_final
  have hC : (C : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
  have hC_n_r1 : (C_n_r1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (by omega))
  have hnr : ((n : ℝ) - (r : ℝ)) ≠ 0 := by
    simp only [sub_ne_zero]
    norm_cast
    omega
  have hn_minus_1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_nat_ne_zero : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_nat_minus_1_ne_zero : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)

  show C_full * (n : ℝ) * A_final = -(1 : ℝ) / ((N : ℝ) * ((N - 1) : ℝ))
  simp only [C_full, A_final, A', C, C_n_r1, N]
  have h_n_r_cast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := by rw [Nat.cast_sub (by omega)]
  have h_n_1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h_N_1_cast : ((n - r + 1 - 1 : ℕ) : ℝ) = (n - r + 1 : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    grind
  rw [h_n_r_cast, h_n_1_cast, h_N_1_cast]
  have h_N_local_def : (n - r + 1 : ℝ) = (n : ℝ) - (r : ℝ) + 1 := by
    simp_all
  rw [h_N_local_def]
  have h_n_sub_r : (n : ℝ) - (r : ℝ) ≠ 0 := by omega
  have h_n_sub_r_plus_1 : ((n : ℝ) - (r : ℝ) + 1) ≠ 0 := by grind
  have h_n_sub_r_plus_1_sub_1 : ((n : ℝ) - (r : ℝ) + 1 - 1) ≠ 0 := by grind
  have h_n_sub_1 : (n : ℝ) - 1 ≠ 0 := by grind
  field_simp [hC, hC_n_r1, hn, h_n_sub_r, h_n_sub_r_plus_1, h_n_sub_r_plus_1_sub_1, h_n_sub_1]
  have hmul : (↑((n - 1).choose (r - 1)) * ↑(n.choose (r - 1)) : ℝ) ≠ 0 := mul_ne_zero hC hC_n_r1
  have hnr_cast_ne : (↑(n - r) : ℝ) ≠ 0 := by
    simpa [h_n_r_cast] using h_n_sub_r
  simp [h_n_r_cast, div_self hmul]
  exact (div_self h_n_sub_r).symm

/-- For `1 < r < n`, with `C`, `C'`, `N` and `C_full` as in `threshold_coeff_A_identity` and
`B_final = C² (n - r)² / (C' (n - 1) N) · C' / C²`, we have `C_full · n · B_final = 1 / N`. -/
lemma _root_.Slice.UniqueTester.threshold_coeff_B_identity
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (hrn : r < n) :
    let N := n - r + 1
    let C_full := ((n - 1 : ℝ) / ((n : ℝ) * ((n - r : ℕ) : ℝ) ^ 2))
    let C := Nat.choose (n - 1) (r - 1)
    let C_n_r1 := Nat.choose n (r - 1)
    let B' := (C : ℝ)^2 * ((n - r : ℕ) : ℝ)^2 / ((C_n_r1 : ℝ) * ((n - 1 : ℕ) : ℝ) * (N : ℝ))
    let B_final := (B' * (C_n_r1 : ℝ)) / ((C : ℝ) ^ 2)
    C_full * (n : ℝ) * B_final = (1 : ℝ) / (N : ℝ) := by
  intro N C_full C C_n_r1 B' B_final
  have hC : (C : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
  have hC_n_r1 : (C_n_r1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnr : ((n : ℝ) - (r : ℝ)) ≠ 0 := by
    simp only [sub_ne_zero]
    norm_cast
    omega
  have hn_minus_1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_local_ne_zero : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)

  show C_full * (n : ℝ) * B_final = (1 : ℝ) / (N : ℝ)
  simp only [C_full, B_final, B', C, C_n_r1, N]
  have h_n_r_cast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := by rw [Nat.cast_sub (by omega)]
  have h_n_1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [h_n_r_cast, h_n_1_cast]
  have h_n_sub_r : (n : ℝ) - (r : ℝ) ≠ 0 := hnr
  have h_n_sub_1 : (n : ℝ) - 1 ≠ 0 := by
    have : ((n - 1 : ℕ) : ℝ) ≠ 0 := hn_minus_1
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have h_prod : ((n : ℝ) - (r : ℝ)) * (Nat.choose (n - 1) (r - 1) : ℝ) * (Nat.choose n (r - 1) : ℝ) ≠ 0 := by
    apply mul_ne_zero
    apply mul_ne_zero
    · exact h_n_sub_r
    · exact hC
    · exact hC_n_r1
  field_simp [hC, hC_n_r1, hn, h_n_sub_r, h_n_sub_1, hN_local_ne_zero, h_prod]
  rw [div_self (mul_ne_zero hC hC_n_r1)]

end
end Slice
