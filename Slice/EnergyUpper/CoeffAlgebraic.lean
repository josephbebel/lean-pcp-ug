import Slice.EnergyUpper.ThresholdDCoeffs

/-!
# Coefficient identities for the energy profile

Two rational-function identities relating the coefficients `A`, `B` (built from the binomials
`C = (n-1 choose r-1)` and `(n choose r-1)`) to the normalization
`C_full = (n - 1) / (n (n - r)²)`, with `N = n - r + 1`:
`C_full · n · A = -1 / (N (N - 1))` and `C_full · n · B = 1 / N`.
They are used to simplify the energy-profile identity.
-/

open Finset
namespace Slice
section

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- With `N = n - r + 1`, `C_full = (n - 1) / (n (n - r)²)`, `C = (n-1 choose r-1)`,
`C' = (n choose r-1)`, `A' = -C² (n - r)² / (C' (n - 1) N (N - 1))` and `A = A' C' / C²`:
if all the displayed denominators are nonzero, then `C_full · n · A = -1 / (N (N - 1))`. -/
lemma _root_.Slice.UniqueTester.coeff_A_algebraic_identity (n r : ℕ) :
    let N := (n - r + 1 : ℝ)
    let C_full := (n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2)
    let C := (Nat.choose (n - 1) (r - 1) : ℝ)
    let C_n_r1 := (Nat.choose n (r - 1) : ℝ)
    let A' := -(C ^ 2 * (n - r : ℝ) ^ 2) / (C_n_r1 * (n - 1 : ℝ) * N * (N - 1))
    let A := (A' * C_n_r1) / (C ^ 2)
    C ≠ 0 → C_n_r1 ≠ 0 → (n : ℝ) ≠ 0 → (n - r : ℝ) ≠ 0 → N ≠ 0 → (N - 1) ≠ 0 → (n - 1 : ℝ) ≠ 0 →
    C_full * (n : ℝ) * A = -(1 : ℝ) / (N * (N - 1)) := by
  intro N C_full C C_n_r1 A' A hC hC_n_r1 hn hnr hN hN1 hn1
  simp only [C_full, A, A']
  -- The binomials cancel, leaving `(n-1)/(n(n-r)²) · n · (-(n-r)²/((n-1)N(N-1)))`.
  field_simp [hC, hC_n_r1, hn, hnr, hN, hN1, hn1]

/-- With `N`, `C_full`, `C`, `C'` as in `coeff_A_algebraic_identity`,
`B' = C² (n - r)² / (C' (n - 1) N)` and `B = B' C' / C²`: if all the displayed denominators are
nonzero, then `C_full · n · B = 1 / N`. -/
lemma _root_.Slice.UniqueTester.coeff_B_algebraic_identity (n r : ℕ) :
    let N := (n - r + 1 : ℝ)
    let C_full := (n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2)
    let C := (Nat.choose (n - 1) (r - 1) : ℝ)
    let C_n_r1 := (Nat.choose n (r - 1) : ℝ)
    let B' := (C ^ 2 * (n - r : ℝ) ^ 2) / (C_n_r1 * (n - 1 : ℝ) * N)
    let B := (B' * C_n_r1) / (C ^ 2)
    C ≠ 0 → C_n_r1 ≠ 0 → (n : ℝ) ≠ 0 → (n - r : ℝ) ≠ 0 → N ≠ 0 → (n - 1 : ℝ) ≠ 0 →
    C_full * (n : ℝ) * B = (1 : ℝ) / N := by
  intro N C_full C C_n_r1 B' B hC hC_n_r1 hn hnr hN hn1
  simp only [C_full, B, B']
  -- The binomials cancel, leaving `(n-1)/(n(n-r)²) · n · ((n-r)²/((n-1)N))`.
  field_simp [hC, hC_n_r1, hn, hnr, hN, hn1]

end
end Slice
