import Gaussian.Measure.Basic

/-!
# Dot-product and norm identities in `Fin n → ℝ`

Small calculations with finite dot products `∑ᵢ aᵢ xᵢ` and squared norms `∑ᵢ gᵢ²`, used to
normalize a gradient vector `g` to the unit vector `g/L` in the Poincaré, slope-normalization and
time-reversal steps of the robust Borell proof.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real

variable {n : ℕ}

noncomputable section

/-- If `g = L • a`, then `∑ xᵢ gᵢ = L * ∑ aᵢ xᵢ`. -/
lemma sum_mul_eq_mul_sum_of_eq_mul
    (x g a : Fin n → ℝ) (L : ℝ)
    (h : ∀ i : Fin n, g i = L * a i) :
    (∑ i : Fin n, x i * g i) = L * (∑ i : Fin n, a i * x i) := by
  calc
    (∑ i : Fin n, x i * g i)
        = ∑ i : Fin n, L * (a i * x i) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [h i]
            ring
    _ = L * (∑ i : Fin n, a i * x i) := by
            rw [Finset.mul_sum]

/-- Pull a scalar through a finite dot product. -/
lemma sum_mul_left_eq_mul_sum
    (x a : Fin n → ℝ) (L : ℝ) :
    (∑ i : Fin n, (L * a i) * x i) = L * (∑ i : Fin n, a i * x i) := by
  calc
    (∑ i : Fin n, (L * a i) * x i)
        = ∑ i : Fin n, L * (a i * x i) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            ring
    _ = L * (∑ i : Fin n, a i * x i) := by
            rw [Finset.mul_sum]

/-- The dot-product calculation for the normalized vector `g/L`. -/
lemma sum_mul_div_eq_mul_sum_div
    (x g : Fin n → ℝ) {L : ℝ} (hL : L ≠ 0) :
    (∑ i : Fin n, x i * g i) = L * (∑ i : Fin n, (g i / L) * x i) := by
  refine sum_mul_eq_mul_sum_of_eq_mul (n := n) x g (fun i => g i / L) L ?_
  intro i
  have hcancel : L * (g i / L) = g i := by
    rw [mul_comm L, div_mul_cancel₀ _ hL]
  exact hcancel.symm

/-- Squared norm of `g/L`, written in the form useful for cancelling against `L²`. -/
lemma sum_sq_div_eq_inv_sq_mul_sum_sq
    (g : Fin n → ℝ) (L : ℝ) :
    (∑ i : Fin n, (g i / L) ^ 2) =
      L⁻¹ ^ 2 * (∑ i : Fin n, (g i) ^ 2) := by
  simp [div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm, Finset.mul_sum]

/-- If `∑ gᵢ² = L²` and `L ≠ 0`, then `g/L` has squared norm one. -/
lemma sum_sq_div_eq_one_of_sum_sq_eq_sq
    (g : Fin n → ℝ) {L : ℝ} (hL : L ≠ 0)
    (h : (∑ i : Fin n, (g i) ^ 2) = L ^ 2) :
    (∑ i : Fin n, (g i / L) ^ 2) = 1 := by
  calc
    (∑ i : Fin n, (g i / L) ^ 2)
        = L⁻¹ ^ 2 * (∑ i : Fin n, (g i) ^ 2) :=
            sum_sq_div_eq_inv_sq_mul_sum_sq (n := n) g L
    _ = L⁻¹ ^ 2 * L ^ 2 := by rw [h]
    _ = 1 := by field_simp [hL]

/-- Scaling a unit vector by a nonnegative scalar gives Euclidean norm equal to that scalar. -/
lemma sqrt_sum_sq_mul_of_sum_sq_eq_one
    (a : Fin n → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (ha : (∑ i : Fin n, (a i) ^ 2) = 1) :
    Real.sqrt (∑ i : Fin n, (L * a i) ^ 2) = L := by
  have hsum : (∑ i : Fin n, (L * a i) ^ 2) = L ^ 2 := by
    calc
      (∑ i : Fin n, (L * a i) ^ 2)
          = ∑ i : Fin n, L * (L * (a i * a i)) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              ring
      _ = L * (L * ∑ i : Fin n, a i * a i) := by
          calc
            (∑ i : Fin n, L * (L * (a i * a i)))
                = L * (∑ i : Fin n, L * (a i * a i)) := by
                    rw [Finset.mul_sum]
            _ = L * (L * ∑ i : Fin n, a i * a i) := by
                    congr 1
                    rw [Finset.mul_sum]
      _ = L ^ 2 * (∑ i : Fin n, (a i) ^ 2) := by
          simp [pow_two, mul_assoc]
      _ = L ^ 2 := by simp [ha]
  simp [hsum, hL]

end

end Gaussian.RobustBorell
