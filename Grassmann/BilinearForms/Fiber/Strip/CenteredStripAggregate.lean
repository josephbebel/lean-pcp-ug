import Probability.Average.Basic
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripOutput

/-! CSF equation (G): the output classification summed through Parseval. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean Classical
open scoped BigOperators

/-- The complete centered-strip square function is bounded by its true
constant, cell, conditioned-row, and conditioned-column energy budgets. -/
theorem tensorCenteredSquareFunction_second_moment_le {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) :
    Probability.avg (fun x => tensorCenteredSquareFunction f x ^ 2) ≤
      Probability.avg (tensorCenteredSquareFunction f) ^ 2 +
      3 * (∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
        Probability.avg (fun x => tensorCenteredStripProjection a b f x ^ 4)) +
      3 * (∑ a : NonzeroVector p, Probability.avg (fun x => tensorCenteredRowEnergy a f x ^ 2)) +
      3 * (∑ b : NonzeroVector q, Probability.avg (fun x => tensorCenteredColumnEnergy b f x ^ 2)) := by
  have h := Finset.sum_le_sum (fun (A : TensorSpace p q r) (_ : A ∈ Finset.univ) =>
    tensorCenteredSquareFunction_coefficient_sq_le f A)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  have hk : (∑ A : TensorSpace p q r, ∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
      tensorFourierCoeff (fun x => tensorCenteredStripProjection a b f x ^ 2) A ^ 2) =
      ∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
        Probability.avg (fun x => tensorCenteredStripProjection a b f x ^ 4) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← tensorFourier_parseval]
    congr 1
    funext x
    ring
  have hv : (∑ A : TensorSpace p q r, ∑ a : NonzeroVector p,
      tensorFourierCoeff (tensorCenteredRowEnergy a f) A ^ 2) =
      ∑ a : NonzeroVector p, Probability.avg (fun x => tensorCenteredRowEnergy a f x ^ 2) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact (tensorFourier_parseval _).symm
  have hw : (∑ A : TensorSpace p q r, ∑ b : NonzeroVector q,
      tensorFourierCoeff (tensorCenteredColumnEnergy b f) A ^ 2) =
      ∑ b : NonzeroVector q, Probability.avg (fun x => tensorCenteredColumnEnergy b f x ^ 2) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    exact (tensorFourier_parseval _).symm
  rw [hk, hv, hw, ← tensorFourier_parseval] at h
  exact h

end Grassmann.BilinearForms
