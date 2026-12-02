import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Localization.RowSliceFourier
import Probability.Average.IndicatorHolder

/-!
# Energy, amplitude, and density for genuine Fourier projections

This formalizes `session.md`, energy-to-amplitude Lemma 1 and the sharper
bounded-kurtosis branch. Frequency energy is sufficient for amplitude; this
file does not assert that a bounded-complexity packet captures such energy.
-/

noncomputable section

namespace Grassmann.BilinearForms

open scoped BigOperators
open Grassmann.BilinearForms

/-- The actual Walsh projection onto a finite set of matrix frequencies. -/
def projection {p q : ℕ} (s : Finset (MatrixSpace p q))
    (f : MatrixSpace p q → ℝ) (x : MatrixSpace p q) : ℝ :=
  ∑ A ∈ s, matrixFourierCoeff f A * matrixCharacter A x

/-- Squared Fourier energy on the same literal frequency set. -/
def projectionEnergy {p q : ℕ} (s : Finset (MatrixSpace p q))
    (f : MatrixSpace p q → ℝ) : ℝ :=
  ∑ A ∈ s, matrixFourierCoeff f A ^ 2

/-- The signed correlation with an orthogonal projection is its energy. -/
theorem projection_correlation {p q : ℕ} (s : Finset (MatrixSpace p q))
    (f : MatrixSpace p q → ℝ) :
    Probability.avg (fun x => f x * projection s f x) = projectionEnergy s f := by
  classical
  have hexpansion : projection s f = fun x =>
      ∑ A : MatrixSpace p q,
        (if A ∈ s then matrixFourierCoeff f A else 0) * matrixCharacter A x := by
    funext x
    simp [projection]
  rw [hexpansion]
  simp_rw [Finset.mul_sum]
  rw [Probability.avg_sum_comm]
  calc
    (∑ A : MatrixSpace p q, Probability.avg (fun x =>
        f x * ((if A ∈ s then matrixFourierCoeff f A else 0) *
          matrixCharacter A x))) =
        ∑ A : MatrixSpace p q, if A ∈ s then matrixFourierCoeff f A ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      by_cases hA : A ∈ s
      · simp only [hA, ite_true]
        rw [show (fun x => f x * (matrixFourierCoeff f A * matrixCharacter A x)) =
            fun x => matrixFourierCoeff f A * (f x * matrixCharacter A x) by
          funext x
          ring]
        rw [Probability.avg_mul_left]
        change matrixFourierCoeff f A * matrixFourierCoeff f A = _
        ring
      · simp [hA, Probability.avg_const]
    _ = projectionEnergy s f := by simp [projectionEnergy]

/-- Parseval identifies the second moment with that same energy. -/
theorem projection_second_moment {p q : ℕ} (s : Finset (MatrixSpace p q))
    (f : MatrixSpace p q → ℝ) :
    Probability.avg (fun x => projection s f x ^ 2) = projectionEnergy s f := by
  classical
  rw [matrixFourier_parseval]
  change (∑ A, matrixFourierCoeff
    (fun x => ∑ B ∈ s, matrixFourierCoeff f B * matrixCharacter B x) A ^ 2) = _
  simp [matrixFourierCoeff_finset_characterSum, projectionEnergy]

/-- Equation (3.3), before Parseval: the square has the signed additive
convolution coefficients. Both frequencies stay inside their output fiber. -/
theorem projection_square_fourierCoeff {p q : ℕ} (s : Finset (MatrixSpace p q))
    (f : MatrixSpace p q → ℝ) (X : MatrixSpace p q) :
    matrixFourierCoeff (fun x => projection s f x ^ 2) X =
      ∑ A ∈ s, ∑ B ∈ s, if A + B = X then
        matrixFourierCoeff f A * matrixFourierCoeff f B else 0 := by
  classical
  let c := fun A => if A ∈ s then matrixFourierCoeff f A else 0
  have hexpansion : (fun x => projection s f x ^ 2) = fun x =>
      ∑ A : MatrixSpace p q, ∑ B : MatrixSpace p q,
        (c A * c B) * matrixCharacter (A + B) x := by
    funext x
    have hprojection : projection s f x =
        ∑ A : MatrixSpace p q, c A * matrixCharacter A x := by
      simp [projection, c]
    rw [hprojection, pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A _
    apply Finset.sum_congr rfl
    intro B _
    rw [matrixCharacter_add]
    ring
  rw [hexpansion, matrixFourierCoeff_sum]
  simp_rw [matrixFourierCoeff_sum, matrixFourierCoeff_const_mul,
    matrixFourierCoeff_character]
  have hterm (A B : MatrixSpace p q) :
      c A * c B * (if A + B = X then 1 else 0) =
        if A ∈ s then if B ∈ s then if A + B = X then
          matrixFourierCoeff f A * matrixFourierCoeff f B else 0 else 0 else 0 := by
    by_cases hA : A ∈ s <;> by_cases hB : B ∈ s <;>
      by_cases hX : A + B = X <;> simp [c, hA, hB, hX]
  simp_rw [hterm]
  simp [Finset.sum_ite_irrel]

/-- Equation (3.3): the fourth moment is squared mass of the signed
convolution, with the output frequency summed only after squaring. -/
theorem projection_fourth_moment {p q : ℕ} (s : Finset (MatrixSpace p q))
    (f : MatrixSpace p q → ℝ) :
    Probability.avg (fun x => projection s f x ^ 4) =
      ∑ X : MatrixSpace p q, (∑ A ∈ s, ∑ B ∈ s, if A + B = X then
        matrixFourierCoeff f A * matrixFourierCoeff f B else 0) ^ 2 := by
  rw [show (fun x => projection s f x ^ 4) =
      fun x => (projection s f x ^ 2) ^ 2 by
    funext x
    ring]
  rw [matrixFourier_parseval]
  simp_rw [projection_square_fourierCoeff]

/-- Lemma 1: energy gives a large signed value, with no sign-alignment input. -/
theorem exists_projection_ge_energy_div_mean {p q : ℕ}
    (s : Finset (MatrixSpace p q)) (f : MatrixSpace p q → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hmean : 0 < Probability.avg f) :
    ∃ x, projectionEnergy s f / Probability.avg f ≤ projection s f x := by
  classical
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ
    (projection s f) Finset.univ_nonempty
  refine ⟨x, (div_le_iff₀ hmean).2 ?_⟩
  calc
    projectionEnergy s f = Probability.avg (fun y => f y * projection s f y) :=
      (projection_correlation s f).symm
    _ ≤ Probability.avg (fun y => projection s f x * f y) := by
      apply Probability.avg_le_avg
      intro y
      rw [mul_comm (projection s f x)]
      exact mul_le_mul_of_nonneg_left (hx y (Finset.mem_univ y)) (hf y)
    _ = projection s f x * Probability.avg f := Probability.avg_mul_left _ _

/-- The sharper bounded-kurtosis branch: cancel the energy before using its
lower bound. Every projection identity is proved for the actual Fourier sum. -/
theorem projection_density_lower_bound {p q : ℕ}
    (s : Finset (MatrixSpace p q)) (S : MatrixSpace p q → Bool) (kappa C : ℝ)
    (hkappa : 0 < kappa) (hmean : 0 < Probability.avg (Probability.boolIndicator S))
    (henergy : kappa * Probability.avg (Probability.boolIndicator S) ≤
      projectionEnergy s (Probability.boolIndicator S))
    (hfourth : Probability.avg (fun x => projection s (Probability.boolIndicator S) x ^ 4) ≤
      C * projectionEnergy s (Probability.boolIndicator S) ^ 2)
    (hC : 0 < C) :
    kappa ^ 2 / C ≤ Probability.avg (Probability.boolIndicator S) := by
  let mu := Probability.avg (Probability.boolIndicator S)
  let W := projectionEnergy s (Probability.boolIndicator S)
  have hW : 0 < W := lt_of_lt_of_le (mul_pos hkappa hmean) henergy
  have hholder := Probability.avg_boolIndicator_mul_pow_four_le S
    (projection s (Probability.boolIndicator S))
  rw [projection_correlation] at hholder
  have hbound : W ^ 4 ≤ mu ^ 3 * (C * W ^ 2) :=
    hholder.trans (mul_le_mul_of_nonneg_left hfourth (pow_nonneg hmean.le 3))
  have hcancel : W ^ 2 ≤ C * mu ^ 3 := by
    apply le_of_mul_le_mul_right (a := W ^ 2) _ (sq_pos_of_pos hW)
    nlinarith only [hbound]
  have hlower : (kappa * mu) ^ 2 ≤ W ^ 2 :=
    pow_le_pow_left₀ (mul_pos hkappa hmean).le henergy 2
  apply (div_le_iff₀ hC).2
  apply le_of_mul_le_mul_right (a := mu ^ 2) _ (sq_pos_of_pos hmean)
  nlinarith only [hlower, hcancel]

end Grassmann.BilinearForms
