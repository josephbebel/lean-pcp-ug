import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripConditional

/-! CSF (F): weight the conditional estimate by the actual row energy. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- Complete conditioning preserves the actual mean, including zero dimensions. -/
theorem tensorSubmoduleProjection_avg {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ) :
    Probability.avg (tensorSubmoduleProjection H f) = Probability.avg f := by
  rw [← tensorFourierCoeff_zero, tensorFourierCoeff_tensorSubmoduleProjection]
  simp [tensorFourierCoeff_zero]

/-- Self-adjointness moves the intact conditional square onto its measurable weight. -/
theorem tensorSubmoduleProjection_selfAdjoint {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (f g : TensorSpace p q r → ℝ) :
    Probability.avg (fun x => tensorSubmoduleProjection H f x * g x) =
      Probability.avg (fun x => f x * tensorSubmoduleProjection H g x) := by
  simp_rw [mul_comm (tensorSubmoduleProjection H f _) (g _)]
  rw [tensorSubmoduleProjection_correlation, tensorSubmoduleProjection_correlation]
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- The zero-frequency conditional projection is the constant mean. -/
theorem tensorSubmoduleProjection_bot {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (x) :
    tensorSubmoduleProjection ⊥ f x = Probability.avg f := by
  unfold tensorSubmoduleProjection
  have hz (d : (⊥ : Submodule F2 (TensorSpace p q r))) : d.val = 0 := d.property
  simp only [hz, tensorFourierCoeff_zero]
  simp [tensorCharacter, matrixCharacter]

/-- Distinct actual singleton row spaces give independent conditional functions. -/
theorem tensorRowProjection_independent {p q r : ℕ}
    (a a' : NonzeroVector p) (haa' : a ≠ a') (f g : TensorSpace p q r → ℝ) :
    Probability.avg (fun x => tensorSubmoduleProjection (tensorStrip a.val 0) f x *
      tensorSubmoduleProjection (tensorStrip a'.val 0) g x) = Probability.avg f * Probability.avg g := by
  rw [tensorSubmoduleProjection_selfAdjoint]
  simp_rw [tensorSubmoduleProjection_inter, tensorStrip_row_inf_row a a' haa',
    tensorSubmoduleProjection_bot]
  simp_rw [mul_comm (f _) (Probability.avg g)]
  rw [Probability.avg_mul_left, mul_comm]

/-- The complete sum of conditioned row means is exactly the centered frame mass. -/
theorem tensorCenteredRowEnergy_sum_avg {p q r : ℕ} (f : TensorSpace p q r → ℝ) :
    (∑ a : NonzeroVector p, Probability.avg (tensorCenteredRowEnergy a f)) =
      Probability.avg (tensorCenteredSquareFunction f) := by
  unfold tensorCenteredRowEnergy tensorCenteredSquareFunction
  simp_rw [tensorSubmoduleProjection_avg]
  rw [Probability.avg_sum_comm]

/-- Off-diagonal row correlations cost the square of the genuine total mass. -/
theorem tensorCenteredRowEnergy_sum_second_moment_le {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) :
    Probability.avg (fun x => (∑ a : NonzeroVector p, tensorCenteredRowEnergy a f x)^2) ≤
      (∑ a : NonzeroVector p, Probability.avg (fun x => tensorCenteredRowEnergy a f x ^ 2)) +
      Probability.avg (tensorCenteredSquareFunction f)^2 := by
  let V := fun a : NonzeroVector p => tensorCenteredRowEnergy a f
  have hpair (a b : NonzeroVector p) : Probability.avg (fun x => V a x * V b x) ≤
      (if a = b then Probability.avg (fun x => V a x ^ 2) else 0) + Probability.avg (V a) * Probability.avg (V b) := by
    by_cases hab : a = b
    · subst b
      simp only [ite_true, ← pow_two]
      linarith only [sq_nonneg (Probability.avg (V a))]
    · rw [ite_eq_right hab]
      dsimp [V, tensorCenteredRowEnergy]
      rw [tensorRowProjection_independent a b hab,
        tensorSubmoduleProjection_avg, tensorSubmoduleProjection_avg, zero_add]
  have hs := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hpair a b))
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum, ← Finset.sum_mul] at hs
  have hleft : Probability.avg (fun x => (∑ a, V a x)^2) =
      ∑ a, ∑ b, Probability.avg (fun x => V a x * V b x) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Probability.avg_sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Probability.avg_sum_comm]
    simp only [mul_comm]
  rw [hleft]
  change _ ≤ (∑ a, Probability.avg (fun x => V a x ^ 2)) + _
  rw [← tensorCenteredRowEnergy_sum_avg f, pow_two]
  exact hs

/-- CSF (F), before the scalar rank-one fourth moment is applied. -/
theorem tensorCenteredRowEnergy_weighted_le {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (Delta : ℝ) (hrow : ∀ (a : NonzeroVector p) x,
      tensorFiberDensity (tensorStrip a.val 0) f x ≤ Delta) :
    (∑ a : NonzeroVector p, Probability.avg (fun x => tensorCenteredRowEnergy a f x ^ 2)) ≤
      4 * Delta * Probability.avg (tensorCenteredSquareFunction f) +
      Probability.avg (tensorCenteredSquareFunction f)^2 +
      4 * Probability.avg (fun x => tensorColumnRankOneProjection f x ^ 4) := by
  let V := fun a : NonzeroVector p => tensorCenteredRowEnergy a f
  let Q := tensorColumnRankOneProjection f
  have hv (a : NonzeroVector p) (x) : 0 ≤ V a x :=
    tensorSubmoduleProjection_nonneg _ _ (fun y => Finset.sum_nonneg (fun b _ => sq_nonneg _)) x
  have hfix (a : NonzeroVector p) (x) :
      tensorSubmoduleProjection (tensorStrip a.val 0) (V a) x = V a x :=
    tensorSubmoduleProjection_nested _ _ le_rfl _ x
  have hpoint (a : NonzeroVector p) (x) : V a x ^ 2 ≤
      2 * Delta * V a x + 2 * (V a x *
        tensorSubmoduleProjection (tensorStrip a.val 0) (fun y => Q y ^ 2) x) := by
    have he := tensorCenteredRowEnergy_le_conditional_rankOne a f hf x
    have hd := hrow a x
    rw [← tensorSubmoduleProjection_eq_fiberDensity] at hd
    dsimp [V, Q]
    nlinarith only [he, hd, hv a x]
  have hweighted (a : NonzeroVector p) : Probability.avg (fun x => V a x ^ 2) ≤
      2 * Delta * Probability.avg (V a) + 2 * Probability.avg (fun x => Q x ^ 2 * V a x) := by
    have h := Probability.avg_le_avg (hpoint a)
    rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left] at h
    have hc : Probability.avg (fun x => V a x *
        tensorSubmoduleProjection (tensorStrip a.val 0) (fun y => Q y ^ 2) x) =
        Probability.avg (fun x => Q x ^ 2 * V a x) := by
      rw [← tensorSubmoduleProjection_selfAdjoint]
      simp_rw [hfix, mul_comm (V a _) (Q _ ^ 2)]
    rw [hc] at h
    exact h
  have hs := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hweighted a)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    tensorCenteredRowEnergy_sum_avg] at hs
  have hcross : (∑ a, Probability.avg (fun x => Q x ^ 2 * V a x)) =
      Probability.avg (fun x => Q x ^ 2 * ∑ a, V a x) := by
    simp_rw [Finset.mul_sum]
    rw [Probability.avg_sum_comm]
  rw [hcross] at hs
  have hy := Probability.avg_le_avg (fun x : TensorSpace p q r =>
    show 2 * (Q x ^ 2 * ∑ a, V a x) ≤
      (1 / 2 : ℝ) * (∑ a, V a x)^2 + 2 * Q x ^ 4 by
        nlinarith only [sq_nonneg ((∑ a, V a x) - 2 * Q x ^ 2)])
  rw [Probability.avg_mul_left, Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left] at hy
  have hsecond := tensorCenteredRowEnergy_sum_second_moment_le f
  dsimp [V, Q] at hs hy
  nlinarith only [hs, hy, hsecond]

end Grassmann.BilinearForms
