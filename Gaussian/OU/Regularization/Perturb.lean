import Gaussian.OU.Smoothness.ThirdGrowth

/-!
# The affine perturbation `epsPerturb`

`epsPerturb ε f = ε + (1 - 2ε) f` preserves measurability and boundedness; these are the
hypotheses needed for the regularization `regularize ε t f = P_t (epsPerturb ε f)`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior

/-- Measurability of `epsPerturb ε f`. -/
lemma measurable_epsPerturb_of_measurable
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} (ε : ℝ) (hf_meas : Measurable f) :
    Measurable (epsPerturb (n := n) ε f) := by
  unfold epsPerturb
  exact measurable_const.add (measurable_const.mul hf_meas)

/-- Boundedness of `epsPerturb ε f` from boundedness of `f`. -/
lemma bdd_epsPerturb_of_bdd
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (ε : ℝ) (hf_bdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) :
    ∃ M : ℝ, ∀ y, |epsPerturb (n := n) ε f y| ≤ M := by
  obtain ⟨M, hM⟩ := hf_bdd
  refine ⟨|ε| + |1 - 2 * ε| * M + 1, ?_⟩
  intro y
  unfold epsPerturb
  have h1 : |f y| ≤ M := by
    simpa [Real.norm_eq_abs] using hM y
  calc
    |ε + (1 - 2 * ε) * f y|
        ≤ |ε| + |(1 - 2 * ε) * f y| := abs_add_le _ _
    _ = |ε| + |1 - 2 * ε| * |f y| := by rw [abs_mul]
    _ ≤ |ε| + |1 - 2 * ε| * M := by gcongr
    _ ≤ |ε| + |1 - 2 * ε| * M + 1 := by linarith

/-- Measurability and boundedness of `epsPerturb ε f`, the input to
`regularize ε t f = P_t (epsPerturb ε f)`. -/
lemma epsPerturb_measurable_bdd
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (ε : ℝ) (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) :
    Measurable (epsPerturb (n := n) ε f) ∧
      (∃ M : ℝ, ∀ y, |epsPerturb (n := n) ε f y| ≤ M) := by
  exact ⟨measurable_epsPerturb_of_measurable ε hf_meas, bdd_epsPerturb_of_bdd ε hf_bdd⟩

end Regularization

end
end Gaussian
