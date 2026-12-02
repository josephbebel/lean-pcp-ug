import Gaussian.OU.Basic
import Gaussian.NoiseOp.L2Contraction

/-!
# Pointwise Jensen estimates for the noise and Ornstein–Uhlenbeck operators

For the Gaussian noise operator `T_ρ` and the Ornstein–Uhlenbeck semigroup `P_t = T_{e^{-t}}`,
this file proves the pointwise bounds `|T_ρ f| ≤ T_ρ |f|` and, for bounded measurable `f`,
`(T_ρ f)² ≤ T_ρ (f²)`, together with their `P_t` versions.
-/

namespace Gaussian

open _root_.MeasureTheory Gaussian

noncomputable section

lemma abs_gaussianNoiseOp_le_gaussianNoiseOp_abs
    {n : ℕ} (ρ : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    |gaussianNoiseOp n ρ f x| ≤ gaussianNoiseOp n ρ (fun y => |f y|) x := by
  unfold gaussianNoiseOp
  exact MeasureTheory.abs_integral_le_integral_abs

lemma abs_ornsteinUhlenbeck'_le_ornsteinUhlenbeck'_abs
    {n : ℕ} (t : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    |ornsteinUhlenbeck' n t f x| ≤ ornsteinUhlenbeck' n t (fun y => |f y|) x := by
  unfold ornsteinUhlenbeck'
  simpa using abs_gaussianNoiseOp_le_gaussianNoiseOp_abs
    (n := n) (ρ := Real.exp (-t)) f x

lemma sq_gaussianNoiseOp_le_gaussianNoiseOp_sq_of_bdd
    {n : ℕ} (ρ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (x : Fin n → ℝ) :
    (gaussianNoiseOp n ρ f x) ^ (2 : ℕ) ≤
      gaussianNoiseOp n ρ (fun y => (f y) ^ (2 : ℕ)) x := by
  let μg := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let h : (Fin n → ℝ) → ℝ := fun z =>
    f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)
  have hh_meas : Measurable h := by
    apply hf_meas.comp
    refine Measurable.of_eval (fun i => ?_)
    exact (measurable_const.mul measurable_const).add
      (measurable_const.mul (measurable_pi_apply i))
  have hh_bdd : ∃ M, ∀ z, |h z| ≤ M := by
    rcases hf_bdd with ⟨M, hM⟩
    exact ⟨M, fun z => hM _⟩
  have hcs :=
    Gaussian.NoiseOp.sq_integral_le_integral_sq_of_bdd (μ := μg) (h := h) hh_meas hh_bdd
  simpa [gaussianNoiseOp, μg, h] using hcs

lemma sq_ornsteinUhlenbeck'_le_ornsteinUhlenbeck'_sq_of_bdd
    {n : ℕ} (t : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (x : Fin n → ℝ) :
    (ornsteinUhlenbeck' n t f x) ^ (2 : ℕ) ≤
      ornsteinUhlenbeck' n t (fun y => (f y) ^ (2 : ℕ)) x := by
  unfold ornsteinUhlenbeck'
  simpa using sq_gaussianNoiseOp_le_gaussianNoiseOp_sq_of_bdd
    (n := n) (ρ := Real.exp (-t)) f hf_meas hf_bdd x

end

end Gaussian
