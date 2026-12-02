import Gaussian.OU.Basic

/-!
# Continuity of the Ornstein–Uhlenbeck semigroup

For continuous `f` with `‖f‖ ≤ 1` and any `t`, `x ↦ P_t f x` is continuous.
-/

namespace Gaussian
open _root_.MeasureTheory

/-- For continuous `f` with `‖f‖ ≤ 1`, `x ↦ P_s f(x) = ∫ f(ρx + σz) dγ(z)` is continuous, by
dominated convergence with the constant bound `1`. -/
lemma ornsteinUhlenbeck'_continuous {n : ℕ} (s : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf_cont : Continuous f) (hf_bound : ∀ x, ‖f x‖ ≤ 1) :
    Continuous (fun x : Fin n → ℝ => ornsteinUhlenbeck' n s f x) := by
  unfold ornsteinUhlenbeck' gaussianNoiseOp
  -- The map x ↦ ∫ z, f(ρx + σz) dγ(z) where ρ = e^{-s}, σ = √(1-ρ²)
  let ρ := Real.exp (-s)
  let σ := Real.sqrt (1 - ρ^2)
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  -- Define F x z := f(ρx + σz)
  let F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x z => f (fun i => ρ * x i + σ * z i)
  -- Dominated convergence with the constant bound `1`
  apply MeasureTheory.continuous_of_dominated (F := F) (bound := fun _ => (1 : ℝ))
  · -- measurability of `F x`
    intro x
    apply Continuous.aestronglyMeasurable
    exact hf_cont.comp (continuous_pi fun i =>
      (continuous_const.mul continuous_const).add (continuous_const.mul (continuous_apply i)))
  · -- `‖F x z‖ ≤ 1`
    intro x
    apply ae_of_all
    intro z
    exact hf_bound _
  · -- the constant bound is integrable
    exact integrable_const (1 : ℝ)
  · -- continuity in `x` for each `z`
    apply ae_of_all
    intro z
    -- For each z, x ↦ f(ρx + σz) is continuous as composition of continuous functions
    exact hf_cont.comp (continuous_pi fun i =>
      (continuous_const.mul (continuous_apply i)).add continuous_const)

/-- The Ornstein–Uhlenbeck semigroup is continuous in its input; a restatement of
`ornsteinUhlenbeck'_continuous`. -/
lemma ornsteinUhlenbeck'_continuous_input {n : ℕ} (t : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf_cont : Continuous f) (hf_bound : ∀ x, ‖f x‖ ≤ 1) :
    Continuous (fun x : Fin n → ℝ => ornsteinUhlenbeck' n t f x) :=
  ornsteinUhlenbeck'_continuous t f hf_cont hf_bound
end Gaussian
