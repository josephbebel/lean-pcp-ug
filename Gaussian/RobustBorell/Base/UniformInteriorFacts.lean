import Gaussian.NoiseOp.Interval
import Gaussian.OU.Basic

/-!
# Range facts for the Ornstein–Uhlenbeck semigroup

The semigroup `P_t` preserves pointwise bounds `a ≤ f ≤ b`, and under a uniform interior bound
`ε ≤ f ≤ 1 - ε` the function `P_t f` takes values in `(0,1)`.
-/

namespace Gaussian.RobustBorell

open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- If `f` is pointwise in `[a,b]`, then `P_t f` is pointwise in `[a,b]`. -/
lemma ornsteinUhlenbeck'_mem_Icc
    (t : ℝ) (f : (Fin n → ℝ) → ℝ) (a b : ℝ)
    (hf : ∀ x, a ≤ f x ∧ f x ≤ b) (hf_meas : Measurable f) (x : Fin n → ℝ) :
    a ≤ ornsteinUhlenbeck' n t f x ∧ ornsteinUhlenbeck' n t f x ≤ b := by
  simpa [ornsteinUhlenbeck'] using
    (Gaussian.gaussianNoiseOp_mem_Icc (n := n) (ρ := Real.exp (-t)) (f := f)
      (a := a) (b := b) hf hf_meas x)

/-- If `ε ≤ f ≤ 1 - ε` pointwise with `ε > 0`, then `0 < f < 1` pointwise. -/
lemma strictInterior_of_uniformInterior
    (f : (Fin n → ℝ) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    ∀ x, 0 < f x ∧ f x < 1 := by
  intro x
  have hx := hf_uniform_interior x
  constructor
  · exact lt_of_lt_of_le hε hx.1
  · have : f x ≤ 1 - ε := hx.2
    linarith

lemma uniformInterior_eps_lt_one {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) : ε < 1 := by
  linarith

lemma uniformInterior_one_sub_pos {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) : 0 < 1 - ε := by
  linarith

lemma uniformInterior_one_sub_lt_one {ε : ℝ} (hε : 0 < ε) : 1 - ε < 1 := by
  linarith

/-- Under a uniform interior bound on `f`, `P_t f` takes values in `(0,1)`. -/
lemma ornsteinUhlenbeck'_mem_Ioo_of_uniformInterior
    (t : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (ε : ℝ) (hε : 0 < ε)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1 := by
  intro x
  have hx :=
    ornsteinUhlenbeck'_mem_Icc (n := n) (t := t) (f := f) (a := ε) (b := 1 - ε)
      (hf := hf_uniform_interior) (hf_meas := hf_meas) x
  refine ⟨?_, ?_⟩
  · exact lt_of_lt_of_le hε hx.1
  · exact lt_of_le_of_lt hx.2 (uniformInterior_one_sub_lt_one hε)

end

end Gaussian.RobustBorell
