import Gaussian.RobustBorell.Halfspace.FirstCoordOU

/-!
# Ornstein–Uhlenbeck smoothing of a first-coordinate half-space, scaled form

The form `P_t 1_{x_1 ≥ e^{-t}b}(x) = Φ((x_1 - b) / √(e^{2t} - 1))` of
`ornsteinUhlenbeck_firstCoord_halfspace`, which is the normalization used by Mossel–Neeman.
-/

open Finset

namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- **Ornstein–Uhlenbeck semigroup on a first-coordinate half-space, scaled form.** For `n > 0`
and `t > 0`, `P_t 1_{x_1 ≥ e^{-t}b}(x) = Φ((x_1 - b) / √(e^{2t} - 1))`. -/
lemma ornsteinUhlenbeck_firstCoord_halfspace' (n : ℕ) (hn : 0 < n) (t b : ℝ) (ht : 0 < t)
    (x : Fin n → ℝ) :
    let i₀ : Fin n := ⟨0, hn⟩
    let B : Set (Fin n → ℝ) := {y | y i₀ ≥ Real.exp (-t) * b}
    ornsteinUhlenbeck' n t (setIndicator' B) x =
    stdNormalCDF ((x i₀ - b) / Real.sqrt (Real.exp (2*t) - 1)) := by
  intro i₀ B
  -- `ornsteinUhlenbeck_firstCoord_halfspace` with c = e^{-t}b; it remains to show
  have h := ornsteinUhlenbeck_firstCoord_halfspace n hn t (Real.exp (-t) * b) ht x
  simp only at h
  rw [h]
  -- (e^{-t}x_0 - e^{-t}b) / √(1-e^{-2t}) = (x_0 - b) / √(e^{2t}-1)
  congr 1
  -- √(1-e^{-2t}) = e^{-t}√(e^{2t}-1)
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have hexpt_pos : 0 < Real.exp t := Real.exp_pos _
  have hexp2t_pos : 0 < Real.exp (2*t) := Real.exp_pos _
  have h_denom_pos : 0 < Real.exp (2*t) - 1 := by
    have h1 : 1 < Real.exp (2*t) := by
      rw [Real.one_lt_exp_iff]
      linarith
    linarith
  have h_one_minus_pos : 0 < 1 - Real.exp (-2*t) := by
    have h1 : Real.exp (-2*t) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    linarith
  -- Identity: 1 - e^{-2t} = (e^{2t} - 1) / e^{2t}
  have h_identity : 1 - Real.exp (-2*t) = (Real.exp (2*t) - 1) / Real.exp (2*t) := by
    have h_ne : Real.exp (2*t) ≠ 0 := ne_of_gt hexp2t_pos
    field_simp
    rw [Real.exp_neg]
    field_simp
  -- Therefore √(1-e^{-2t}) = √(e^{2t}-1) / e^t
  have h_sqrt_exp2t : Real.sqrt (Real.exp (2*t)) = Real.exp t := by
    rw [← Real.sqrt_sq (le_of_lt hexpt_pos)]
    congr 1
    rw [sq, ← Real.exp_add]
    ring_nf
  have h_sqrt_identity : Real.sqrt (1 - Real.exp (-2*t)) =
      Real.sqrt (Real.exp (2*t) - 1) / Real.exp t := by
    rw [h_identity]
    rw [Real.sqrt_div (le_of_lt h_denom_pos)]
    rw [h_sqrt_exp2t]
  rw [h_sqrt_identity]
  have h_sqrt_pos : 0 < Real.sqrt (Real.exp (2*t) - 1) := Real.sqrt_pos.mpr h_denom_pos
  have h_sqrt_ne : Real.sqrt (Real.exp (2*t) - 1) ≠ 0 := ne_of_gt h_sqrt_pos
  have hexpt_ne : Real.exp t ≠ 0 := ne_of_gt hexpt_pos
  field_simp
  -- e^{-t} * x i₀ * e^t - e^{-t} * b * e^t = x i₀ - b
  simp only [i₀]
  ring_nf
  rw [Real.exp_neg]
  field_simp

end Gaussian.RobustBorell
