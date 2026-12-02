import Gaussian.RobustBorell.Slope.PoincareBridge
import Gaussian.RobustBorell.Halfspace.AffineOU

/-!
# OU-smoothed halfspaces are CDFs of affine functions

This file proves the form of the Ornstein–Uhlenbeck (OU) halfspace formula used in Section 6 of
Mossel–Neeman, *Robust optimality of Gaussian noise stability*: for a halfspace
`B = {y | ⟨a,y⟩ ≥ b}` with `a ≠ 0` and `t > 0`, the smoothed indicator `P_t 1_B` is
`x ↦ Φ(⟨a',x⟩ - b')` with `‖a'‖₂ = k_t t`. The proof rewrites the general OU halfspace formula
`ornsteinUhlenbeck_general_halfspace`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc


/--
For `t > 0` and a nonzero normal `a` (`∑ i, (a i)^2 > 0`), the OU-smoothed halfspace indicator
`P_t 1_{⟨a,y⟩ ≥ b}` equals `x ↦ Φ(⟨a',x⟩ - b')` for some `a'`, `b'` with
`slopeNorm a' = k_t t`.

This is the form used in Section 6 of the paper, which also assumes the normal is nonzero; for
`a = 0` the smoothed indicator is constant.
-/
lemma ornsteinUhlenbeck'_gaussianIndicator_halfspace_eq_stdNormalCDF_affine
    (t : ℝ) (ht : 0 < t)
    (a : Fin n → ℝ) (b : ℝ) (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2) :
    ∃ (a' : Fin n → ℝ) (b' : ℝ),
      slopeNorm (n := n) a' = k_t t ∧
      (fun x : Fin n → ℝ =>
          ornsteinUhlenbeck' n t
              (gaussianIndicator ({y | ∑ i : Fin n, a i * y i ≥ b} : Set (Fin n → ℝ))) x) =
        (fun x : Fin n → ℝ => stdNormalCDF (∑ i : Fin n, a' i * x i - b')) := by
  classical

  let σ : ℝ := Real.sqrt (∑ i : Fin n, (a i) ^ 2)
  have hσ_ne : σ ≠ 0 := by
    have : 0 < σ := by
      simpa [σ] using Real.sqrt_pos.2 hσ_pos
    exact ne_of_gt this

  let denom : ℝ := σ * Real.sqrt (1 - Real.exp (-(2 * t)))
  have hdenom_pos : 0 < denom := by
    have hσ_pos' : 0 < σ := by
      simpa [σ] using Real.sqrt_pos.2 hσ_pos
    have hsqrt_pos : 0 < Real.sqrt (1 - Real.exp (-2 * t)) :=
      sqrt_one_sub_exp_neg_two_t_pos t ht
    have hsqrt_pos' : 0 < Real.sqrt (1 - Real.exp (-(2 * t))) := by
      simpa using hsqrt_pos
    simpa [denom] using mul_pos hσ_pos' hsqrt_pos'
  have hdenom_ne : denom ≠ 0 := ne_of_gt hdenom_pos

  let a' : Fin n → ℝ := fun i => (Real.exp (-t) / denom) * a i
  let b' : ℝ := b / denom

  have ha'_norm : slopeNorm (n := n) a' = k_t t := by
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, (a i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hfrac_nonneg : 0 ≤ Real.exp (-t) / denom :=
      div_nonneg (Real.exp_nonneg _) (le_of_lt hdenom_pos)
    have hsum' :
        (∑ i : Fin n, (a' i) ^ 2) =
          (Real.exp (-t) / denom) ^ 2 * (∑ i : Fin n, (a i) ^ 2) := by
      classical
      -- Pointwise: `(c*a_i)^2 = c^2 * a_i^2`, then pull out `c^2`.
      calc
        (∑ i : Fin n, (a' i) ^ 2) = ∑ i : Fin n, ((Real.exp (-t) / denom) ^ 2 * (a i) ^ 2) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp [a', pow_two, mul_assoc, mul_left_comm, mul_comm]
        _ = (Real.exp (-t) / denom) ^ 2 * (∑ i : Fin n, (a i) ^ 2) := by
          -- `a * ∑ f = ∑ (a * f)` with `a := c^2`.
          symm
          simpa using (Finset.mul_sum (s := (Finset.univ : Finset (Fin n)))
            (f := fun i : Fin n => (a i) ^ 2) (a := (Real.exp (-t) / denom) ^ 2))

    have hnorm :
        slopeNorm (n := n) a' =
          |Real.exp (-t) / denom| * Real.sqrt (∑ i : Fin n, (a i) ^ 2) := by
      -- `sqrt (c^2 * S) = |c| * sqrt S`.
      have h1 :
          slopeNorm (n := n) a' =
            Real.sqrt ((Real.exp (-t) / denom) ^ 2 * (∑ i : Fin n, (a i) ^ 2)) := by
        simp [slopeNorm, hsum']
      have h2 :
          Real.sqrt ((Real.exp (-t) / denom) ^ 2 * (∑ i : Fin n, (a i) ^ 2)) =
            Real.sqrt ((Real.exp (-t) / denom) ^ 2) * Real.sqrt (∑ i : Fin n, (a i) ^ 2) := by
        have hc2 : 0 ≤ (Real.exp (-t) / denom) ^ 2 := by
          exact sq_nonneg _
        simpa using (Real.sqrt_mul hc2 (∑ i : Fin n, (a i) ^ 2))
      -- `sqrt (c^2) = |c|`.
      calc
        slopeNorm (n := n) a' =
            Real.sqrt ((Real.exp (-t) / denom) ^ 2 * (∑ i : Fin n, (a i) ^ 2)) := h1
        _ = Real.sqrt ((Real.exp (-t) / denom) ^ 2) * Real.sqrt (∑ i : Fin n, (a i) ^ 2) := h2
        _ = |Real.exp (-t) / denom| * Real.sqrt (∑ i : Fin n, (a i) ^ 2) := by
            simp [Real.sqrt_sq_eq_abs]

    calc
      slopeNorm (n := n) a' = (Real.exp (-t) / denom) * Real.sqrt (∑ i : Fin n, (a i) ^ 2) := by
        simp [hnorm, abs_of_nonneg hfrac_nonneg]
      _ = Real.exp (-t) / Real.sqrt (1 - Real.exp (-2 * t)) := by
        -- Cancel `σ = sqrt(∑ a_i^2)` from `denom = σ * sqrt(...)`.
        have hsqrt : Real.sqrt (∑ i : Fin n, (a i) ^ 2) = σ := by
          simp [σ]
        -- Rearrange to `σ * exp(-t) / (σ * sqrt(...))`.
        calc
          (Real.exp (-t) / denom) * Real.sqrt (∑ i : Fin n, (a i) ^ 2)
              = (Real.sqrt (∑ i : Fin n, (a i) ^ 2) * Real.exp (-t)) / denom := by
                  simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
          _ = (σ * Real.exp (-t)) / (σ * Real.sqrt (1 - Real.exp (-2 * t))) := by
                  simp [denom, hsqrt]
          _ = Real.exp (-t) / Real.sqrt (1 - Real.exp (-2 * t)) := by
                  -- `σ * a / (σ * b) = a / b`.
                  simpa using
                    (mul_div_mul_left (c := σ) (a := Real.exp (-t))
                      (b := Real.sqrt (1 - Real.exp (-2 * t))) hσ_ne)
      _ = k_t t := exp_neg_div_sqrt_one_sub_exp_neg_two_eq_k_t t ht

  refine ⟨a', b', ha'_norm, ?_⟩
  funext x
  have h_formula :=
    ornsteinUhlenbeck_general_halfspace (n := n) (t := t) (ht := ht) (a := a) (b := b)
      (hσ_pos := hσ_pos) (x := x)

  have hsum :
      (∑ i : Fin n, a i * (Real.exp (-t) * x i)) =
        Real.exp (-t) * (∑ i : Fin n, a i * x i) := by
    classical
    calc
      (∑ i : Fin n, a i * (Real.exp (-t) * x i)) =
          ∑ i : Fin n, a i * Real.exp (-t) * x i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
      _ = Real.exp (-t) * (∑ i : Fin n, a i * x i) := by
            -- `∑ (a_i * ρ * x_i) = ρ * ∑ (a_i * x_i)`
            rw [Finset.mul_sum]
            congr 1
            ext i
            ring

  have hsum' :
      (∑ i : Fin n, a' i * x i) = (Real.exp (-t) / denom) * (∑ i : Fin n, a i * x i) := by
    classical
    -- Pointwise: `a' i * x i = (c * a i) * x i = c * (a i * x i)`, then pull out `c`.
    calc
      (∑ i : Fin n, a' i * x i) = ∑ i : Fin n, (Real.exp (-t) / denom) * (a i * x i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp [a', mul_assoc, mul_left_comm, mul_comm]
      _ = (Real.exp (-t) / denom) * (∑ i : Fin n, a i * x i) := by
        -- `a * ∑ f = ∑ (a * f)`.
        rw [Finset.mul_sum]

  have harg :
      ((∑ i : Fin n, a i * (Real.exp (-t) * x i) - b) /
          (Real.sqrt (∑ i : Fin n, (a i) ^ 2) * Real.sqrt (1 - Real.exp (-(2 * t))))) =
        (∑ i : Fin n, a' i * x i - b') := by
    have hsqrt : Real.sqrt (∑ i : Fin n, (a i) ^ 2) = σ := by
      simp [σ]
    -- Rewrite the denominator as `denom`.
    have hdenom :
        Real.sqrt (∑ i : Fin n, (a i) ^ 2) * Real.sqrt (1 - Real.exp (-(2 * t))) = denom := by
      simp [denom, hsqrt]
    -- Simplify by rewriting numerator/denominator, then distribute division.
    calc
      ((∑ i : Fin n, a i * (Real.exp (-t) * x i) - b) /
          (Real.sqrt (∑ i : Fin n, (a i) ^ 2) * Real.sqrt (1 - Real.exp (-(2 * t)))))
          = ((Real.exp (-t) * (∑ i : Fin n, a i * x i) - b) / denom) := by
              simp [hsum, hdenom]
      _ = (Real.exp (-t) * (∑ i : Fin n, a i * x i)) / denom - b / denom := by
              simp [sub_div]
      _ = ((Real.exp (-t) / denom) * (∑ i : Fin n, a i * x i)) - b / denom := by
              simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      _ = (∑ i : Fin n, a' i * x i) - b / denom := by
              simp [hsum']
      _ = (∑ i : Fin n, a' i * x i - b') := by
              simp [b', sub_eq_add_neg, add_comm]

  simpa [gaussianIndicator, setIndicator', harg] using h_formula

/-- The case `∑ i, (a i)^2 = 1` of
`ornsteinUhlenbeck'_gaussianIndicator_halfspace_eq_stdNormalCDF_affine`. -/
lemma ornsteinUhlenbeck'_gaussianIndicator_halfspace_eq_stdNormalCDF_affine_of_sum_sq_eq_one
    (t : ℝ) (ht : 0 < t)
    (a : Fin n → ℝ) (b : ℝ) (ha_norm : (∑ i : Fin n, (a i) ^ 2) = 1) :
    ∃ (a' : Fin n → ℝ) (b' : ℝ),
      slopeNorm (n := n) a' = k_t t ∧
      (fun x : Fin n → ℝ =>
          ornsteinUhlenbeck' n t
              (gaussianIndicator ({y | ∑ i : Fin n, a i * y i ≥ b} : Set (Fin n → ℝ))) x) =
        (fun x : Fin n → ℝ => stdNormalCDF (∑ i : Fin n, a' i * x i - b')) := by
  have hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2 := by
    simp [ha_norm]
  exact ornsteinUhlenbeck'_gaussianIndicator_halfspace_eq_stdNormalCDF_affine (n := n)
    (t := t) (ht := ht) (a := a) (b := b) hσ_pos

end OneFunc

end

end Gaussian.RobustBorell
