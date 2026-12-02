import Gaussian.OU.Differentiation.Block

namespace Gaussian.RobustBorell

open scoped BigOperators
open Classical

/-!
# Coordinate second derivatives and the norm of `iteratedFDeriv`

The Ornstein–Uhlenbeck (OU) generator and polynomial-growth lemmas give bounds in terms of the
operator norm `‖iteratedFDeriv ℝ 2 g x‖`, while the Bakry–Ledoux computations use the coordinate
second derivatives `gradient' (fun y => gradient' g y i) x j`.

This file shows that each coordinate second derivative is bounded by the operator norm, and
deduces coordinate Hessian bounds from polynomial growth bounds on `iteratedFDeriv ℝ 2 g`.
-/

section

variable {n : ℕ}

/-- Mixed second coordinate derivative is controlled by the operator norm of `iteratedFDeriv`. -/
lemma norm_gradient_gradient_le_norm_iteratedFDeriv
    (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ 2 g) (x : Fin n → ℝ) (i j : Fin n) :
    ‖gradient' (fun y => gradient' g y i) x j‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ := by
  -- Rewrite the coordinate second derivative as a bilinear `iteratedFDeriv` evaluation.
  have hEq :
      gradient' (fun y => gradient' g y i) x j =
        iteratedFDeriv ℝ 2 g x ![(Pi.single j (1 : ℝ) : Fin n → ℝ), (Pi.single i (1 : ℝ) : Fin n → ℝ)] :=
    gradient_gradient_eq_iteratedFDeriv_mixed (n := n) g hg x i j
  -- The basis vectors `Pi.single _ 1` have norm `1`.
  have hsingle_norm (k : Fin n) : ‖(Pi.single k (1 : ℝ) : Fin n → ℝ)‖ = (1 : ℝ) := by
    have h :=
      (Pi.norm_single (ι := Fin n) (G := fun _ : Fin n => ℝ) (i := k) (y := (1 : ℝ)) :
        ‖(Pi.single k (1 : ℝ) : Fin n → ℝ)‖ = ‖(1 : ℝ)‖)
    simpa using h
  -- Apply `le_opNorm` with the input `![e_j, e_i]`.
  have hle :
      ‖iteratedFDeriv ℝ 2 g x
            ![(Pi.single j (1 : ℝ) : Fin n → ℝ), (Pi.single i (1 : ℝ) : Fin n → ℝ)]‖ ≤
        ‖iteratedFDeriv ℝ 2 g x‖ *
          ∏ k : Fin 2,
            ‖(![(Pi.single j (1 : ℝ) : Fin n → ℝ), (Pi.single i (1 : ℝ) : Fin n → ℝ)] :
                  Fin 2 → (Fin n → ℝ)) k‖ :=
    ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 g x) _
  -- The product over `Fin 2` is `‖e_j‖ * ‖e_i‖ = 1`.
  have hprod :
      (∏ k : Fin 2,
            ‖(![(Pi.single j (1 : ℝ) : Fin n → ℝ), (Pi.single i (1 : ℝ) : Fin n → ℝ)] :
                  Fin 2 → (Fin n → ℝ)) k‖) = (1 : ℝ) := by
    simp [hsingle_norm]
  simpa [hEq, hprod, mul_one] using hle

/-- A polynomial growth bound `‖iteratedFDeriv ℝ 2 g x‖ ≤ C (1 + ‖x‖^m)` gives the same bound on
every coordinate second derivative of `g`. -/
lemma norm_gradient_gradient_le_of_iteratedFDeriv_bound
    {g : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    {C m : ℝ} (hC : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C * (1 + ‖x‖ ^ m))
    (i j : Fin n) (x : Fin n → ℝ) :
    ‖gradient' (fun y => gradient' g y i) x j‖ ≤ C * (1 + ‖x‖ ^ m) :=
  (norm_gradient_gradient_le_norm_iteratedFDeriv (n := n) g hg x i j).trans (hC x)

end

end Gaussian.RobustBorell
