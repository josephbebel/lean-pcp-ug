import Probability.Average.Basic
import Mathlib.Basic.Real.Basic
import Slice.CoordIndicator
import Slice.Lp.L2Inner
import Slice.MeanCoordIndicator
import Slice.Profile.PsiEigen

/-!
# Degree-1 projection on the slice

The degree-1 projection `f^{=1}` of a function on `Slice n m` onto the span of the centered
coordinate indicators `ψ_i`, given by an explicit pseudoinverse formula for their Gram matrix,
together with the parameter `θ' = (m-1)/(n-1)` and the spectral gap `n / (m(n-m))` of the
Johnson walk.
-/

open Finset

namespace Slice

open BigOperators Real Slice

variable {n m : ℕ}

/--
The parameter `θ' = (m-1)/(n-1)`: the density of the slice that remains after fixing one
coordinate of a point of `Slice n m` to `1`.
-/
noncomputable def thetaPrime (n m : ℕ) : ℝ := (m - 1 : ℝ) / (n - 1 : ℝ)



/-! ## Spectral Decomposition -/


/--
The spectral gap (Poincaré constant) of the Johnson walk on `Slice n m`:
`gap = n / (m(n-m))`, which equals `1 - λ₁` for the degree-1 eigenvalue `λ₁ = lambda1 n m`
(`spectralGap_eq`).
-/
noncomputable def spectralGap (n m : ℕ) : ℝ :=
  (n : ℝ) / ((m : ℝ) * (n - m : ℝ))

lemma spectralGap_eq (n m : ℕ) :
    spectralGap n m = 1 - lambda1 n m := by
  unfold spectralGap lambda1
  ring

/--
Degree-1 projection of a function onto span{ψ_i}.

For any function f, the degree-1 part is:
  f^{=1} = ∑_i c_i · ψ_i

where the coefficients c_i solve the Gram matrix system:
  ∑_i c_i ⟨ψ_i, ψ_j⟩ = ⟨f, ψ_j⟩ for all j

The Gram matrix has special structure:
  G_{ii} = m(n-m)/n² (diagonal)
  G_{ij} = -m(n-m)/(n²(n-1)) (off-diagonal)

This is a singular matrix (since ∑_i ψ_i = 0), but the system is solvable
because ∑_i ⟨f, ψ_i⟩ = 0 always holds.

The solution is: c_i = [n(n-1)/(m(n-m))] · ⟨f, ψ_i⟩, obtained from the pseudoinverse of
the Gram matrix: the coefficient n(n-1)/(m(n-m)) is 1/(σ² - τ), where
σ² - τ = m(n-m)/(n(n-1)) is the difference of the diagonal and off-diagonal entries.
-/
noncomputable def degree1Projection : (Slice n m → ℝ) → (Slice n m → ℝ) :=
  fun f S =>
    let coeff := (n : ℝ) * (n - 1 : ℝ) / ((m : ℝ) * (n - m : ℝ))
    coeff * ∑ i : Fin n, l2Inner f (centeredCoordIndicator i) * centeredCoordIndicator i S

notation f "^{=1}" => degree1Projection f

/--
The degree-1 part of a function lies in span{ψ_i}: there exist coefficients c_i such that
f^{=1} = ∑_i c_i · ψ_i. This is immediate from the definition of `degree1Projection`.
-/
lemma degree1_in_span (f : Slice n m → ℝ) :
    ∃ c : Fin n → ℝ, ∀ S, (f^{=1}) S = ∑ i : Fin n, c i * centeredCoordIndicator i S := by
  -- The coefficients are given by c_i = coeff · ⟨f, ψ_i⟩
  let coeff := (n : ℝ) * (n - 1 : ℝ) / ((m : ℝ) * (n - m : ℝ))
  use fun i => coeff * l2Inner f (centeredCoordIndicator i)
  intro S
  unfold degree1Projection
  simp only [coeff]
  rw [Finset.mul_sum]
  congr 1
  ext i
  ring

end Slice
