import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Gaussian.Isoperimetry.GaussianIntegrability
import Gaussian.Hermite.BaseCase
import Gaussian.Hermite.Multi
import Gaussian.Hermite.Orthogonal
open Finset

/-!
# Multivariate Hermite polynomials

This module imports the unnormalized multivariate Hermite polynomials
`hermiteMulti α x = ∏ᵢ hermite (α i) (x i)` and the univariate Gaussian orthogonality results. It
adds no declarations.

## Related results in separate modules

* `Gaussian.Hermite.Multi.Orthogonal`: `hermiteMulti_orthogonal` gives
  `∫ H_α · H_β dγⁿ = δ_{α,β} · ∏ᵢ (αᵢ)!`. The unnormalized family is orthogonal; dividing by the
  square root of this factorial product gives the orthonormal normalization.
* `Gaussian.Hermite.Multi.Gradient`: `gradient_hermiteMulti` gives `∂ᵢ H_α = αᵢ · H_{α - eᵢ}` for
  this unnormalized convention.
* `Gaussian.Hermite.Multi.Index`: `multiDegree α = ∑ᵢ αᵢ`.

These modules are not imported here.
-/

namespace Gaussian

namespace Hermite

open BigOperators Real MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal InnerProductSpace

noncomputable section

variable {n : ℕ}





















end

end Hermite

end Gaussian
