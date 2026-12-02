import Mathlib.Basic.Real.Basic
import Slice.Basic
open Finset

/-!
# Indicator monomials

The indicator monomial `indicatorMonomial I S = ∏_{i ∈ I} 1_{i ∈ S}`, equal to 1 if `I ⊆ S` and 0
otherwise.
-/

noncomputable section

namespace Slice


variable {n m k : ℕ} [DecidableEq (Fin n)]

/-- The indicator monomial `indicatorMonomial I S = ∏_{i ∈ I} 1_{i ∈ S}`, which is `1` if
`I ⊆ S` and `0` otherwise. -/
def indicatorMonomial {m k : ℕ} (I : Finset (Fin m)) : Slice m k → ℝ :=
  fun S => if I ⊆ S.val then 1 else 0

end Slice
