import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Uniform third-derivative bound

The predicate `MooUniformThirdDerivBound Ψ M`: `Ψ` is `C^3` with `|Ψ'''| ≤ M` everywhere. It is
the test-function class of the `C^3` invariance statements for the long-code test. It is kept
in its own file so that statements about primitive Gaussian witnesses can use it without
importing the rest of the `C^3` development.
-/

namespace UniqueGames
section

/-- `Ψ` is `C^3` and its third derivative is bounded by `M` everywhere. -/
def MooUniformThirdDerivBound (Ψ : ℝ → ℝ) (M : ℝ) : Prop :=
  ContDiff ℝ 3 Ψ ∧ ∀ t : ℝ, |iteratedDeriv 3 Ψ t| ≤ M

end
end UniqueGames
