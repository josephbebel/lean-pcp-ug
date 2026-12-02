import Slice.Basic
import Probability.Average.Basic
open Finset

/-!
# Dictator and aligned star functions

The dictator `dictator j` and the aligned star `alignedStar μ j θ` on the Johnson slice, in a
module with few imports.
-/

namespace Slice
section

open BigOperators

variable {n r : ℕ}

/--
The dictator function at coordinate `j` on the Johnson slice: `1` if `j ∈ S`, and `0` otherwise.
-/
def _root_.Slice.UniqueTester.dictator (j : Fin n) : Slice n r → ℝ :=
  fun S => if j ∈ S.val then 1 else 0
open Slice.UniqueTester

/--
The aligned star function `Star_μ^{(j)}` with target mean `μ` at coordinate `j`.

It is the convex combination `λ·1 + (1-λ)·dictator j` with mixing parameter
`λ = (μ - θ)/(1 - θ)`; when `θ = r/n` is the mean of `dictator j`, the mean of the result is `μ`.
-/
noncomputable def _root_.Slice.UniqueTester.alignedStar (μ : ℝ) (j : Fin n) (θ : ℝ) : Slice n r → ℝ :=
  let lambda := (μ - θ) / (1 - θ)
  fun S => lambda + (1 - lambda) * dictator j S

end
end Slice
