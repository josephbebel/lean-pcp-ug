import Slice.Johnson.DegreeProj
import Slice.Basic

/-!
# Degree truncation on the slice

The projection `degreeTruncate d` onto the spectral components of degree at most `d`.
-/

namespace Slice

/--
Degree truncation: the sum of the spectral components of `f` of degree at most `d`,
`degreeTruncate d f = ∑_{d' ≤ min(d, t)} f^{=d'}` with `t = min(r, n - r)`.
-/
noncomputable def degreeTruncate {n r : ℕ} (d : ℕ) (f : Slice n r → ℝ) : Slice n r → ℝ :=
  let t := Nat.min r (n - r)
  fun S => ∑ d' ∈ Finset.range (min d t + 1), (degreeProj d' f) S
end Slice
