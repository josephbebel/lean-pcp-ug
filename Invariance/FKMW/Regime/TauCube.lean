import Mathlib.Basic.Real.Basic

/-!
# The cube-influence bound `τcubeCCC2016`

`τcubeCCC2016 n p d τslice` is a uniform bound on the `p`-biased cube influences of the harmonic
extension of a degree-`d` slice function whose slice influences are all at most `τslice`. It is an
explicit affine function of `τslice`.
-/

namespace Invariance.FKMW

noncomputable section

section

section

/-- The cube-influence bound obtained from a slice-influence bound `τslice`:
`A τslice + 4dB / (p(1-p)(n - d))`, where `B = 1 + 4d²/(p(1-p)n)` and
`A = 2nB / (p(1-p)(n - d))`. -/
noncomputable def τcubeCCC2016 (n : ℕ) (p : ℝ) (d : ℕ) (τslice : ℝ) : ℝ :=
  ((2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
        (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))) * τslice +
    ((2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
        ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2))

end

end

end

end Invariance.FKMW
