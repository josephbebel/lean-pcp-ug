import Gaussian.Anticoncentration.CarberyWright.Moment

/-!
# Constants for Carbery–Wright Gaussian anti-concentration

This module fixes the universal constant `cwConst` of the Gaussian small-ball bound.  It is
used by `Gaussian.Anticoncentration.CarberyWright.Basic` (the full small-ball bound) and
`Gaussian.Anticoncentration.CarberyWright.Localization` (the case of degree `≥ 2`), and is
enlarged to at least `100` so that the affine case `d = 1` also holds with it.

The underlying constant comes from `exists_gaussian_secondMoment_smallBall_constant`
(`Gaussian.Anticoncentration.CarberyWright.Moment`), which rests on the univariate
Proposition 2 of Carbery–Wright and on `kls_exponential_localization` (Theorem 2.7 of
Kannan–Lovász–Simonovits), itself proved from `exponential_needle_localization` (a
Fradelizi–Guédon type localization).
-/

namespace Gaussian

noncomputable section

section

namespace CarberyWright

/-- The universal Carbery–Wright constant: the constant of
`exists_gaussian_secondMoment_smallBall_constant`, enlarged to at least `100` so that the
explicit affine case also holds with it. -/
noncomputable def cwConst : ℝ :=
  max 100 (Classical.choose exists_gaussian_secondMoment_smallBall_constant)

lemma hundred_le_cwConst : (100 : ℝ) ≤ cwConst := by
  exact le_max_left _ _

lemma cwConst_nonneg : 0 ≤ cwConst := by
  exact le_trans (by norm_num) hundred_le_cwConst

lemma one_le_cwConst : (1 : ℝ) ≤ cwConst := by
  exact le_trans (by norm_num) hundred_le_cwConst

end CarberyWright

end

end

end Gaussian
