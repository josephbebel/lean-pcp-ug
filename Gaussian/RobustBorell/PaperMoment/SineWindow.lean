import Gaussian.RobustBorell.PaperMoment.BranchBounds
import Gaussian.RobustBorell.TimeReversal.PowerBounds

/-!
# borell.tex endgame: power bounds for the paper-moment witnesses (θ-window)

This file is a work-in-progress toward the deterministic “small-scale” power bounds used in the final borell.tex
packaging:

* on the compact window `θ ∈ [sin(ε/2), sin ε]` with `ε < 1/4`,
* and on the small-scale branch `X := δ / √(1 - θ) ≤ 1`,

we bound the named paper-faithful Section 6 witnesses

* `section6_paperSameTimeWitnessKminMixed_paper`, and
* `section6_paperSmallSWitnessKminMixed_paper`

by a uniform `C(ε) * X^(1/2 - 2ε)` form.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BorellTexUniform

namespace WitnessPower

/-!
## Helper: window bounds for `θ`
-/

lemma theta_le_quarter_of_mem_window
    {ε θ : ℝ}
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ))
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε)) :
    θ ≤ (1 / 4 : ℝ) := by
  have hθ_le_eps : θ ≤ ε :=
    RobustBorell.BorellTexUniform.WitnessPower.theta_le_eps_of_mem_window hε hθ
  exact le_trans hθ_le_eps (le_of_lt hε_lt)

/-!
## The same-time witness: `εcloseTR`

We bound the *paper-faithful* same-time witness by `C(ε) * X^(1/2 - 2ε)` on `X ≤ 1`.
-/

/-! The earlier proof attempt is preserved verbatim in
docs/comment-cleanup/proposed-archives/PaperMomentWitnessPowerBounds-51-145.txt.
See the active declarations and mathematical diagnosis in this module. -/

end WitnessPower

end BorellTexUniform

end

end Gaussian
