import UniqueGames.LongCodeMOO.Gaussian.Witness
import UniqueGames.LongCodeMOO.Core.ExplicitSingleSwap

/-!
# UniqueGames.ConstantRegime.Coordinates.Concrete.CanonicalWitness

Concrete bridges from the explicit single-swap route to the fixed-`ρ` canonical witness route.

For `0 ≤ ρ ≤ 1`, the explicit single-swap hypothesis implies the fixed-`ρ` canonical upgrade
via the primitive theorem at the explicit Gaussian witness.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem mooUniformQaryExactCanonicalUpgrade_of_singleSwapAtExplicitWitness
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hswap : MooUniformQarySingleSwapAtExplicitWitness q) :
    MooUniformQaryExactCanonicalUpgrade q ρ := by
  exact
    mooUniformQaryExactCanonicalUpgrade_of_explicitWitness
      (q := q) ρ hρ
      (mooUniformQaryPrimitiveAtExplicitWitness_of_singleSwapAtExplicitWitness
        (q := q) hswap)

/-!
Known false downstream claim:
the proposed wrapper

* `mooUniformQaryC3InvarianceTarget_of_singleSwapAtExplicitWitness`

is intentionally not provided here. Single-swap at the explicit witness gives the
fixed-`ρ` canonical upgrade above; it does not by itself give the stronger full-noise target
`MooUniformQaryC3InvarianceTarget`.
-/

end

end UniqueGames.ConstantRegime
