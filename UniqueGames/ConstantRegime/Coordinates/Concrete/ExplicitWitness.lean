import UniqueGames.ConstantRegime.Coordinates.Concrete.CanonicalWitness
import UniqueGames.ConstantRegime.Coordinates.Concrete.IncrementReduction

/-!
# UniqueGames.ConstantRegime.Coordinates.Concrete.ExplicitWitness

Explicit-witness consequences of the concrete paper-coordinate route.

`UniqueGames.LongCodeMOO.MixedPrefix.OneCoord.Obstruction` shows that active `L²`
saturation forces the low-degree influence to vanish. The results here instead assume concrete
increment realization, cubic control, and a local averaged bound to derive explicit single-swap
and fixed-`ρ` canonical consequences. They do not identify the endpoint of the corrected
real-basis chain with the explicit canonical Gaussian polynomial; `ExactCanonicalWolff`
records the primitive invariance consequence of that distinct route.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem mooUniformQarySingleSwapAtExplicitWitness_of_concreteAveraged
    {q : ℕ} [NeZero q]
    (hrealize : MooUniformQaryPaperCoordinateConcreteIncrementExistence q)
    (hcubic : MooUniformQaryPaperCoordinateConcreteCombinedCubicBound q)
    (hlocal : MooUniformQaryPaperCoordinateConcreteLocalAveragedBound q) :
    MooUniformQarySingleSwapAtExplicitWitness q := by
  exact mooUniformQarySingleSwapAtExplicitWitness_of_concreteIncrementExistence
    (q := q) hrealize hcubic hlocal

theorem mooUniformQaryExactCanonicalUpgrade_of_concreteAveraged
    {q : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hrealize : MooUniformQaryPaperCoordinateConcreteIncrementExistence q)
    (hcubic : MooUniformQaryPaperCoordinateConcreteCombinedCubicBound q)
    (hlocal : MooUniformQaryPaperCoordinateConcreteLocalAveragedBound q) :
    MooUniformQaryExactCanonicalUpgrade q ρ := by
  exact
    mooUniformQaryExactCanonicalUpgrade_of_singleSwapAtExplicitWitness
      (q := q) ρ hρ
      (mooUniformQarySingleSwapAtExplicitWitness_of_concreteAveraged
        (q := q) hrealize hcubic hlocal)

theorem mooUniformQarySingleSwapAtExplicitWitness_of_concreteAveragedPackage
    {q : ℕ} [NeZero q]
    (hpack : MooUniformQaryPaperCoordinateConcreteAveragedPackage q) :
    MooUniformQarySingleSwapAtExplicitWitness q := by
  rcases hpack with ⟨hrealize, _, hcubic, hlocal⟩
  exact mooUniformQarySingleSwapAtExplicitWitness_of_concreteAveraged
    (q := q) hrealize hcubic hlocal

theorem mooUniformQaryExactCanonicalUpgrade_of_concreteAveragedPackage
    {q : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hpack : MooUniformQaryPaperCoordinateConcreteAveragedPackage q) :
    MooUniformQaryExactCanonicalUpgrade q ρ := by
  rcases hpack with ⟨hrealize, _, hcubic, hlocal⟩
  exact mooUniformQaryExactCanonicalUpgrade_of_concreteAveraged
    (q := q) ρ hρ hrealize hcubic hlocal

end

end UniqueGames.ConstantRegime
