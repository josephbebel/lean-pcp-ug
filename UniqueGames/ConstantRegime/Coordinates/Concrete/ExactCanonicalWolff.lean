import UniqueGames.ConstantRegime.LongCodeMOO.Soundness.A1Completion

/-!
# UniqueGames.ConstantRegime.Coordinates.Concrete.ExactCanonicalWolff

Bounded-degree `C^3` primitive invariance from the real-chain Wolff bound.

The corrected real-basis chain does not identify its endpoint with the explicit canonical
Gaussian polynomial. This module provides the following consequence of the Wolff route,
without an additional theorem hypothesis:

* the bounded-degree `C^3` primitive invariance theorem.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem mooUniformQaryBoundedDegreeC3Primitive_of_realChainBlockBound_wolff
    {q : ℕ} [NeZero q] :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  exact
    mooUniformQaryBoundedDegreeC3Primitive_wolff (q := q)

end

end UniqueGames.ConstantRegime
