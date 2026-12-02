import UniqueGames.ConstantRegime.Coordinates.Concrete.ExactCanonicalWolff

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.Soundness.UnconditionalVerifier

Bounded-degree `C^3` primitive invariance from the corrected real-chain Wolff route.

The theorem below has no additional analytic hypothesis. It supplies primitive invariance,
not an unconditional verifier theorem: the proposed verifier implication through exact-canonical
endpoint identification is invalid for the corrected real-basis chain.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem mooUniformQaryBoundedDegreeC3Primitive_unconditional
    {q : ℕ} [NeZero q] :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  exact
    mooUniformQaryBoundedDegreeC3Primitive_of_realChainBlockBound_wolff (q := q)

end

end UniqueGames.ConstantRegime
