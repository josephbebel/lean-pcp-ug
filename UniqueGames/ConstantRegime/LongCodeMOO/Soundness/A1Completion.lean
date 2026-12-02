import UniqueGames.ConstantRegime.RealChain.Endgame.WeightedStabilityWolff

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.Soundness.A1Completion

Bounded-degree `C^3` primitive invariance theorem (`A1`) from
the stronger MOO analytic package.

The theorem provides:

* for every low-influence bounded function, there is a Gaussian witness `W`;
* every bounded-third-derivative test function compares against `W` with the MOO paper error.

The real-part-only paper-coordinate route does not establish the full downstream target
`MooUniformQaryC3InvarianceTarget`: it discards imaginary mass from the complex local
coefficients. The corrected real-chain Wolff theorem below supplies primitive invariance.

The stronger repo-level target `MooUniformQaryC3InvarianceTarget` still includes a separate
full-noise realization requirement. That requirement is downstream of `A1` and is not bundled
into this file.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- The corrected real-chain Wolff route proves the bounded-degree
uniform-`q` `C^3` invariance theorem at the primitive witness level. -/
theorem mooUniformQaryBoundedDegreeC3Primitive_wolff
    {q : ℕ} [NeZero q] :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  exact
    mooUniformQaryThirdDerivInvariancePrimitive_of_realChainWeightedHypercontractive_wolff
      (q := q)

end

end UniqueGames.ConstantRegime
