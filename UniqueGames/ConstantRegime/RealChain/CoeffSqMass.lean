import UniqueGames.LongCodeMOO.RealChain.Model

/-!
# UniqueGames.ConstantRegime.RealChain.CoeffSqMass

Low-level coefficient square-mass for the corrected real-basis replacement chain.

This quantity only depends on the active-coordinate coefficient family, so it belongs below the
weighted Parseval and cubic-reduction layers.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

def longCodePaperRealChainCoeffSqMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℝ :=
  ∑ u : LongCodePaperRealCoord q,
    (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u) ^ (2 : ℕ)

end

end UniqueGames.ConstantRegime
