import UniqueGames.LongCodeMOO.RealChain.MixedBasis

/-!
# UniqueGames.ConstantRegime.RealChain.Basis.SumCore

Low-level definition of the mixed discrete/Gaussian basis sum for the corrected real chain.

This definition is used both by the tensorized `(2,3,η)` layer and by the lower split/reindexing
files, so it lives below the tensorized reduction stack.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

def longCodePaperRealChainBasisSumC
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : ℕ)
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℂ :=
  Finset.sum s (fun β => c β * longCodePaperRealChainBasisC (q := q) (R := R) k β x y)

end

end UniqueGames.ConstantRegime
