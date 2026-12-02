import UniqueGames.ConstantRegime.Coordinates.Reduction
import UniqueGames.LongCodeMOO.MixedPrefix.Chain

/-!
# UniqueGames.ConstantRegime.Coordinates.Concrete.ChainWitness

Concrete witness for the corrected paper-style chain interface.

The chain interface only asks for endpoints and increment bookkeeping.  The existing concrete
sequence `longCodeMixedPrefixTestAverage` already provides such a chain, so this file closes
the chain side of the corrected frontier.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem mooUniformQaryPaperCoordinateChain_concrete
    {q : ℕ} [NeZero q] :
    MooUniformQaryPaperCoordinateChain q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ
  refine ⟨longCodeMixedPrefixTestAverage (q := q) (R := R) γ d h Ψ,
    fun i =>
      longCodeMixedPrefixTestAverage (q := q) (R := R) γ d h Ψ (i.1 + 1) -
        longCodeMixedPrefixTestAverage (q := q) (R := R) γ d h Ψ i.1,
    ?_, ?_, ?_⟩
  · simp
  · simp
  · intro k hk
    simp

end

end UniqueGames.ConstantRegime
