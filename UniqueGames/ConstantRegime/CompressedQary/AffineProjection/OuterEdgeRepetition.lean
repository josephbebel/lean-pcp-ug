import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.OuterEdgeBridge
import Games.Rao.Edge.Statements
import Games.Rao.Theorem4Sharp

/-!
# Parallel repetition bridge for affine projection outers

This file keeps the Rao parallel-repetition theorem import separate from the basic conversion of
affine projection outers to edge-sampled projection games.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace AffineProjectionOuter

variable {q D : ℕ} [NeZero q] (G : AffineProjectionOuter q D)

/--
Ordinary affine projection outer soundness feeds the honest edge-sampled parallel-repetition
surface.  This is the non-lossy replacement for trying to encode the hidden incidence index into a
visible prover question.
-/
theorem toEdgeProjectionGame_parallel_repetition_large_of_ordinarySound
    [Nonempty G.U] [NeZero D]
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ 1 - ε)
    (hn : Games.Rao.largeEnoughForRao ε n) :
    ((G.toEdgeProjectionGame).parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  classical
  exact Games.EdgeProjectionGame.parallel_repetition_large
    (G := G.toEdgeProjectionGame) hε0 hε1
    (G.toEdgeProjectionGame_value_le_of_ordinarySound hSound)
    hn

/--
The sharp all-`n` Rao theorem applied to the honest edge-sampled game associated to an affine
projection outer.
-/
theorem toEdgeProjectionGame_parallel_repetition_theorem4_sharp_real_exp_of_ordinarySound
    [Nonempty G.U] [NeZero D]
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ 1 - ε) :
    ((G.toEdgeProjectionGame).parallelRepeat n).value ≤
      (1 - ε / 2) ^
        (Games.Rao.raoTheorem4SharpRealAlpha * ε * (n : ℝ)) := by
  classical
  exact Games.EdgeProjectionGame.parallel_repetition_theorem4_sharp_real_exp
    (G := G.toEdgeProjectionGame) n hε0
    (G.toEdgeProjectionGame_value_le_of_ordinarySound hSound)

end AffineProjectionOuter

end

end UniqueGames.ConstantRegime
