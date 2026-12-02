import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.Outer
import Probability.FDist.Uniform
import Games.Projection.Edge.Basic

/-!
# Edge-sampled projection-game bridge for affine projection outers

This file converts an affine projection outer instance to an edge-sampled projection game without
revealing the hidden incidence index to either prover.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionOuter

variable {q D : ℕ} [NeZero q] (G : AffineProjectionOuter q D)

/-- The honest edge-sampled projection game associated to an affine projection outer instance.

The verifier samples an incidence `(u,k)`, sends only `G.edgeVertex u k` to the right-vertex
prover and `u` to the left-vertex prover, and checks the affine projection carried by the hidden
incidence. -/
def toEdgeProjectionGame [Nonempty G.U] [NeZero D] :
    Games.EdgeProjectionGame
      G.V G.U
      (AffineLabelSpace q G.b)
      (AffineLabelSpace q G.a)
      (G.U × Fin D) :=
  { q := Probability.FDist.uniform (G.U × Fin D)
    left := fun uk => G.edgeVertex uk.1 uk.2
    right := fun uk => uk.1
    proj := fun uk => (G.proj uk.1 uk.2).eval }

/-- The edge-game win probability of a deterministic labeling strategy is exactly the ordinary
uniform satisfied-edge fraction of the affine projection outer. -/
theorem toEdgeProjectionGame_winProb_eq_value [Nonempty G.U] [NeZero D]
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    (G.toEdgeProjectionGame).winProb (labV, labU) = G.value labU labV := by
  classical
  unfold toEdgeProjectionGame
  unfold Games.EdgeProjectionGame.winProb
  rw [Probability.FDist.uniform_prob_eq_average_indicator]
  unfold AffineProjectionOuter.value Probability.avg AffineProjectionOuter.edgeSatisfied
    Games.EdgeProjectionGame.wins
  congr 1
  refine Finset.sum_congr rfl ?_
  intro uk _huk
  by_cases h :
      (G.proj uk.1 uk.2).eval (labU uk.1) = labV (G.edgeVertex uk.1 uk.2)
  · simp [h]
  · have h' :
        ¬ labV (G.edgeVertex uk.1 uk.2) = (G.proj uk.1 uk.2).eval (labU uk.1) := by
      intro hsymm
      exact h hsymm.symm
    simp [h, h']

/-- Ordinary affine projection outer soundness bounds the value of the associated edge-sampled
projection game. -/
theorem toEdgeProjectionGame_value_le_of_ordinarySound [Nonempty G.U] [NeZero D]
    {s : ℝ}
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    (G.toEdgeProjectionGame).value ≤ s := by
  classical
  refine Games.EdgeProjectionGame.value_le_of_forall_strategy
    (G := G.toEdgeProjectionGame) ?_
  intro σ
  rw [G.toEdgeProjectionGame_winProb_eq_value σ.2 σ.1]
  exact hSound σ.2 σ.1

end AffineProjectionOuter

end

end UniqueGames.ConstantRegime
