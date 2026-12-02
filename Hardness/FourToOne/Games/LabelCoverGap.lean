import Hardness.FourToOne.Games.LabelCoverDefs
import CslibFrontier.Computability.Complexity.Classes.Promise.Basic

/-!
# The `d`-to-one Label Cover promise

Separating the value thresholds supplies the disjointness proof for CSLib
Frontier's promise type. This applies to perfect completeness and to general
completeness and soundness gaps.
-/

namespace Hardness.FourToOne

open UniqueGames.DKKMS Cslib.Complexity

theorem gapDToOne_disjoint {d r : ℕ} {c s : ℝ} (hsc : s < c) :
    Disjoint {G | GapDToOneYes d r c G} {G | GapDToOneNo d r s G} := by
  rw [Set.disjoint_left]
  rintro G ⟨_, _, a, ha⟩ ⟨_, _, hno⟩
  exact hsc.not_ge (ha.trans (hno a))

/-- The bounded-alphabet `d`-to-one Label Cover promise. -/
def dToOneGap (d r : ℕ) (c s : ℝ) (hsc : s < c) : PromiseProblem BundledGame where
  yes := {G | GapDToOneYes d r c G}
  no := {G | GapDToOneNo d r s G}
  disjoint := gapDToOne_disjoint hsc

/-- The perfect-completeness target promise for 4-to-1 Label Cover. -/
abbrev fourToOneGap (r : ℕ) (s : ℝ) (hs : s < 1) : PromiseProblem BundledGame :=
  dToOneGap 4 r 1 s hs

end Hardness.FourToOne
