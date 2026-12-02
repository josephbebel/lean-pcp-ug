import Hardness.BhangaleKhot.Emitter.Shape
import Hardness.BhangaleKhot.Emitter.Params
import Hardness.BhangaleKhot.Emitter.Value

/-!
# The folded-game emitter presents the folded game

The three facts about `foldedMult` used in the proof of `foldedEmitterGap`
(`Hardness.BhangaleKhot.Emitter.Main`), for parameters `Good Pa` and an instance with a
legitimate `k`-tuple:

* `foldedMult_total_pos`: the total multiplicity is positive, so `foldedMult = foldedCore`;
* `foldedMult_no`: every value bound for `ThreeLin.foldedGame` is a value bound for the emitted
  game;
* `foldedMult_yes`: a removal certificate for the folded game (an assignment satisfying every
  edge outside a small-mass set of classes) is a `StrongYesA` certificate for the emitted game.

All three rest on one dictionary: valid edge slots are in bijection with the folded game's valid
good edges, with multiplicity `K · edgeWeight` for one constant `K > 0`, class numbers in
bijection with the classes met by those edges, and the emitted constraint equal to the folded
constraint read through per-class alphabet bijections.
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin UniqueGames.ConstantRegime

open scoped BigOperators

variable (Pa : Params) (hP : Good Pa) (I : BundledThreeLin)
  (hne : (legitTuples I.inst Pa.k).Nonempty)

/-- **The total multiplicity is positive** on an instance with a legitimate tuple. -/
theorem foldedMult_total_pos (hP : Good Pa) (hne : (legitTuples I.inst Pa.k).Nonempty) : 0 < ∑ q : Fin (nE Pa I), multE Pa I q := by
  exact total_pos hP hne

/-- **NO transfer.**  If every assignment of the folded game `G Pa hP I hne` has value at most
`γ`, so does every assignment of the emitted game `foldedMult Pa I`. -/
theorem foldedMult_no {γ : ℝ} (hG : ∀ c : (G Pa hP I hne).Assignment, (G Pa hP I hne).value c ≤ γ) :
    ∀ c, (foldedMult Pa I).toWeighted.game.value c ≤ γ := by
  rw [foldedMult_eq hP hne]
  intro c
  rw [value_pull hP hne]
  exact hG _

open Classical in
/-- **YES transfer.**  If `c` satisfies every edge of the folded game whose left class is not
`Bad`, and the edges with a `Bad` left class have total weight at most `δ`, then the emitted game
`foldedMult Pa I` satisfies `StrongYesA` at deficiency `δ`: some labeling accepts every edge
outside a set of A-vertices of mass at most `δ`. -/
theorem foldedMult_yes (c : (G Pa hP I hne).Assignment)
    (Bad : FoldedVertex I.regular.thin Pa.k (Pa.e + 1) → Prop) {δ : ℝ}
    (hmass : ∑ x ∈ (G Pa hP I hne).edges.filter (fun x => Bad ((G Pa hP I hne).left x)),
      (G Pa hP I hne).weight x ≤ δ)
    (hsat : ∀ x ∈ (G Pa hP I hne).edges, ¬ Bad ((G Pa hP I hne).left x) →
      (G Pa hP I hne).Satisfies c x) :
    StrongYesA (foldedMult Pa I) δ := by
  rw [foldedMult_eq hP hne]
  exact strongYes_push hP hne _ c Bad hmass hsat

end Hardness.BhangaleKhot.Poly.FE
