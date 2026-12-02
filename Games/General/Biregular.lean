import Games.General.Rectangle

/-!
# Question marginals and bi-regularity

The verifier of a two-prover game induces a marginal distribution on each prover's question.  A
game played on a *bi-regular* bipartite constraint graph is exactly one whose two question
marginals are uniform, and that is how bi-regularity is recorded here: as the statement that the
mass of `S ⊆ X` under Alice's marginal equals its density `|S| / |X|`, and likewise for Bob.

In the fortification arguments bi-regularity converts "one side of the rectangle is sparse" into
"the rectangle carries little mass" (`IsBiregular.rectMass_lt`), which bounds the contribution
of the small rectangles in the parallel-repetition induction of
Bhangale–Saptharishi–Varma–Venkat, *On fortification of projection games* (arXiv:1504.05556,
Lemma C.1).
-/

namespace Games

open scoped BigOperators

noncomputable section

namespace Game

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The mass of `S ⊆ X` under Alice's question marginal. -/
def leftMass (G : Game X Y A B) (S : Finset X) : ℝ :=
  G.q.prob (fun xy => xy.1 ∈ S)

/-- The mass of `T ⊆ Y` under Bob's question marginal. -/
def rightMass (G : Game X Y A B) (T : Finset Y) : ℝ :=
  G.q.prob (fun xy => xy.2 ∈ T)

theorem leftMass_nonneg (G : Game X Y A B) (S : Finset X) : 0 ≤ G.leftMass S :=
  G.q.prob_nonneg _

theorem rightMass_nonneg (G : Game X Y A B) (T : Finset Y) : 0 ≤ G.rightMass T :=
  G.q.prob_nonneg _

/-- A rectangle weighs no more than its left side. -/
theorem rectMass_le_leftMass (G : Game X Y A B) (S : Finset X) (T : Finset Y) :
    G.rectMass S T ≤ G.leftMass S := by
  classical
  refine G.q.prob_mono ?_
  rintro xy ⟨hx, -⟩
  exact hx

/-- A rectangle weighs no more than its right side. -/
theorem rectMass_le_rightMass (G : Game X Y A B) (S : Finset X) (T : Finset Y) :
    G.rectMass S T ≤ G.rightMass T := by
  classical
  refine G.q.prob_mono ?_
  rintro xy ⟨-, hy⟩
  exact hy

/-- **Bi-regularity.**  Both question marginals are uniform, i.e. the marginal mass of a set of
questions is its density.  For a game played on a bipartite constraint graph this is precisely
bi-regularity of the graph. -/
structure IsBiregular (G : Game X Y A B) : Prop where
  /-- Alice's question marginal is uniform. -/
  left : ∀ S : Finset X, G.leftMass S = (S.dens : ℝ)
  /-- Bob's question marginal is uniform. -/
  right : ∀ T : Finset Y, G.rightMass T = (T.dens : ℝ)

/-- **Small rectangles are light.**  If a rectangle fails to be `δ`-large then, in a bi-regular
game, it carries mass strictly less than `δ`. -/
theorem IsBiregular.rectMass_lt {G : Game X Y A B} (hG : G.IsBiregular) {δ : ℝ}
    {S : Finset X} {T : Finset Y} (hsmall : ¬ IsLargeRect (X := X) (Y := Y) δ S T) :
    G.rectMass S T < δ := by
  classical
  rw [IsLargeRect, not_and_or, not_le, not_le] at hsmall
  rcases hsmall with hS | hT
  · calc
      G.rectMass S T ≤ G.leftMass S := G.rectMass_le_leftMass S T
      _ = (S.dens : ℝ) := hG.left S
      _ < δ := hS
  · calc
      G.rectMass S T ≤ G.rightMass T := G.rectMass_le_rightMass S T
      _ = (T.dens : ℝ) := hG.right T
      _ < δ := hT

end Game

end

end Games
