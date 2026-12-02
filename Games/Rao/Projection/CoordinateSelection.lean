import Games.Rao.Projection.MainLemma
import Games.Rao.Edge.Paper.FixedEventProductLaw

/-!
# Coordinate selection from Rao's main lemma

Rao's main lemma for projection games (Lemma 17 of Rao, *Parallel Repetition in Projection Games
and a Concentration Bound*, here `mainLemma_projection`) bounds the average over coordinates
`j ∉ S` of the probability of winning `j` given that `S` is won. This file deduces that some
coordinate `j ∉ S` has conditional win probability at most `1 - ε + 100β`, the form used in the
induction of Lemma 18.
-/

namespace Games.Rao

noncomputable section

section
open Probability Games.ProjectionGame

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq A]

/-- If fewer than all coordinates have been selected, the outside coordinate set is nonempty. -/
theorem _root_.Games.ProjectionGame.outside_nonempty_of_card_lt {n : ℕ} {S : Finset (Fin n)}
    (hcard : S.card < n) :
    ((Finset.univ : Finset (Fin n)) \ S).Nonempty := by
  have hcard' : S.card < (Finset.univ : Finset (Fin n)).card := by
    simpa [Fintype.card_fin] using hcard
  exact Finset.sdiff_nonempty_of_card_lt_card hcard'

/-- Coordinate-selection form of Rao's main lemma for projection games. If `val(G) ≤ 1 - ε`,
`β > 0`, some coordinate lies outside `S`, the number `m` of outside coordinates satisfies
`log₂(1 / (5β²)) / (2β²) ≤ m`, and `Pr[W_S] ≥ 2^{-β² m}`, then there is `j ∉ S` whose win
probability conditioned on `W_S` is at most `1 - ε + 100β`. -/
theorem _root_.Games.ProjectionGame.exists_coordinate_le_of_mainLemma
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    ∃ j : Fin n,
      j ∉ S ∧
        G.conditionedCoordinateWinProb n σ S hS j ≤ 1 - ε + 100 * β := by
  exact exists_outside_le_of_avgOutside_le
    (fun i => G.conditionedCoordinateWinProb n σ S hS i)
    hout
    (G.mainLemma_projection n σ S hval hβ hS hsize hdense)

/-- `exists_coordinate_le_of_mainLemma` with the hypothesis `S.card < n` in place of
nonemptiness of the complement of `S`. -/
theorem _root_.Games.ProjectionGame.exists_coordinate_le_of_mainLemma_card_lt
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hcard : S.card < n)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    ∃ j : Fin n,
      j ∉ S ∧
        G.conditionedCoordinateWinProb n σ S hS j ≤ 1 - ε + 100 * β := by
  exact G.exists_coordinate_le_of_mainLemma n σ S hval hβ hS
    (outside_nonempty_of_card_lt hcard) hsize hdense

end

end

end Games.Rao
