import PCP.Hastad.FoldedMax3Lin
import Games.Rao.Edge.Paper.FixedEventProductLaw
import Games.Rao.Statements

/-!
# Composing the folded Håstad verifier with Rao parallel repetition

Rao's parallel repetition theorem for projection games
(`Games.ProjectionGame.parallel_repetition_large`) bounds the value of the `n`-fold repeated game
`G^n` by `(1 - ε/2)^⌊εn/500000⌋` when `G.value ≤ 1 - ε`.  Composed with the soundness of the
folded Håstad verifier (`ρ·(value - 1/2)² ≤ G.value` for `0 < ρ ≤ 1/2`), this gives soundness
bounds for the folded verifier and the folded MAX-3LIN instance over `G^n`: their value is at
most `1/2 + δ` once the Rao bound is at most `ρδ²`.
-/

namespace PCP.Hastad
open Games

noncomputable section

section

open Games.Rao

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]
variable [DecidableEq A] [DecidableEq B]

/-- Rao parallel repetition composed with the folded Håstad soundness bound: if
`G.value ≤ 1 - ε` with `0 < ε ≤ 1`, `0 < ρ ≤ 1/2` and `n` is large enough for Rao's theorem, then
`ρ·(foldedVerifierValue (G^n) - 1/2)² ≤ (1 - ε/2)^⌊εn/500000⌋`. -/
theorem rho_mul_foldedVerifierValue_parallelRepeat_advantage_sq_le_rao
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {ε : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hn : largeEnoughForRao ε n) :
    (ρ : ℝ) * (foldedVerifierValue (G.parallelRepeat n) ρ hρ - 1 / 2) ^ 2 ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  have hinner :
      (ρ : ℝ) * (foldedVerifierValue (G.parallelRepeat n) ρ hρ - 1 / 2) ^ 2 ≤
        (G.parallelRepeat n).value :=
    rho_mul_foldedVerifierValue_advantage_sq_le_value
      (G.parallelRepeat n) ρ hρ hρpos hρhalf
  have hrep :
      (G.parallelRepeat n).value ≤
        (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) :=
    Games.ProjectionGame.parallel_repetition_large
      (G := G) (ε := ε) (n := n) hε0 hε1 hval hn
  exact hinner.trans hrep

/-- If `G.value ≤ 1 - ε` and the Rao upper bound `(1 - ε/2)^⌊εn/500000⌋` for the repeated outer
game is at most `ρ * δ^2`, then the folded Håstad verifier over `G^n` has value at most `1/2 + δ`
(for `0 < ρ ≤ 1/2` and `0 ≤ δ`). -/
theorem foldedVerifierValue_parallelRepeat_le_half_add_of_rao
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {ε δ : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hn : largeEnoughForRao ε n)
    (houter :
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) ≤ (ρ : ℝ) * δ ^ 2) :
    foldedVerifierValue (G.parallelRepeat n) ρ hρ ≤ 1 / 2 + δ := by
  have hrep :
      (G.parallelRepeat n).value ≤
        (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) :=
    Games.ProjectionGame.parallel_repetition_large
      (G := G) (ε := ε) (n := n) hε0 hε1 hval hn
  exact foldedVerifierValue_le_half_add_of_value_le
    (G.parallelRepeat n) ρ hρ hρpos hρhalf δ hδ (hrep.trans houter)

/-- Rao parallel repetition composed with the soundness of the folded MAX-3LIN instance
`foldedMax3Lin`: under the hypotheses of
`rho_mul_foldedVerifierValue_parallelRepeat_advantage_sq_le_rao`,
`ρ·((foldedMax3Lin (G^n) ρ).value - 1/2)² ≤ (1 - ε/2)^⌊εn/500000⌋`. -/
theorem rho_mul_foldedMax3Lin_parallelRepeat_value_advantage_sq_le_rao
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {ε : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hn : largeEnoughForRao ε n) :
    (ρ : ℝ) * ((foldedMax3Lin (G.parallelRepeat n) ρ hρ).value - 1 / 2) ^ 2 ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  have hinner :
      (ρ : ℝ) * ((foldedMax3Lin (G.parallelRepeat n) ρ hρ).value - 1 / 2) ^ 2 ≤
        (G.parallelRepeat n).value :=
    rho_mul_foldedMax3Lin_value_advantage_sq_le_value
      (G.parallelRepeat n) ρ hρ hρpos hρhalf
  have hrep :
      (G.parallelRepeat n).value ≤
        (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) :=
    Games.ProjectionGame.parallel_repetition_large
      (G := G) (ε := ε) (n := n) hε0 hε1 hval hn
  exact hinner.trans hrep

/-- If `G.value ≤ 1 - ε` and the Rao upper bound `(1 - ε/2)^⌊εn/500000⌋` for the repeated outer
game is at most `ρ * δ^2`, then the folded MAX-3LIN instance over `G^n` has value at most
`1/2 + δ` (for `0 < ρ ≤ 1/2` and `0 ≤ δ`). -/
theorem foldedMax3Lin_parallelRepeat_value_le_half_add_of_rao
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {ε δ : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hn : largeEnoughForRao ε n)
    (houter :
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) ≤ (ρ : ℝ) * δ ^ 2) :
    (foldedMax3Lin (G.parallelRepeat n) ρ hρ).value ≤ 1 / 2 + δ := by
  have hrep :
      (G.parallelRepeat n).value ≤
        (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) :=
    Games.ProjectionGame.parallel_repetition_large
      (G := G) (ε := ε) (n := n) hε0 hε1 hval hn
  exact foldedMax3Lin_value_le_half_add_of_value_le
    (G.parallelRepeat n) ρ hρ hρpos hρhalf δ hδ (hrep.trans houter)

end

end

end PCP.Hastad
