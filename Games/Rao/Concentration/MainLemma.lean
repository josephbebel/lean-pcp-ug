import Games.Rao.Concentration.Lemma31
import Games.Rao.Edge.MainLemma
import Games.Rao.Edge.Paper.FixedEventProductLaw

/-!
# Lemma 31 of Rao from the main lemma, for edge-sampled projection games

The induction of Lemma 31 of Anup Rao, *Parallel Repetition in Projection Games and a Concentration
Bound* (`rawUniformKSubsetWinProb_le_two_mul_pow_of_high_step`), needs a bound on `rawNextWinAvg`
for high prefixes. Rao's main lemma for edge-sampled projection games, `mainLemma_edge_arMinus`,
bounds the average of `conditionedCoordinateWinProb` for every set `S` won with probability at least
`2^(-β² (n - |S|))`. Since a high prefix is won with positive probability, the two averages agree
there, and this file combines the two results.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Rao's main lemma for `rawNextWinAvg`: if the game has value at most `1 - ε`, `0 < β`,
`log₂(1 / (5 β²)) / (2 β²) ≤ n - |S|`, `2^(-β² (n - |S|)) ≤ P[σ wins on S]` and
`0 ≤ θ < P[σ wins on S]`, then `rawNextWinAvg n σ S ≤ 1 - ε + 100 β`. -/
theorem _root_.Games.EdgeProjectionGame.rawNextWinAvg_le_of_mainLemma_edge_arMinus
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {θ ε β : ℝ}
    (hθ : 0 ≤ θ)
    (hhigh : θ < G.rawWinsOnProb n σ S)
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    G.rawNextWinAvg n σ S ≤ 1 - ε + 100 * β := by
  have hprob_pos : 0 < G.rawWinsOnProb n σ S := lt_of_le_of_lt hθ hhigh
  have hS : G.rawWinsOnProbNNReal n σ S ≠ 0 := by
    intro hzero
    have hzero_real : G.rawWinsOnProb n σ S = 0 := by
      unfold rawWinsOnProb
      exact_mod_cast hzero
    linarith
  unfold rawNextWinAvg rawConditionalCoordinateWinProbOrZero
  simp [hS]
  exact G.mainLemma_edge_arMinus n σ S hval hβ hS hsize hdense

/-- Lemma 31 of Rao for edge-sampled projection games, with the high-prefix step supplied by the
main lemma: if every set `S` of size `k < t` satisfies `log₂(1 / (5 β²)) / (2 β²) ≤ n - |S|`, and
every such `S` won with probability above `(1 - ε + 100 β)^t` is won with probability at least
`2^(-β² (n - |S|))`, then a uniformly random `t`-subset is won with probability at most
`2 (1 - ε + 100 β)^t`. -/
theorem _root_.Games.EdgeProjectionGame.rawUniformKSubsetWinProb_le_two_mul_pow_of_mainLemma_edge_arMinus
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {t : ℕ} {ε β : ℝ}
    (htn : t ≤ n)
    (hbase : 0 ≤ 1 - ε + 100 * β)
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hsize :
      ∀ k < t, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      ∀ k < t, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (1 - ε + 100 * β) ^ t < G.rawWinsOnProb n σ S →
          pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    G.rawUniformKSubsetWinProb n σ t ≤ 2 * (1 - ε + 100 * β) ^ t := by
  refine G.rawUniformKSubsetWinProb_le_two_mul_pow_of_high_step n σ htn hbase ?_
  intro k hk S hS hhigh
  exact G.rawNextWinAvg_le_of_mainLemma_edge_arMinus n σ S
    (pow_nonneg hbase t) hhigh hval hβ (hsize k hk S hS) (hdense k hk S hS hhigh)

end

end

end Games.Rao
