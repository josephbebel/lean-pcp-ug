import Hardness.HastadKhot.Basic.Soundness

/-!
# Extracting a strategy from an *arbitrary* pair of randomized decodings

The module `PCP.Hastad.GlobalSoundness` proves that the specific pair of Fourier decodings of the
basic test (`P₁` picks `β` with probability `B̂_β²` and answers a uniform `y ∈ β`, `P₂` does the
same with `Â`) cannot beat the deterministic value of the game
(`globalDecodedSatisfaction_le_value`).  That argument does not depend on which decoding is used:
its only content is that a strategy sampled from a distribution, independently for each question,
has expected win probability at most the value, which is
`ProjectionGame.randomized_strategies_do_not_help`.

Håstad–Khot (*Query Efficient PCPs with Perfect Completeness*) §3.2.2 needs the same conclusion
for a different `P₂`: there `P₂`, on `U`, samples `d − 1` extra sets `W_l`, Fourier sets `β_l` and
(for odd `d`) a set `α`, and answers a uniform element of `⊕_{l ≥ 2} π₂(β_l) ⊕ α`.  This file
proves the extraction step for an arbitrary question-indexed family of answer distributions
(`exists_strategy_edgeDistSum_le`), so that it applies to §3.2.2's decoding, and unfolds the edge
average into explicit sums.
-/

namespace Hardness.HastadKhot

open PCP Games

open scoped BigOperators
open Probability

noncomputable section

section EdgeDists

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- **The edge average of an arbitrary pair of randomized decodings.**  `μ x` is `P₂`'s answer
distribution on question `x`, `ν y` is `P₁`'s on `y`, and the two are drawn independently. -/
def edgeDistSum (G : ProjectionGame X Y A B) (μ : X → FDist A) (ν : Y → FDist B) : ℝ := by
  classical
  exact ∑ xy : X × Y, (G.q.p xy : ℝ) *
    ((μ xy.1).prod (ν xy.2)).prob (fun ab : A × B => ab.1 = G.proj xy.1 xy.2 ab.2)

/-- The joint distribution over strategies: sample every answer independently. -/
def edgeStrategyDist (μ : X → FDist A) (ν : Y → FDist B) : FDist (Strategy X Y A B) := by
  classical
  exact (FDist.pi μ).prod (FDist.pi ν)

/-- The edge marginal of `edgeStrategyDist` is the independent pair `(μ x, ν y)`. -/
theorem edgeStrategyDist_edgeProb (G : ProjectionGame X Y A B) (μ : X → FDist A)
    (ν : Y → FDist B) (x : X) (y : Y) :
    (edgeStrategyDist μ ν).prob (fun σ : Strategy X Y A B => σ.1 x = G.proj x y (σ.2 y))
      = ((μ x).prod (ν y)).prob (fun ab : A × B => ab.1 = G.proj x y ab.2) := by
  classical
  have hmap :
      (edgeStrategyDist μ ν).map (fun σ : Strategy X Y A B => (σ.1 x, σ.2 y))
        = (μ x).prod (ν y) := by
    unfold edgeStrategyDist
    calc ((FDist.pi μ).prod (FDist.pi ν)).map (fun σ : Strategy X Y A B => (σ.1 x, σ.2 y))
        = ((FDist.pi μ).map (fun l : X → A => l x)).prod
            ((FDist.pi ν).map fun r : Y → B => r y) := by
          simpa using PCP.Hastad.fdist_prod_map_pair (FDist.pi μ) (FDist.pi ν)
            (fun l : X → A => l x) (fun r : Y → B => r y)
      _ = (μ x).prod (ν y) := by rw [FDist.pi_map_coord, FDist.pi_map_coord]
  rw [← FDist.prob_map_preimage (edgeStrategyDist μ ν)
    (fun σ : Strategy X Y A B => (σ.1 x, σ.2 y))
    (fun ab : A × B => ab.1 = G.proj x y ab.2), hmap]

/-- The edge average is the win average of the randomized strategy. -/
theorem edgeDistSum_eq_winAverage (G : ProjectionGame X Y A B) (μ : X → FDist A)
    (ν : Y → FDist B) :
    edgeDistSum G μ ν
      = ∑ σ : Strategy X Y A B, ((edgeStrategyDist μ ν).p σ : ℝ) * G.winProb σ := by
  classical
  set ρ : FDist (Strategy X Y A B) := edgeStrategyDist μ ν with hρ
  unfold edgeDistSum
  calc (∑ xy : X × Y, (G.q.p xy : ℝ) *
          ((μ xy.1).prod (ν xy.2)).prob (fun ab : A × B => ab.1 = G.proj xy.1 xy.2 ab.2))
      = ∑ xy : X × Y, (G.q.p xy : ℝ) *
          ρ.prob (fun σ : Strategy X Y A B => σ.1 xy.1 = G.proj xy.1 xy.2 (σ.2 xy.2)) := by
        refine Finset.sum_congr rfl fun xy _ => ?_
        rw [hρ, edgeStrategyDist_edgeProb G μ ν xy.1 xy.2]
    _ = ∑ xy : X × Y, (G.q.p xy : ℝ) *
          ∑ σ : Strategy X Y A B,
            (if σ.1 xy.1 = G.proj xy.1 xy.2 (σ.2 xy.2) then (ρ.p σ : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun xy _ => ?_
        unfold FDist.prob FDist.probNNReal
        rw [NNReal.coe_sum]
        congr 1
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hwin : σ.1 xy.1 = G.proj xy.1 xy.2 (σ.2 xy.2) <;> simp [hwin]
    _ = ∑ xy : X × Y, ∑ σ : Strategy X Y A B, (G.q.p xy : ℝ) *
          (if σ.1 xy.1 = G.proj xy.1 xy.2 (σ.2 xy.2) then (ρ.p σ : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun xy _ => by rw [Finset.mul_sum]
    _ = ∑ σ : Strategy X Y A B, ∑ xy : X × Y, (G.q.p xy : ℝ) *
          (if σ.1 xy.1 = G.proj xy.1 xy.2 (σ.2 xy.2) then (ρ.p σ : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ σ : Strategy X Y A B, (ρ.p σ : ℝ) *
          ∑ xy : X × Y, (if σ.1 xy.1 = G.proj xy.1 xy.2 (σ.2 xy.2) then (G.q.p xy : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xy _ => ?_
        by_cases hwin : σ.1 xy.1 = G.proj xy.1 xy.2 (σ.2 xy.2) <;> simp [hwin, mul_comm]
    _ = ∑ σ : Strategy X Y A B, (ρ.p σ : ℝ) * G.winProb σ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        congr 1
        unfold ProjectionGame.winProb FDist.prob FDist.probNNReal
        rw [NNReal.coe_sum]
        refine Finset.sum_congr rfl fun xy _ => ?_
        by_cases hwin : σ.1 xy.1 = G.proj xy.1 xy.2 (σ.2 xy.2) <;>
          simp [ProjectionGame.wins, hwin]

/-- **A randomized decoding does not beat the value.**  For arbitrary answer distributions `μ`,
`ν`, drawn independently for each question, the edge average is at most `G.value`. -/
theorem edgeDistSum_le_value (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (μ : X → FDist A) (ν : Y → FDist B) : edgeDistSum G μ ν ≤ G.value := by
  classical
  rw [edgeDistSum_eq_winAverage]
  exact G.randomized_strategies_do_not_help (edgeStrategyDist μ ν)
    (fun σ : Strategy X Y A B => σ.1) (fun σ : Strategy X Y A B => σ.2)

/-- **The extraction step**: some deterministic strategy does at least as well as the randomized
decoding. -/
theorem exists_strategy_edgeDistSum_le (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (μ : X → FDist A) (ν : Y → FDist B) :
    ∃ σ : Strategy X Y A B, edgeDistSum G μ ν ≤ G.winProb σ := by
  obtain ⟨σ, hσ⟩ := PCP.Hastad.exists_strategy_winProb_eq_value G
  exact ⟨σ, by rw [hσ]; exact edgeDistSum_le_value G μ ν⟩

/-! ## The pair average, unfolded

For the lower bounds of §3.2.2 it is convenient to have the edge probability as a plain double
sum, and — since `P₁`'s answer determines the winning `P₂` answer — as a *single* sum over `P₁`'s
answer. -/

omit [DecidableEq X] [DecidableEq Y] [DecidableEq B] in
theorem prob_pair_eq_sum (G : ProjectionGame X Y A B) (μ : X → FDist A) (ν : Y → FDist B)
    (x : X) (y : Y) :
    ((μ x).prod (ν y)).prob (fun ab : A × B => ab.1 = G.proj x y ab.2)
      = ∑ b : B, ((ν y).p b : ℝ) * ((μ x).p (G.proj x y b) : ℝ) := by
  classical
  unfold FDist.prob FDist.probNNReal
  rw [NNReal.coe_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (G.proj x y b)]
  · simp only [FDist.prod_apply]
    push_cast
    ring
  · intro a _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

end EdgeDists

end

end Hardness.HastadKhot
