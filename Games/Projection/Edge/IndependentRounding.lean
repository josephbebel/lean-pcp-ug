import Games.Projection.Edge.Basic
import Probability.FDist.Partition
import Probability.FDist.Pi.Basic

/-!
# Independent label sampling on an edge-sampled projection game
-/

namespace Games.EdgeProjectionGame

open Probability

noncomputable section

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- The sum of the acceptance probabilities of independent per-question label draws,
weighted by the edge law, is bounded by the deterministic value. -/
theorem independent_rounding_le_value
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (μ : X → FDist A) (ν : Y → FDist B) :
    (∑ e, (G.q.p e : ℝ) *
      ∑ b, ((μ (G.left e)).p (G.proj e b) : ℝ) * (ν (G.right e)).p b) ≤ G.value := by
  classical
  let R := (X → A) × (Y → B)
  let ρ : FDist R := (FDist.pi μ).prod (FDist.pi ν)
  let W (e : E) (r : R) := G.wins e (r.1 (G.left e)) (r.2 (G.right e))
  have hedge (e : E) : ρ.prob (W e) =
      ∑ b, ((μ (G.left e)).p (G.proj e b) : ℝ) * (ν (G.right e)).p b := by
    let eval (r : R) := (r.1 (G.left e), r.2 (G.right e))
    have hmap : ρ.map eval = (μ (G.left e)).prod (ν (G.right e)) := by
      dsimp only [ρ, eval]
      rw [FDist.prod_map_pair (FDist.pi μ) (FDist.pi ν)
        (fun a => a (G.left e)) (fun b => b (G.right e)),
        FDist.pi_map_coord, FDist.pi_map_coord]
    calc
      ρ.prob (W e) = (ρ.map eval).prob (fun z : A × B => G.wins e z.1 z.2) :=
        (FDist.prob_map_preimage ρ eval (fun z : A × B => G.wins e z.1 z.2)).symm
      _ = _ := by
        rw [hmap, FDist.prob_prod_fiberwise_snd]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hb : (μ (G.left e)).prob (fun a => G.wins e a b) =
            ((μ (G.left e)).p (G.proj e b) : ℝ) := by
          rw [FDist.prob_eq_sum_filter, Finset.sum_filter]
          unfold wins
          rw [Finset.sum_eq_single (G.proj e b)]
          · simp
          · intro a _ ha
            simp [ha]
          · simp
        rw [hb, mul_comm]
  have huv := G.randomized_strategies_do_not_help ρ Prod.fst Prod.snd
  refine le_trans ?_ huv
  apply le_of_eq
  simp_rw [← hedge, winProb, FDist.prob_eq_sum_filter, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => ?_
  by_cases h : G.wins e (r.1 (G.left e)) (r.2 (G.right e)) <;> simp [W, h, mul_comm]

end

end Games.EdgeProjectionGame
