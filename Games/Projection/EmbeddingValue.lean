import Games.Strategy.Embedding
import Games.Projection.Basic

/-!
# Embeddings and projection-game value

A local kernel (a distribution over pairs of deterministic prover strategies, i.e. a
shared-randomness strategy) wins the base game with probability at most its value
(`localKernelWinProb_le_value`).  Consequently, if a transcript distribution embeds over the
question law `G.q` with error `ε`, its probability of a winning transcript is at most
`value(G) + ε` (`target_winProb_le_value_add_error`).
-/

namespace Games

open scoped BigOperators

noncomputable section

namespace ProjectionGame
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

/-- The single-game win event on an embedded transcript `((x, a), (y, b))`. -/
def transcriptWins (G : ProjectionGame X Y A B) :
    ((X × A) × (Y × B)) → Prop
  | ((x, a), (y, b)) => G.wins x y a b

local instance transcriptWinsDecidable (G : ProjectionGame X Y A B) :
    DecidablePred G.transcriptWins := by
  classical
  exact Classical.decPred G.transcriptWins

/-- The probability that the local kernel `K` wins the base game, with questions drawn from
`G.q`. -/
def localKernelWinProb (G : ProjectionGame X Y A B)
    (K : LocalKernel X Y A B) : ℝ := by
  classical
  exact (LocalKernel.output G.q K).prob G.transcriptWins

omit [DecidableEq A] in
theorem localKernelWinProb_eq_average
    (G : ProjectionGame X Y A B) (K : LocalKernel X Y A B) :
    G.localKernelWinProb K =
      ∑ fg, (K.p fg : ℝ) * G.winProb (fg.1, fg.2) := by
  classical
  calc
    G.localKernelWinProb K
        =
      ∑ xy : X × Y,
        (G.q.p xy : ℝ) *
          K.prob (fun fg => G.wins xy.1 xy.2 (fg.1 xy.1) (fg.2 xy.2)) := by
        unfold localKernelWinProb LocalKernel.output
        rw [FDist.prob_bind]
        refine Finset.sum_congr rfl ?_
        intro xy _hxy
        congr 1
        rw [FDist.prob_map_preimage]
        rfl
    _ =
      ∑ xy : X × Y,
        ∑ fg : (X → A) × (Y → B),
          (G.q.p xy : ℝ) *
            ((K.p fg : ℝ) *
              if G.wins xy.1 xy.2 (fg.1 xy.1) (fg.2 xy.2) then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro xy _hxy
        rw [FDist.prob, FDist.probNNReal, NNReal.coe_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro fg _hfg
        by_cases h : G.wins xy.1 xy.2 (fg.1 xy.1) (fg.2 xy.2) <;> simp [h]
    _ =
      ∑ fg : (X → A) × (Y → B),
        (K.p fg : ℝ) *
          (∑ xy : X × Y,
            if G.wins xy.1 xy.2 (fg.1 xy.1) (fg.2 xy.2)
            then (G.q.p xy : ℝ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro fg _hfg
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro xy _hxy
        by_cases h : G.wins xy.1 xy.2 (fg.1 xy.1) (fg.2 xy.2) <;>
          simp [h, mul_comm]
    _ =
      ∑ fg : (X → A) × (Y → B), (K.p fg : ℝ) * G.winProb (fg.1, fg.2) := by
        refine Finset.sum_congr rfl ?_
        intro fg _hfg
        congr 1
        unfold winProb FDist.prob FDist.probNNReal
        rw [NNReal.coe_sum]
        refine Finset.sum_congr rfl ?_
        intro xy _hxy
        by_cases h : G.wins xy.1 xy.2 (fg.1 xy.1) (fg.2 xy.2) <;> simp [h]

omit [DecidableEq A] in
theorem localKernelWinProb_le_value
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (K : LocalKernel X Y A B) :
    G.localKernelWinProb K ≤ G.value := by
  rw [G.localKernelWinProb_eq_average K]
  exact G.randomized_strategies_do_not_help K (fun fg => fg.1) (fun fg => fg.2)

omit [DecidableEq A] in
/-- If `Target` embeds over `G.q` with error `ε`, then the probability that a `Target`-transcript
wins is at most `value(G) + ε`. -/
theorem target_winProb_le_value_add_error
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {Target : FDist ((X × A) × (Y × B))} {ε : ℝ}
    (h : Embedding G.q Target ε) :
    Target.prob G.transcriptWins ≤ G.value + ε := by
  classical
  have htv := h.target_prob_sub_le G.transcriptWins
  have hval :
      (LocalKernel.output G.q h.K).prob G.transcriptWins ≤ G.value := by
    simpa [localKernelWinProb] using G.localKernelWinProb_le_value h.K
  linarith

end ProjectionGame

end

end Games
