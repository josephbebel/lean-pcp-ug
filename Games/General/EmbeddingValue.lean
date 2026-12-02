import Games.Strategy.Embedding
import Games.General.Basic

/-!
# Embeddings and arbitrary-game value

This is the arbitrary-predicate analogue of `Games.Projection.EmbeddingValue`.  A local
kernel is finite shared randomness over deterministic one-shot strategies, so its acceptance
probability is bounded by the deterministic value of the base game
(`localKernelWinProb_le_value`); consequently any transcript distribution that embeds over the
base question law with error `ε` wins with probability at most `val(G) + ε`
(`target_winProb_le_value_add_error`).
-/

namespace Games

open scoped BigOperators

noncomputable section

namespace Game
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]

/-- The single-game win event on an embedded transcript `((x, a), (y, b))`. -/
def transcriptWins (G : Game X Y A B) :
    ((X × A) × (Y × B)) → Prop
  | ((x, a), (y, b)) => G.wins x y a b

local instance transcriptWinsDecidable (G : Game X Y A B) :
    DecidablePred G.transcriptWins := by
  classical
  exact Classical.decPred G.transcriptWins

/-- Acceptance probability of a finite local kernel in the base game. -/
def localKernelWinProb (G : Game X Y A B)
    (K : LocalKernel X Y A B) : ℝ := by
  classical
  exact (LocalKernel.output G.q K).prob G.transcriptWins

theorem localKernelWinProb_eq_average
    (G : Game X Y A B) (K : LocalKernel X Y A B) :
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

theorem localKernelWinProb_le_value
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (K : LocalKernel X Y A B) :
    G.localKernelWinProb K ≤ G.value := by
  rw [G.localKernelWinProb_eq_average K]
  exact G.randomized_strategies_do_not_help K (fun fg => fg.1) (fun fg => fg.2)

/-- If a transcript distribution `Target` embeds over `G.q` with error `ε`, then the probability
that a transcript drawn from `Target` wins `G` is at most `val(G) + ε`. -/
theorem target_winProb_le_value_add_error
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    {Target : FDist ((X × A) × (Y × B))} {ε : ℝ}
    (h : Embedding G.q Target ε) :
    Target.prob G.transcriptWins ≤ G.value + ε := by
  classical
  have htv := h.target_prob_sub_le G.transcriptWins
  have hval :
      (LocalKernel.output G.q h.K).prob G.transcriptWins ≤ G.value := by
    simpa [localKernelWinProb] using G.localKernelWinProb_le_value h.K
  linarith

end Game

end

end Games
