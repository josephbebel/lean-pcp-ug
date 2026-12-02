import Games.Projection.Edge.Basic
import Games.Strategy.Embedding

/-!
# Edge embeddings and edge-sampled projection-game value

For edge-sampled games the hidden edge stays in the transcript `(e, (a, b))` so that acceptance
can be evaluated, while a local kernel still maps only the visible endpoint questions to answers.
This file defines the output of a local kernel on a random edge, the `EdgeEmbedding`s of a
transcript distribution (a local kernel whose output is `ε`-close to it in total variation), and
proves that an `ε`-embedded transcript distribution wins with probability at most
`value(G) + ε` (`edgeTarget_winProb_le_value_add_error`).
-/

namespace Games

open scoped BigOperators

noncomputable section

namespace EdgeProjectionGame
open Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

/-- The output of a local kernel `K` on a random edge: draw `e` from `P` and a pair of local maps
`(f, g)` from `K`, and output `(e, (f (left e), g (right e)))`.  The output spaces `S`, `T` are
arbitrary. -/
def edgeLocalKernelOutputFrom
    {S T : Type*} [Fintype S] [Fintype T]
    (G : EdgeProjectionGame X Y A B E) (P : FDist E) (K : LocalKernel X Y S T) :
    FDist (E × (S × T)) :=
  P.bind fun e =>
    K.map fun fg => (e, (fg.1 (G.left e), fg.2 (G.right e)))

omit [DecidableEq A] in
theorem edgeLocalKernelOutputFrom_tv_le
    {S T : Type*} [Fintype S] [Fintype T]
    (G : EdgeProjectionGame X Y A B E) (P P' : FDist E)
    (K : LocalKernel X Y S T) :
    FDist.tv (G.edgeLocalKernelOutputFrom P K) (G.edgeLocalKernelOutputFrom P' K) ≤
      FDist.tv P P' := by
  let κ : E → FDist (E × (S × T)) := fun e =>
    K.map fun fg => (e, (fg.1 (G.left e), fg.2 (G.right e)))
  change FDist.tv (P.bind κ) (P'.bind κ) ≤ FDist.tv P P'
  exact FDist.tv_bind_le P P' κ

/-- `edgeLocalKernelOutputFrom` with the edge drawn from the game's own edge law `G.q`. -/
def edgeLocalKernelOutputGeneric
    {S T : Type*} [Fintype S] [Fintype T]
    (G : EdgeProjectionGame X Y A B E) (K : LocalKernel X Y S T) :
    FDist (E × (S × T)) :=
  G.edgeLocalKernelOutputFrom G.q K

omit [DecidableEq A] in
theorem edgeLocalKernelOutputGeneric_postprocess
    {S T S' T' : Type*}
    [Fintype S] [Fintype T] [Fintype S'] [Fintype T']
    (G : EdgeProjectionGame X Y A B E) (K : LocalKernel X Y S T)
    (φ : S → S') (ψ : T → T') :
    G.edgeLocalKernelOutputGeneric (K.postprocess φ ψ) =
      (G.edgeLocalKernelOutputGeneric K).map fun z => (z.1, (φ z.2.1, ψ z.2.2)) := by
  classical
  unfold edgeLocalKernelOutputGeneric edgeLocalKernelOutputFrom LocalKernel.postprocess
  rw [FDist.map_bind]
  congr
  funext e
  rw [FDist.map_map, FDist.map_map]

/-- The single-game win event on an edge transcript `(e, (a, b))`. -/
def edgeTranscriptWins (G : EdgeProjectionGame X Y A B E) : E × (A × B) → Prop
  | (e, (a, b)) => G.wins e a b

local instance edgeTranscriptWinsDecidable (G : EdgeProjectionGame X Y A B E) :
    DecidablePred G.edgeTranscriptWins := by
  classical
  exact Classical.decPred G.edgeTranscriptWins

/-- The transcript distribution `(e, (a, b))` produced by a local kernel of answer strategies, with
the edge drawn from `G.q`. -/
def edgeLocalKernelOutput
    (G : EdgeProjectionGame X Y A B E) (K : LocalKernel X Y A B) :
    FDist (E × (A × B)) :=
  G.edgeLocalKernelOutputGeneric K

/-- Acceptance probability of a finite local kernel in the edge-sampled base game. -/
def edgeLocalKernelWinProb
    (G : EdgeProjectionGame X Y A B E) (K : LocalKernel X Y A B) : ℝ := by
  classical
  exact (G.edgeLocalKernelOutput K).prob G.edgeTranscriptWins

omit [DecidableEq A] in
theorem edgeLocalKernelWinProb_eq_average
    (G : EdgeProjectionGame X Y A B E) (K : LocalKernel X Y A B) :
    G.edgeLocalKernelWinProb K =
      ∑ fg, (K.p fg : ℝ) * G.winProb (fg.1, fg.2) := by
  classical
  calc
    G.edgeLocalKernelWinProb K
        =
      ∑ e : E,
        (G.q.p e : ℝ) *
          K.prob (fun fg => G.wins e (fg.1 (G.left e)) (fg.2 (G.right e))) := by
        unfold edgeLocalKernelWinProb edgeLocalKernelOutput edgeLocalKernelOutputGeneric
          edgeLocalKernelOutputFrom
        rw [FDist.prob_bind]
        refine Finset.sum_congr rfl ?_
        intro e _he
        congr 1
        rw [FDist.prob_map_preimage]
        rfl
    _ =
      ∑ e : E,
        ∑ fg : (X → A) × (Y → B),
          (G.q.p e : ℝ) *
            ((K.p fg : ℝ) *
              if G.wins e (fg.1 (G.left e)) (fg.2 (G.right e)) then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro e _he
        rw [FDist.prob, FDist.probNNReal, NNReal.coe_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro fg _hfg
        by_cases h : G.wins e (fg.1 (G.left e)) (fg.2 (G.right e)) <;> simp [h]
    _ =
      ∑ fg : (X → A) × (Y → B),
        (K.p fg : ℝ) *
          (∑ e : E,
            if G.wins e (fg.1 (G.left e)) (fg.2 (G.right e)) then (G.q.p e : ℝ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro fg _hfg
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro e _he
        by_cases h : G.wins e (fg.1 (G.left e)) (fg.2 (G.right e)) <;>
          simp [h, mul_comm]
    _ =
      ∑ fg : (X → A) × (Y → B), (K.p fg : ℝ) * G.winProb (fg.1, fg.2) := by
        refine Finset.sum_congr rfl ?_
        intro fg _hfg
        congr 1
        unfold winProb FDist.prob FDist.probNNReal
        rw [NNReal.coe_sum]
        refine Finset.sum_congr rfl ?_
        intro e _he
        by_cases h : G.wins e (fg.1 (G.left e)) (fg.2 (G.right e)) <;> simp [h]

omit [DecidableEq A] in
theorem edgeLocalKernelWinProb_le_value
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (K : LocalKernel X Y A B) :
    G.edgeLocalKernelWinProb K ≤ G.value := by
  rw [G.edgeLocalKernelWinProb_eq_average K]
  exact G.randomized_strategies_do_not_help K (fun fg => fg.1) (fun fg => fg.2)

/-- An embedding of an edge transcript distribution `Target` with error `ε`: a local kernel `K` of
endpoint answer strategies whose transcript distribution is within `ε` of `Target` in total
variation.  The hidden edge is part of the target. -/
structure EdgeEmbedding
    (G : EdgeProjectionGame X Y A B E) (Target : FDist (E × (A × B))) (ε : ℝ) where
  K : LocalKernel X Y A B
  close : FDist.tv (G.edgeLocalKernelOutput K) Target ≤ ε

namespace EdgeEmbedding

variable {G : EdgeProjectionGame X Y A B E}
variable {Target : FDist (E × (A × B))}
variable {ε : ℝ}

/-- Build an edge embedding from an explicit local kernel and a TV estimate. -/
def of_kernel
    (K : LocalKernel X Y A B)
    (hclose : FDist.tv (G.edgeLocalKernelOutput K) Target ≤ ε) :
    EdgeEmbedding G Target ε :=
  { K := K
    close := hclose }

/-- Deterministic endpoint strategies give an exact edge embedding of their transcript
distribution. -/
def deterministic
    (G : EdgeProjectionGame X Y A B E) (sa : X → A) (sb : Y → B) :
    EdgeEmbedding G
      (G.q.map fun e => (e, (sa (G.left e), sb (G.right e)))) 0 :=
  { K := LocalKernel.deterministic sa sb
    close := by
      unfold EdgeProjectionGame.edgeLocalKernelOutput EdgeProjectionGame.edgeLocalKernelOutputGeneric
        EdgeProjectionGame.edgeLocalKernelOutputFrom LocalKernel.deterministic
      have hkernel :
          (fun e : E =>
            (FDist.pure (sa, sb)).map
              (fun fg : (X → A) × (Y → B) => (e, (fg.1 (G.left e), fg.2 (G.right e))))) =
            fun e : E => FDist.pure (e, (sa (G.left e), sb (G.right e))) := by
        funext e
        rw [FDist.map_pure]
      rw [hkernel]
      rw [FDist.bind_pure_comp]
      simp }

/-- An edge embedding remains valid after weakening its error parameter. -/
def weaken {ε' : ℝ} (h : EdgeEmbedding G Target ε) (hle : ε ≤ ε') :
    EdgeEmbedding G Target ε' :=
  { K := h.K
    close := le_trans h.close hle }

omit [DecidableEq A] in
/-- Embedded and target probabilities of every edge-transcript event differ by at most the
embedding error. -/
theorem abs_prob_sub_le
    (h : EdgeEmbedding G Target ε)
    (R : E × (A × B) → Prop) [DecidablePred R] :
    |(G.edgeLocalKernelOutput h.K).prob R - Target.prob R| ≤ ε :=
  le_trans (FDist.abs_prob_sub_le_tv (G.edgeLocalKernelOutput h.K) Target R) h.close

omit [DecidableEq A] in
theorem target_prob_sub_le
    (h : EdgeEmbedding G Target ε)
    (R : E × (A × B) → Prop) [DecidablePred R] :
    Target.prob R - (G.edgeLocalKernelOutput h.K).prob R ≤ ε := by
  have hbound := h.abs_prob_sub_le R
  rw [abs_sub_comm] at hbound
  exact le_trans (le_abs_self _) hbound

end EdgeEmbedding

omit [DecidableEq A] in
/-- If `Target` has an edge embedding with error `ε`, then the probability that a
`Target`-transcript wins is at most `value(G) + ε`. -/
theorem edgeTarget_winProb_le_value_add_error
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    {Target : FDist (E × (A × B))} {ε : ℝ}
    (h : EdgeEmbedding G Target ε) :
    Target.prob G.edgeTranscriptWins ≤ G.value + ε := by
  classical
  have htv := h.target_prob_sub_le G.edgeTranscriptWins
  have hval :
      (G.edgeLocalKernelOutput h.K).prob G.edgeTranscriptWins ≤ G.value := by
    simpa [edgeLocalKernelWinProb] using G.edgeLocalKernelWinProb_le_value h.K
  linarith

end EdgeProjectionGame

end

end Games
