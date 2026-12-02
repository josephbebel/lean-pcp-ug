import Games.Projection.ToEdge
import Games.Rao.Edge.Statements
import Games.Rao.Edge.Paper.FixedEventProductLaw

/-!
# Projection games from the edge-sampled Rao theorem

This file derives Rao's large-`n` bound for ordinary projection games, where the verifier samples
the question pair directly, from the bound for edge-sampled projection games: `G.toEdge` presents
`G` as an edge-sampled game whose hidden edge is the question pair in `X × Y`.
-/

namespace Games.Rao

noncomputable section

section

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Rao's bound for projection games in the large-`n` regime: if `0 < ε ≤ 1`, `val(G) ≤ 1 - ε` and
`largeEnoughForRao ε n`, then `val(G^n) ≤ (1 - ε/2)^⌊ε n / 500000⌋`. It is the specialization of
`EdgeProjectionGame.parallel_repetition_large_arMinus` to `G.toEdge`. -/
theorem _root_.Games.ProjectionGame.parallel_repetition_large_from_edge
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hn : largeEnoughForRao ε n) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  simpa using
    EdgeProjectionGame.parallel_repetition_large_arMinus
      (G := G.toEdge) (ε := ε) (n := n) hε0 hε1 (by simpa using hval) hn

end

end

end Games.Rao
