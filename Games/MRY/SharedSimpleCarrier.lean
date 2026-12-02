import Games.MRY.SharedCarrierBridge

/-!
# Moshkovitz–Ramnarayan–Yuen: the shared Hadamard carrier for games without parallel edges

`Games.MRY.SharedCarrierBridge` bounds `1 - G.value` for an edge game `G` by a multiple of the
UNSAT value of the second power of the shared regularized Hadamard constraint graph
(`edgeGameHadamardSharedRegularizedCarrier G`), plus the additive fraction
`parallelEdgeCount / |E|` of edges whose question pair repeats an earlier one.  In the
parallel-edge-free case of Moshkovitz–Ramnarayan–Yuen (MRY), this term is zero.  This file proves
that `parallelEdgeCount = 0` for a simple game (`EdgeGame.IsSimple`) and states the resulting
bound without the additive term.
-/

namespace Games.MRY
open Probability

noncomputable section

open PCP
open PCP.Dinur
open PCP.Dinur.ConstraintGraph
open PCP.Dinur.ConstraintGraph.MultisetPowering
open PCP.Dinur.LongCode

universe u v

variable {S : Type v}
variable [Fintype S] [DecidableEq S] [Nonempty S]

omit [DecidableEq S] [Nonempty S] in
/-- A simple edge game (distinct edges have distinct question pairs) has no parallel edges. -/
theorem edgeGame_parallelEdgeCount_eq_zero_of_isSimple
    {X Y E : Type v}
    [Fintype X] [Fintype Y] [Fintype E] [Nonempty E]
    (G : EdgeGame X Y S S E) (hsimple : G.IsSimple) :
    G.parallelEdgeCount = 0 := by
  classical
  unfold EdgeGame.parallelEdgeCount
  rw [Finset.card_image_of_injective _ hsimple]
  simp

set_option maxHeartbeats 1500000 in
/-- For a `D`-biregular simple edge game `G` with uniform edge distribution,
`1 - val(G) ≤ K (2 (2 K² (D + 1) + 1))² · UNSAT(H²)`, where `K` is the size of the local variable
model `hadamardOccurrenceLocalVarModel S` and `H` is the shared regularized Hadamard constraint
graph of `G`, assumed `d`-regular. -/
theorem edgeGame_hadamardShared_source_value_le_bounded_power_UNSAT_of_isSimple
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E] [Nonempty E]
    (G : EdgeGame X Y S S E) {D d : ℕ}
    (hG : G.IsBiregular D)
    (hreg :
      (edgeGameHadamardSharedRegularizedCarrier G).IsRegular d)
    (hq : G.q = FDist.uniform E)
    (hsimple : G.IsSimple) :
    1 - G.value ≤
      (Fintype.card (hadamardOccurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
          (D + 1) + 1)) ^ 2 : ℝ) *
          (power (edgeGameHadamardSharedRegularizedCarrier G) hreg 2).UNSAT := by
  have hbase :=
    edgeGame_hadamardShared_source_value_le_bounded_power_UNSAT_add_parallelEdgeFraction
      G hG hreg hq
  have hzero := edgeGame_parallelEdgeCount_eq_zero_of_isSimple G hsimple
  simpa [hzero] using hbase

end
end Games.MRY
