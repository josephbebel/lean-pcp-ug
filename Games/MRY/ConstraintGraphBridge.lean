import Games.MRY.ContrivedPowering
import Games.MRY.NoGo
import PCP.Dinur.MainStep.HadamardLongCodeLocal

/-!
# MRY source games as Dinur constraint graphs

In the Moshkovitz–Ramnarayan–Yuen (MRY) setting the source game is a finite game with an explicit
carrier of edges (`EdgeGame`), while the graph-powering construction of
`Games.MRY.ContrivedPowering` works with Dinur's multiset constraint graphs. This file translates
between the two presentations. Each edge incidence becomes one labelled constraint-graph edge, so
parallel incidences remain distinct and uniform sampling is preserved; in particular
`edgeGameConstraintGraph_UNSAT_eq_one_sub_value` identifies the `UNSAT` value of the graph with
`1 - value` of the game.

The translation is between the source representations only. The shared, uniformly sized
assignment-tester composition of Step 3 of the paper's appendix uses a different carrier from the
occurrence-local regularized carrier used here, and the statements below do not identify the two.
-/

namespace Games.MRY
open Probability

open PCP
open PCP.Dinur
open PCP.Dinur.ConstraintGraph
open PCP.Dinur.ConstraintGraph.MultisetPowering
open PCP.Dinur.LongCode

noncomputable section

universe u

variable {X Y S E : Type u}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]

/-! ## The incidence-preserving carrier -/

/-- The constraint-graph edge attached to one explicit edge-game incidence. -/
noncomputable def edgeGameConstraintEdge
    (G : EdgeGame X Y S S E) (e : E) : ConstraintEdge (X ⊕ Y) S := by
  classical
  exact
    { fst := Sum.inl (G.left e)
      snd := Sum.inr (G.right e)
      rel := (Finset.univ : Finset (S × S)).filter
        (fun p => G.accept e p.1 p.2) }

/-- Convert an edge-carrier game with one alphabet on both sides into a Dinur constraint
graph.  The endpoints are kept in the disjoint sum `X ⊕ Y`, and the edge relation is the
acceptance predicate of the sampled incidence. -/
noncomputable def edgeGameConstraintGraph
    (G : EdgeGame X Y S S E) : ConstraintGraph (X ⊕ Y) S := by
  classical
  exact
    { edges :=
        (Finset.univ : Finset E).val.map (edgeGameConstraintEdge G) }

omit [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E] in
theorem edgeGameConstraintGraph_numEdges
    (G : EdgeGame X Y S S E) :
    (edgeGameConstraintGraph G).numEdges = Fintype.card E := by
  unfold edgeGameConstraintGraph ConstraintGraph.numEdges
  rw [Multiset.card_map]
  simp

omit [DecidableEq S] [DecidableEq E] in
theorem edgeGameConstraintGraph_isRegular_of_biregular
    (G : EdgeGame X Y S S E) {d : ℕ} (hreg : G.IsBiregular d) :
    (edgeGameConstraintGraph G).IsRegular d := by
  intro v
  cases v with
  | inl x =>
      unfold edgeGameConstraintGraph edgeGameConstraintEdge ConstraintGraph.degreeOn
      rw [Multiset.filter_map, Multiset.filter_map]
      rw [Multiset.card_map, Multiset.card_map]
      rw [← Finset.filter_val, ← Finset.filter_val]
      rw [← Finset.card_def, ← Finset.card_def]
      simp only [Function.comp_apply]
      simp only [Sum.inl.injEq, Sum.inr_ne_inl]
      change
        ((Finset.univ : Finset E).filter (fun e => G.left e = x)).card +
            ((Finset.univ : Finset E).filter (fun e => False)).card = d
      have hx := hreg.1 x
      unfold EdgeGame.leftDegree at hx
      rw [Finset.filter_congr_decidable] at hx
      simpa using hx
  | inr y =>
      unfold edgeGameConstraintGraph edgeGameConstraintEdge ConstraintGraph.degreeOn
      rw [Multiset.filter_map, Multiset.filter_map]
      rw [Multiset.card_map, Multiset.card_map]
      rw [← Finset.filter_val, ← Finset.filter_val]
      rw [← Finset.card_def, ← Finset.card_def]
      simp only [Function.comp_apply]
      simp only [Sum.inl_ne_inr, Sum.inr.injEq]
      change
        ((Finset.univ : Finset E).filter (fun e => False)).card +
            ((Finset.univ : Finset E).filter (fun e => G.right e = y)).card = d
      have hy := hreg.2 y
      unfold EdgeGame.rightDegree at hy
      rw [Finset.filter_congr_decidable] at hy
      simpa using hy

/-! ## Assignment and strategy coordinates -/

/-- Put a two-prover strategy on the disjoint-sum constraint-graph carrier. -/
def edgeGameAssignmentOfStrategy
    (σ : Strategy X Y S S) : Assignment (X ⊕ Y) S :=
  Sum.elim σ.1 σ.2

/-- Read a two-prover strategy from an assignment on the disjoint-sum carrier. -/
def edgeGameStrategyOfAssignment
    (τ : Assignment (X ⊕ Y) S) : Strategy X Y S S :=
  (fun x => τ (Sum.inl x), fun y => τ (Sum.inr y))

omit [Fintype X] [Fintype Y] [Fintype S]
  [DecidableEq X] [DecidableEq Y] [DecidableEq S] in
@[simp] theorem edgeGameStrategyOfAssignment_left
    (τ : Assignment (X ⊕ Y) S) (x : X) :
    (edgeGameStrategyOfAssignment τ).1 x = τ (Sum.inl x) := rfl

omit [Fintype X] [Fintype Y] [Fintype S]
  [DecidableEq X] [DecidableEq Y] [DecidableEq S] in
@[simp] theorem edgeGameStrategyOfAssignment_right
    (τ : Assignment (X ⊕ Y) S) (y : Y) :
    (edgeGameStrategyOfAssignment τ).2 y = τ (Sum.inr y) := rfl

omit [Fintype X] [Fintype Y] [Fintype S]
  [DecidableEq X] [DecidableEq Y] [DecidableEq S] in
@[simp] theorem edgeGameAssignmentOfStrategy_inl
    (σ : Strategy X Y S S) (x : X) :
    edgeGameAssignmentOfStrategy σ (Sum.inl x) = σ.1 x := rfl

omit [Fintype X] [Fintype Y] [Fintype S]
  [DecidableEq X] [DecidableEq Y] [DecidableEq S] in
@[simp] theorem edgeGameAssignmentOfStrategy_inr
    (σ : Strategy X Y S S) (y : Y) :
    edgeGameAssignmentOfStrategy σ (Sum.inr y) = σ.2 y := rfl

omit [Fintype X] [Fintype Y] [Fintype S]
  [DecidableEq X] [DecidableEq Y] [DecidableEq S] in
theorem edgeGameAssignmentOfStrategy_of_assignment
    (τ : Assignment (X ⊕ Y) S) :
    edgeGameAssignmentOfStrategy (edgeGameStrategyOfAssignment τ) = τ := by
  funext v
  cases v <;> rfl

omit [Fintype X] [Fintype Y] [Fintype S]
  [DecidableEq X] [DecidableEq Y] [DecidableEq S] in
theorem edgeGameStrategyOfAssignment_of_strategy
    (σ : Strategy X Y S S) :
    edgeGameStrategyOfAssignment (edgeGameAssignmentOfStrategy σ) = σ := by
  cases σ
  rfl

/-! ## Exact uniform rejection transport -/

variable [Nonempty E]

/-- The incidences of `G` rejected by the assignment `τ` on the disjoint-sum carrier. -/
noncomputable def edgeGameUnsatIncidences
    (G : EdgeGame X Y S S E) (τ : Assignment (X ⊕ Y) S) : Finset E := by
  classical
  exact (Finset.univ : Finset E).filter
    (fun e => ¬ G.accept e (τ (Sum.inl (G.left e)))
      (τ (Sum.inr (G.right e))))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq E] [Nonempty E] in
theorem edgeGameConstraintGraph_unsatCount_eq
    (G : EdgeGame X Y S S E) (τ : Assignment (X ⊕ Y) S) :
    (edgeGameConstraintGraph G).unsatCount τ =
      (edgeGameUnsatIncidences G τ).card := by
  classical
  unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges
    edgeGameConstraintGraph edgeGameConstraintEdge
  rw [Multiset.filter_map]
  rw [Multiset.card_map]
  rw [← Finset.filter_val, ← Finset.card_def]
  apply congrArg Finset.card
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  simp [SatisfiesEdge, edgeGameUnsatIncidences]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq E] in
theorem edgeGameConstraintGraph_unsatFracOn_eq_one_sub_winProb
    (G : EdgeGame X Y S S E) (τ : Assignment (X ⊕ Y) S)
    (hq : G.q = FDist.uniform E) :
    (edgeGameConstraintGraph G).unsatFracOn τ =
      1 - G.winProb (edgeGameStrategyOfAssignment τ) := by
  classical
  have hcount := edgeGameConstraintGraph_unsatCount_eq G τ
  rw [ConstraintGraph.unsatFracOn, edgeGameConstraintGraph_numEdges G, hcount]
  rw [show G.winProb (edgeGameStrategyOfAssignment τ) =
      (FDist.uniform E).prob
        (fun e => G.accept e (τ (Sum.inl (G.left e)))
          (τ (Sum.inr (G.right e)))) by
    simp only [EdgeGame.winProb, EdgeGame.wins, edgeGameStrategyOfAssignment, hq]]
  rw [FDist.uniform_prob_eq_average_indicator]
  have hsplit' : ∀ P : E → Prop,
      (∑ e : E, if ¬ P e then (1 : ℝ) else 0) +
          (∑ e : E, if P e then (1 : ℝ) else 0) =
        (Fintype.card E : ℝ) := by
    intro P
    rw [← Finset.sum_add_distrib]
    rw [← show (∑ e : E, (1 : ℝ)) = (Fintype.card E : ℝ) by simp]
    apply Finset.sum_congr rfl
    intro e he
    by_cases h : P e <;> simp [h]
  have hsplit := hsplit' (fun e => G.accept e (τ (Sum.inl (G.left e)))
    (τ (Sum.inr (G.right e))))
  have hbad :
      ((edgeGameUnsatIncidences G τ).card : ℝ) =
        ∑ e : E, if ¬ G.accept e (τ (Sum.inl (G.left e)))
          (τ (Sum.inr (G.right e))) then (1 : ℝ) else 0 := by
    unfold edgeGameUnsatIncidences
    rw [Finset.card_filter]
    norm_cast
  rw [hbad]
  have hE : (Fintype.card E : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp [hE]
  linarith [hsplit]

omit [DecidableEq E] in
/-- For a uniformly sampled source game, the `UNSAT` value of `edgeGameConstraintGraph G` is
`1 - G.value`. -/
theorem edgeGameConstraintGraph_UNSAT_eq_one_sub_value
    [Nonempty S] (G : EdgeGame X Y S S E)
    (hq : G.q = FDist.uniform E) :
    (edgeGameConstraintGraph G).UNSAT = 1 - G.value := by
  classical
  apply le_antisymm
  · have hvalue : G.value ≤ 1 - (edgeGameConstraintGraph G).UNSAT := by
      apply G.value_le_of_forall_strategy
      intro σ
      have hmin := (edgeGameConstraintGraph G).UNSAT_le
        (edgeGameAssignmentOfStrategy σ)
      have hfrac := edgeGameConstraintGraph_unsatFracOn_eq_one_sub_winProb
        G (edgeGameAssignmentOfStrategy σ) hq
      rw [edgeGameStrategyOfAssignment_of_strategy] at hfrac
      linarith
    linarith
  · obtain ⟨τ, hτ⟩ := (edgeGameConstraintGraph G).exists_unsatFracOn_eq_UNSAT
    have hfrac := edgeGameConstraintGraph_unsatFracOn_eq_one_sub_winProb G τ hq
    have hwin := G.strategyValue_le_value (edgeGameStrategyOfAssignment τ)
    linarith

omit [DecidableEq E] in
/-- Rejection bound for the occurrence-local powering carrier: for a `D`-biregular, uniformly
sampled source game, `1 - value` is at most an explicit constant times the `UNSAT` value of the
two-step power of `occurrenceSupportRegularizedCompleteCompose` of its constraint graph.
The constant depends on the local alphabet and on the regularization padding; the factor-free
comparison of Step 3 of the appendix is a different statement. -/
theorem edgeGame_source_UNSAT_le_constant_mul_power_UNSAT
    [Nonempty S] (G : EdgeGame X Y S S E) {D : ℕ}
    (hreg : G.IsBiregular D) (hq : G.q = FDist.uniform E) :
    1 - G.value ≤
      (Fintype.card (occurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
        (power (occurrenceSupportRegularizedCompleteCompose (edgeGameConstraintGraph G))
          (occurrenceSupportRegularizedCompleteCompose_isRegular
            (edgeGameConstraintGraph G)) 2).UNSAT := by
  have hgraph : (edgeGameConstraintGraph G).IsRegular D :=
    edgeGameConstraintGraph_isRegular_of_biregular G hreg
  have hE : 0 < (edgeGameConstraintGraph G).numEdges := by
    rw [edgeGameConstraintGraph_numEdges G]
    exact_mod_cast Fintype.card_pos
  have hbound :=
    occurrenceSupportRegularizedCompleteCompose_source_UNSAT_le_constant_mul_power_UNSAT
      (edgeGameConstraintGraph G) hgraph
      (occurrenceSupportRegularizedCompleteCompose_isRegular
        (edgeGameConstraintGraph G)) hE
  rw [edgeGameConstraintGraph_UNSAT_eq_one_sub_value G hq] at hbound
  exact hbound

/-! ## The concrete Step-2 composition -/

omit [DecidableEq X] [DecidableEq Y] [DecidableEq E] [Nonempty E] in
/-- The occurrence-local Hadamard composition has one uniform gadget edge block
per explicit source incidence. -/
theorem edgeGame_occHadLongCodeCompose_numEdges
    (G : EdgeGame X Y S S E) :
    (occHadLongCodeCompose (edgeGameConstraintGraph G)).numEdges =
      Fintype.card E * hadBalancedGadgetEdgesCount S := by
  rw [occHadLongCodeCompose_numEdges, edgeGameConstraintGraph_numEdges]

omit [DecidableEq E] in
/-- Soundness of the occurrence-local Hadamard composition (Step 2 of the appendix): the `UNSAT`
value of the composed graph is at least the tester's soundness constant `beta` times
`1 - value` of the source game. This does not assert the factor-free powering comparison of
Step 3. -/
theorem edgeGame_occHadLongCodeCompose_unsat_lb
    [Nonempty S] (G : EdgeGame X Y S S E)
    (hq : G.q = FDist.uniform E) :
    (hadamardSourceLongCodeListDecoderTester
        (V := X ⊕ Y) (S := S) fkn_FirstTwoLevels).beta *
        (1 - G.value) ≤
      (occHadLongCodeCompose (edgeGameConstraintGraph G)).UNSAT := by
  have h :=
    occHadLongCodeCompose_concrete_unsat_lb
      (fkn_FirstTwoLevels := fkn_FirstTwoLevels)
      (G := edgeGameConstraintGraph G)
  rw [edgeGameConstraintGraph_UNSAT_eq_one_sub_value G hq] at h
  exact h

omit [DecidableEq E] in
/-- Satisfiable explicit source games remain satisfiable after the concrete
occurrence-local Hadamard composition. -/
theorem edgeGame_occHadLongCodeCompose_completeness
    [Nonempty S] (G : EdgeGame X Y S S E)
    (hq : G.q = FDist.uniform E) (hvalue : G.value = 1) :
    (occHadLongCodeCompose (edgeGameConstraintGraph G)).UNSAT = 0 := by
  apply occHadLongCodeCompose_completeness
  rw [edgeGameConstraintGraph_UNSAT_eq_one_sub_value G hq]
  linarith

omit [DecidableEq X] [DecidableEq Y] [DecidableEq E] [Nonempty E] in
/-- The Step-2 composition has size linear in the number of vertices and incidences of the source
game, with a factor depending only on the source alphabet. -/
theorem edgeGame_occHadLongCodeCompose_size_le
    (G : EdgeGame X Y S S E) :
    (occHadLongCodeCompose (edgeGameConstraintGraph G)).size ≤
      (occHadGVarVertexFactor S + hadBalancedGadgetEdgesCount S) *
        (Fintype.card (X ⊕ Y) + Fintype.card E) := by
  have h := occHadLongCodeCompose_size_le_factor (edgeGameConstraintGraph G)
  have hsize :
      (edgeGameConstraintGraph G).size =
        Fintype.card (X ⊕ Y) + Fintype.card E := by
    unfold ConstraintGraph.size
    change Fintype.card (X ⊕ Y) + (edgeGameConstraintGraph G).numEdges =
      Fintype.card (X ⊕ Y) + Fintype.card E
    rw [edgeGameConstraintGraph_numEdges G]
  rw [hsize] at h
  exact h

end

end Games.MRY
