import PCP.Dinur.MainStep.RoutedOccurrence
import PCP.Dinur.MainStep.VariableIteration

/-!
# Iterating the degree-reduction and amplification round

Iteration of the one-round step of `PCP.Dinur.MainStep.RoutedOccurrence` (routed `prep₁`,
occurrence powering, Hadamard-source long-code composition) for the almost-linear version of
Dinur's gap amplification (I. Dinur, *The PCP theorem by gap amplification*). The output of a
round lives on a vertex type that depends on the input graph, so a graph is packaged together
with its vertex type and a positive edge count as a `PositiveGraphState`; rounds then become a
map on states, and their size and gap sequences satisfy the recurrences of
`PCP.Dinur.MainStep.VariableIteration`.

The main result, `exists_positiveGraphState_fin8_tail_of_polylog_gap`, takes a graph over
`Fin 8` with gap at least `1/(log₂ n + 2)^p` to constant gap in `O(p · log log n)` rounds with
size blowup `B^{O(p · log log n)}`. It is proved from the preprocessing, powering and long-code
results; no form of the PCP theorem is assumed.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
namespace RoutedPrep1

open scoped BigOperators

noncomputable section

/-- A constraint graph over the alphabet `S` together with its vertex type, the vertex type's
`Fintype` and `DecidableEq` instances, and the fact that it has at least one edge (needed to
apply the next round). -/
structure PositiveGraphState (S : Type) [Fintype S] [DecidableEq S] where
  V : Type
  fintype : Fintype V
  decidableEq : DecidableEq V
  graph : ConstraintGraph V S
  numEdges_pos : 0 < graph.numEdges

namespace PositiveGraphState

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

instance (st : PositiveGraphState S) : Fintype st.V :=
  st.fintype

instance (st : PositiveGraphState S) : DecidableEq st.V :=
  st.decidableEq

/-- The `UNSAT` value of a graph state. -/
def gap (st : PositiveGraphState S) : ℝ :=
  st.graph.UNSAT

/-- The real-valued size of a graph state. -/
def rsize (st : PositiveGraphState S) : ℝ :=
  (st.graph.size : ℝ)

/-- The `k`-fold iterate of a map on graph states. -/
def iterate (next : PositiveGraphState S → PositiveGraphState S) :
    ℕ → PositiveGraphState S → PositiveGraphState S
  | 0, st => st
  | k + 1, st => next (iterate next k st)

omit [Nonempty S] in
@[simp]
theorem iterate_zero (next : PositiveGraphState S → PositiveGraphState S)
    (st : PositiveGraphState S) :
    iterate next 0 st = st := by
  rfl

omit [Nonempty S] in
@[simp]
theorem iterate_succ (next : PositiveGraphState S → PositiveGraphState S)
    (k : ℕ) (st : PositiveGraphState S) :
    iterate next (k + 1) st = next (iterate next k st) := by
  rfl

end PositiveGraphState

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

/-- One round as a map on graph states, with constants fixed in advance: there are `β > 0` and
`T` such that `γ = routedPrep1OccurrenceHadamardAlphaFloor E β T` and
`B = routedPrep1OccurrenceHadamardSizeBound E β T` satisfy `0 < γ ≤ 1 ≤ B`, and every state
`st` over `S` has a successor state `st'` over `Fin 8` with `min(2 · gap st, γ) ≤ gap st'`,
`gap st = 0 → gap st' = 0`, and `rsize st' ≤ B · rsize st`. This restates
`exists_routedPrep1_occurrence_hadamardLongCode_uniform_chosen_step` for states. -/
theorem exists_positiveGraphState_routedHadamard_next_uniform
    (E : EdgeExpanderSupply S) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ,
      let gamma := routedPrep1OccurrenceHadamardAlphaFloor E β T
      let B := routedPrep1OccurrenceHadamardSizeBound E β T
      0 < gamma ∧ gamma ≤ 1 ∧ 1 ≤ B ∧
        ∀ st : PositiveGraphState S,
          ∃ st' : PositiveGraphState (Fin 8),
            min (2 * st.gap) gamma ≤ st'.gap ∧
            (st.gap = 0 → st'.gap = 0) ∧
            st'.rsize ≤ B * st.rsize := by
  classical
  obtain ⟨β, hβ, T, hgamma_pos, hgamma_le_one, hB_ge_one, hstep⟩ :=
    exists_routedPrep1_occurrence_hadamardLongCode_uniform_chosen_step E
  refine ⟨β, hβ, T, ?_⟩
  simp only
  refine ⟨hgamma_pos, hgamma_le_one, hB_ge_one, ?_⟩
  intro st
  obtain ⟨X, lam, hregX, t, hloopsX, hnull, hW, _ht, _htub, hsound, hcomplete,
    hnumEdges, hsize⟩ := hstep st.graph st.numEdges_pos
  let Gnext := routedPrep1OccurrenceHadamardLongCodeStep E st.graph st.numEdges_pos X hregX t
  let st' : PositiveGraphState (Fin 8) :=
    { V :=
        LongCode.OccHadGVar
          (occurrencePower (prep1ToFinOfSupply E st.graph) X
            (prep1ToFinOfSupply_isRegular E st.graph) hregX t)
      fintype := inferInstance
      decidableEq := inferInstance
      graph := Gnext
      numEdges_pos := by
        simpa [Gnext] using hnumEdges }
  refine ⟨st', ?_, ?_, ?_⟩
  · simpa [PositiveGraphState.gap, st', Gnext] using hsound
  · intro hgap
    have hcomplete' := hcomplete (by simpa [PositiveGraphState.gap] using hgap)
    simpa [PositiveGraphState.gap, st', Gnext] using hcomplete'
  · simpa [PositiveGraphState.rsize, st', Gnext] using hsize

/-- Iteration over `Fin 8` from an inverse-polylogarithmic gap: there are constants
`0 < γ ≤ 1` and `B ≥ 1` such that for every state `st0` over `Fin 8` and all `n, p` with
`1/(log₂ n + 2)^p ≤ gap st0`, some `k ≤ m := p · (log₂(log₂ n + 2) + 1) + 1` and state `stK`
satisfy `γ ≤ gap stK`, `gap st0 = 0 → gap stK = 0`, and `rsize stK ≤ B^m · rsize st0`. This
is the final `O(log log n)`-round phase of the almost-linear construction; the zero-gap clause
gives completeness.

The seed state is arbitrary. For satisfiability instances, Dinur's paper obtains it from the
Ben-Sasson–Sudan short PCP (Lemma 8.3). -/
theorem exists_positiveGraphState_fin8_tail_of_polylog_gap
    (E : EdgeExpanderSupply (Fin 8)) :
    ∃ gamma B : ℝ, 0 < gamma ∧ gamma ≤ 1 ∧ 1 ≤ B ∧
      ∀ (st0 : PositiveGraphState (Fin 8)) (n p : ℕ),
        1 / ((Nat.log 2 n : ℝ) + 2) ^ p ≤ st0.gap →
          ∃ k, k ≤ p * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1 ∧
            ∃ stK : PositiveGraphState (Fin 8),
              gamma ≤ stK.gap ∧
              (st0.gap = 0 → stK.gap = 0) ∧
              stK.rsize ≤
                B ^ (p * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1) * st0.rsize := by
  classical
  obtain ⟨β, _hβ, T, hgamma_pos, hgamma_le_one, hB_ge_one, hnext⟩ :=
    exists_positiveGraphState_routedHadamard_next_uniform E
  let gamma := routedPrep1OccurrenceHadamardAlphaFloor E β T
  let B := routedPrep1OccurrenceHadamardSizeBound E β T
  refine ⟨gamma, B, hgamma_pos, hgamma_le_one, hB_ge_one, ?_⟩
  intro st0 n p hgstart
  let next : PositiveGraphState (Fin 8) → PositiveGraphState (Fin 8) :=
    fun st => Classical.choose (hnext st)
  let stSeq : ℕ → PositiveGraphState (Fin 8) :=
    fun i => PositiveGraphState.iterate next i st0
  let s : ℕ → ℝ := fun i => (stSeq i).rsize
  let g : ℕ → ℝ := fun i => (stSeq i).gap
  let C : ℕ → ℝ := fun _ => B
  let a : ℕ → ℝ := fun _ => 2
  have hs : ∀ i, s (i + 1) ≤ C i * s i := by
    intro i
    have hspec := Classical.choose_spec (hnext (stSeq i))
    exact by
      simpa [s, C, stSeq, next, PositiveGraphState.iterate] using hspec.2.2
  have hgrow : ∀ i, min (a i * g i) gamma ≤ g (i + 1) := by
    intro i
    have hspec := Classical.choose_spec (hnext (stSeq i))
    exact by
      simpa [g, a, gamma, stSeq, next, PositiveGraphState.iterate] using hspec.1
  have ha : ∀ i, (2 : ℝ) ≤ a i := by
    intro i
    simp [a]
  have hC : ∀ i, 0 ≤ C i := by
    intro i
    exact le_trans zero_le_one hB_ge_one
  have hCB : ∀ i, C i ≤ B := by
    intro i
    simp [C]
  have hs0 : 0 ≤ s 0 := by
    simp [s, stSeq, PositiveGraphState.rsize]
  have hzero_seq : ∀ i, st0.gap = 0 → (stSeq i).gap = 0 := by
    intro i
    induction i with
    | zero =>
        intro hzero
        simp [stSeq, hzero]
    | succ i ih =>
        intro hzero
        have hprev : (stSeq i).gap = 0 := ih hzero
        have hspec := Classical.choose_spec (hnext (stSeq i))
        have hnext_zero : (next (stSeq i)).gap = 0 := hspec.2.1 hprev
        simpa [stSeq, next, PositiveGraphState.iterate] using hnext_zero
  obtain ⟨k, hk, hgap, hsize⟩ :=
    VariableIteration.variable_iteration_master
      (s := s) (g := g) (C := C) (a := a) (γ := gamma) (B := B)
      (n := n) (p := p) hs hgrow ha hC hCB hB_ge_one hgamma_pos
      hgamma_le_one hs0 (by simpa [g, stSeq] using hgstart)
  refine ⟨k, hk, stSeq k, ?_, ?_, ?_⟩
  · simpa [g] using hgap
  · exact hzero_seq k
  · simpa [s, stSeq, PositiveGraphState.iterate] using hsize

end

end RoutedPrep1
end ConstraintGraph
end
end PCP.Dinur
