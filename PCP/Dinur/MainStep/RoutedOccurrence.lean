import PCP.Dinur.Preprocess.RoutedSupply
import PCP.Dinur.MainStep.OccurrenceLongCode

/-!
# Degree reduction followed by one round of the main step

This module composes the degree-reduction step `prep₁` of Lemma 4.1 of I. Dinur, *The PCP
theorem by gap amplification*, in its routed form with clouds from an expander family
`E : EdgeExpanderSupply S` and vertex type relabelled to `Fin n`
(`prep1ToFinOfSupply`, from `PCP.Dinur.Preprocess.RoutedSupply`), with the one-round main
step of `PCP.Dinur.MainStep.OccurrenceLongCode`: occurrence powering of `prep₁ G + X` for a
Reingold–Vadhan–Wigderson (RVW) null expander `X`, then long-code composition.

The side condition `0 < G.numEdges` makes the cloud vertex type nonempty. The soundness loss of
`prep₁` is the factor `prep1ToFinSoundnessFactor E G`, which equals `1/((E.d + 1)(K + 1))`
with `K = edgeExpanderSupplyK E`; choosing the
powering length `t` so that the amplification is at least `2 · (E.d + 1)(K + 1)` compensates it
and gives `min(2 · UNSAT(G), α) ≤ UNSAT` relative to the original graph.

The results are given for both long-code testers. For the one-hot-source tester the choice of
`t` needs a lower bound on its alphabet-dependent rejection factor as a hypothesis. For the
Hadamard-source tester, whose rejection factor is constant, `t` is chosen below an explicit
ceiling, and `exists_routedPrep1_occurrence_hadamardLongCode_uniform_chosen_step` gives one round
with gap ceiling and size factor fixed in advance for all input graphs over the alphabet `S`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
namespace RoutedPrep1

open scoped BigOperators

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]

/-- Routed `prep₁` with clouds from `E`, followed by the one-hot-source round
`occurrenceLongCodeStep` with null expander `X` and powering length `t`. The hypothesis
`0 < G.numEdges` supplies the `Nonempty` instance on the cloud vertex type. -/
noncomputable def routedPrep1OccurrenceLongCodeStep
    (E : EdgeExpanderSupply S) (G : ConstraintGraph V S)
    (hnumEdges : 0 < G.numEdges)
    (X : ConstraintGraph (Fin (Fintype.card (CloudVertex G))) S) {D : ℕ}
    (hregX : X.IsRegularWithLoops D) (t : ℕ) :
    ConstraintGraph
      (LongCode.OccGVar
        (occurrencePower (prep1ToFinOfSupply E G) X
          (prep1ToFinOfSupply_isRegular E G) hregX t)) (Fin 8) :=
  let : Nonempty (Fin (Fintype.card (CloudVertex G))) :=
    ⟨⟨0, by
      have hn : 2 ≤ Fintype.card (CloudVertex G) :=
        two_le_card_cloudVertex_of_numEdges_pos G hnumEdges
      omega⟩⟩
  occurrenceLongCodeStep (prep1ToFinOfSupply E G) X
    (prep1ToFinOfSupply_isRegular E G) hregX t

/-- Routed `prep₁` with clouds from `E`, followed by the Hadamard-source round
`occurrenceHadamardLongCodeStep`, whose rejection factor is independent of the alphabet. -/
noncomputable def routedPrep1OccurrenceHadamardLongCodeStep
    (E : EdgeExpanderSupply S) (G : ConstraintGraph V S)
    (hnumEdges : 0 < G.numEdges)
    (X : ConstraintGraph (Fin (Fintype.card (CloudVertex G))) S) {D : ℕ}
    (hregX : X.IsRegularWithLoops D) (t : ℕ) :
    ConstraintGraph
      (LongCode.OccHadGVar
        (occurrencePower (prep1ToFinOfSupply E G) X
          (prep1ToFinOfSupply_isRegular E G) hregX t)) (Fin 8) :=
  let : Nonempty (Fin (Fintype.card (CloudVertex G))) :=
    ⟨⟨0, by
      have hn : 2 ≤ Fintype.card (CloudVertex G) :=
        two_le_card_cloudVertex_of_numEdges_pos G hnumEdges
      omega⟩⟩
  occurrenceHadamardLongCodeStep (prep1ToFinOfSupply E G) X
    (prep1ToFinOfSupply_isRegular E G) hregX t

/-- The graph `routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t` has a positive number
of edges, so the next round can be applied to it. -/
theorem routedPrep1OccurrenceLongCodeStep_numEdges_pos
    (E : EdgeExpanderSupply S) (G : ConstraintGraph V S)
    (hnumEdges : 0 < G.numEdges)
    (X : ConstraintGraph (Fin (Fintype.card (CloudVertex G))) S) {D : ℕ}
    (hregX : X.IsRegularWithLoops D) (t : ℕ) :
    0 < (routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).numEdges := by
  classical
  have hn : 2 ≤ Fintype.card (CloudVertex G) :=
    two_le_card_cloudVertex_of_numEdges_pos G hnumEdges
  have : Nonempty (Fin (Fintype.card (CloudVertex G))) := ⟨⟨0, by omega⟩⟩
  have hdpos : 0 < E.d + 1 + D := by omega
  simpa [routedPrep1OccurrenceLongCodeStep] using
    occurrenceLongCodeStep_numEdges_pos
      (prep1ToFinOfSupply E G) X (prep1ToFinOfSupply_isRegular E G) hregX t hdpos

/-- The graph `routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t` has a positive
number of edges. -/
theorem routedPrep1OccurrenceHadamardLongCodeStep_numEdges_pos
    (E : EdgeExpanderSupply S) (G : ConstraintGraph V S)
    (hnumEdges : 0 < G.numEdges)
    (X : ConstraintGraph (Fin (Fintype.card (CloudVertex G))) S) {D : ℕ}
    (hregX : X.IsRegularWithLoops D) (t : ℕ) :
    0 < (routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).numEdges := by
  classical
  have hn : 2 ≤ Fintype.card (CloudVertex G) :=
    two_le_card_cloudVertex_of_numEdges_pos G hnumEdges
  have : Nonempty (Fin (Fintype.card (CloudVertex G))) := ⟨⟨0, by omega⟩⟩
  have hdpos : 0 < E.d + 1 + D := by omega
  simpa [routedPrep1OccurrenceHadamardLongCodeStep] using
    occurrenceHadamardLongCodeStep_numEdges_pos
      (prep1ToFinOfSupply E G) X (prep1ToFinOfSupply_isRegular E G) hregX t hdpos

/-- The size factor of one round (routed `prep₁`, then the Hadamard-source round with the fixed
null-expander degree `nullExpanderDegree` and powering length `t`) relative to the size of the
input graph: the local composition factor on the powered alphabet times
`(1 + (E.d + 1 + nullExpanderDegree)^t) · (nullExpanderDegree + 1) · (E.d + 3)`. -/
noncomputable def routedPrep1OccurrenceHadamardRoundSizeFactor
    (E : EdgeExpanderSupply S) (t : ℕ) : ℝ :=
  occurrenceHadamardLocalLongCodeComposeFactor
      (MultisetPowering.BallAlphabet
        (S := S) (E.d + 1 + nullExpanderDegree) t) *
    (((1 + (E.d + 1 + nullExpanderDegree) ^ t : ℕ) : ℝ) *
      (((nullExpanderDegree : ℝ) + 1) * (((E.d + 3 : ℕ) : ℝ))))

omit [Nonempty S] in
/-- The one-round size factor `routedPrep1OccurrenceHadamardRoundSizeFactor E t` is
nonnegative. -/
theorem routedPrep1OccurrenceHadamardRoundSizeFactor_nonneg
    (E : EdgeExpanderSupply S) (t : ℕ) :
    0 ≤ routedPrep1OccurrenceHadamardRoundSizeFactor E t := by
  unfold routedPrep1OccurrenceHadamardRoundSizeFactor
  exact mul_nonneg
    occurrenceHadamardLocalLongCodeComposeFactor_nonneg
    (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg
        (add_nonneg (Nat.cast_nonneg nullExpanderDegree) zero_le_one)
        (Nat.cast_nonneg _)))

omit [Nonempty S] in
/-- A bound on the one-round size factor uniform over powering lengths `t ≤ T0`: one plus the sum
of the (nonnegative) factors for `t = 0, …, T0`. A sum is used because the factor is not shown
to be monotone in `t`. -/
noncomputable def routedPrep1OccurrenceHadamardRoundSizeFactorBound
    (E : EdgeExpanderSupply S) (T0 : ℕ) : ℝ :=
  1 + ∑ t ∈ Finset.range (T0 + 1),
    routedPrep1OccurrenceHadamardRoundSizeFactor E t

omit [Nonempty S] in
/-- The finite bound is at least one, as required by
`VariableIteration.iterated_size_le_of_rounds_le`. -/
theorem one_le_routedPrep1OccurrenceHadamardRoundSizeFactorBound
    (E : EdgeExpanderSupply S) (T0 : ℕ) :
    1 ≤ routedPrep1OccurrenceHadamardRoundSizeFactorBound E T0 := by
  unfold routedPrep1OccurrenceHadamardRoundSizeFactorBound
  have hsum :
      0 ≤ ∑ t ∈ Finset.range (T0 + 1),
        routedPrep1OccurrenceHadamardRoundSizeFactor E t := by
    exact Finset.sum_nonneg fun t _ =>
      routedPrep1OccurrenceHadamardRoundSizeFactor_nonneg E t
  linarith

omit [Nonempty S] in
/-- For `t ≤ T0`, the one-round size factor at `t` is at most
`routedPrep1OccurrenceHadamardRoundSizeFactorBound E T0`. -/
theorem routedPrep1OccurrenceHadamardRoundSizeFactor_le_bound
    (E : EdgeExpanderSupply S) {T0 t : ℕ} (ht : t ≤ T0) :
    routedPrep1OccurrenceHadamardRoundSizeFactor E t ≤
      routedPrep1OccurrenceHadamardRoundSizeFactorBound E T0 := by
  unfold routedPrep1OccurrenceHadamardRoundSizeFactorBound
  have htmem : t ∈ Finset.range (T0 + 1) := by
    rw [Finset.mem_range]
    omega
  have hle_sum :
      routedPrep1OccurrenceHadamardRoundSizeFactor E t ≤
        ∑ u ∈ Finset.range (T0 + 1),
          routedPrep1OccurrenceHadamardRoundSizeFactor E u :=
    Finset.single_le_sum
      (fun u _ => routedPrep1OccurrenceHadamardRoundSizeFactor_nonneg E u) htmem
  linarith

omit [Nonempty S] in
/-- The upper bound on the selected powering length:
`hadamardOccurrenceChoiceCeil` with degrees `E.d + 1` and `nullExpanderDegree` and target
`2 · (E.d + 1)(K + 1)`, where `K = edgeExpanderSupplyK E`. -/
noncomputable def routedPrep1OccurrenceHadamardChoiceCeil
    (E : EdgeExpanderSupply S) (β : ℝ) (T : ℕ) : ℕ :=
  hadamardOccurrenceChoiceCeil (E.d + 1) nullExpanderDegree β
    (2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1))) T

omit [Nonempty S] in
/-- The gap ceiling of one round, `occurrenceHadamardLongCodeStepAlphaFloor β` at the length
bound `routedPrep1OccurrenceHadamardChoiceCeil E β T`; it does not depend on the input graph. -/
noncomputable def routedPrep1OccurrenceHadamardAlphaFloor
    (E : EdgeExpanderSupply S) (β : ℝ) (T : ℕ) : ℝ :=
  occurrenceHadamardLongCodeStepAlphaFloor β
    (routedPrep1OccurrenceHadamardChoiceCeil E β T)

omit [Nonempty S] in
/-- The size bound of one round, `routedPrep1OccurrenceHadamardRoundSizeFactorBound` at the
length bound `routedPrep1OccurrenceHadamardChoiceCeil E β T`; it does not depend on the input
graph. -/
noncomputable def routedPrep1OccurrenceHadamardSizeBound
    (E : EdgeExpanderSupply S) (β : ℝ) (T : ℕ) : ℝ :=
  routedPrep1OccurrenceHadamardRoundSizeFactorBound E
    (routedPrep1OccurrenceHadamardChoiceCeil E β T)

omit [Nonempty S] in
/-- The one-round size bound `routedPrep1OccurrenceHadamardSizeBound E β T` is at least one. -/
theorem one_le_routedPrep1OccurrenceHadamardSizeBound
    (E : EdgeExpanderSupply S) (β : ℝ) (T : ℕ) :
    1 ≤ routedPrep1OccurrenceHadamardSizeBound E β T := by
  unfold routedPrep1OccurrenceHadamardSizeBound
  exact one_le_routedPrep1OccurrenceHadamardRoundSizeFactorBound E _

omit [Nonempty S] in
/-- `routedPrep1OccurrenceHadamardRoundSizeFactor E t` in closed form, with the local composition
factor written as `occurrenceHadamardLongCodeLocalAlphabetFactor` of the powered alphabet size
`|S| ^ ballCap (E.d + 1 + nullExpanderDegree) t`. -/
theorem routedPrep1OccurrenceHadamardRoundSizeFactor_eq_alphabetFactor
    (E : EdgeExpanderSupply S) (t : ℕ) :
    routedPrep1OccurrenceHadamardRoundSizeFactor E t =
      (occurrenceHadamardLongCodeLocalAlphabetFactor
        ((Fintype.card S) ^ MultisetPowering.ballCap
          (E.d + 1 + nullExpanderDegree) t) : ℝ) *
        (((1 + (E.d + 1 + nullExpanderDegree) ^ t : ℕ) : ℝ) *
          (((nullExpanderDegree : ℝ) + 1) * (((E.d + 3 : ℕ) : ℝ)))) := by
  unfold routedPrep1OccurrenceHadamardRoundSizeFactor
  rw [occurrenceHadamardLocalLongCodeComposeFactor_ballAlphabet_eq]

/-- The Hadamard-source round after routed `prep₁` has size at most
`routedPrep1OccurrenceHadamardRoundSizeFactor E t · G.size`. -/
theorem routedPrep1OccurrenceHadamardLongCodeStep_size_le_source
    (E : EdgeExpanderSupply S) (G : ConstraintGraph V S)
    (hnumEdges : 0 < G.numEdges)
    (X : ConstraintGraph (Fin (Fintype.card (CloudVertex G))) S)
    (hregX : X.IsRegularWithLoops nullExpanderDegree) (t : ℕ) :
    ((routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).size : ℝ) ≤
      routedPrep1OccurrenceHadamardRoundSizeFactor E t * (G.size : ℝ) := by
  classical
  have hn : 2 ≤ Fintype.card (CloudVertex G) :=
    two_le_card_cloudVertex_of_numEdges_pos G hnumEdges
  have : Nonempty (Fin (Fintype.card (CloudVertex G))) := ⟨⟨0, by omega⟩⟩
  have hsize :=
    occurrenceHadamardLongCodeStep_size_le_succDegree
      (prep1ToFinOfSupply E G) X (prep1ToFinOfSupply_isRegular E G) hregX t
  have hprep := prep1ToFinOfSupply_size_le_source E G
  have hB : 0 ≤ (nullExpanderDegree : ℝ) + 1 :=
    add_nonneg (Nat.cast_nonneg nullExpanderDegree) zero_le_one
  have hA : 0 ≤ ((1 + (E.d + 1 + nullExpanderDegree) ^ t : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hF :
      0 ≤ occurrenceHadamardLocalLongCodeComposeFactor
        (MultisetPowering.BallAlphabet
          (S := S) (E.d + 1 + nullExpanderDegree) t) :=
    occurrenceHadamardLocalLongCodeComposeFactor_nonneg
  change
    ((occurrenceHadamardLongCodeStep (prep1ToFinOfSupply E G) X
      (prep1ToFinOfSupply_isRegular E G) hregX t).size : ℝ) ≤
      routedPrep1OccurrenceHadamardRoundSizeFactor E t * (G.size : ℝ)
  refine le_trans hsize ?_
  calc
    occurrenceHadamardLocalLongCodeComposeFactor
        (MultisetPowering.BallAlphabet
          (S := S) (E.d + 1 + nullExpanderDegree) t) *
      (((1 + (E.d + 1 + nullExpanderDegree) ^ t : ℕ) : ℝ) *
        (((nullExpanderDegree : ℝ) + 1) *
          ((prep1ToFinOfSupply E G).size : ℝ)))
        ≤
      occurrenceHadamardLocalLongCodeComposeFactor
        (MultisetPowering.BallAlphabet
          (S := S) (E.d + 1 + nullExpanderDegree) t) *
      (((1 + (E.d + 1 + nullExpanderDegree) ^ t : ℕ) : ℝ) *
        (((nullExpanderDegree : ℝ) + 1) *
          (((E.d + 3 : ℕ) : ℝ) * (G.size : ℝ)))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hprep hB) hA) hF
    _ = routedPrep1OccurrenceHadamardRoundSizeFactor E t * (G.size : ℝ) := by
        unfold routedPrep1OccurrenceHadamardRoundSizeFactor
        ring

/-- Routed `prep₁` followed by the one-hot-source doubling round, for a graph `G` with
`0 < G.numEdges`: there is a `D`-regular self-looped null expander `X` (`D ≥ 2`) with a
spectral-gap witness, and constants `β > 0`, `T`, such that for every `t ≥ T` with
`2 ≤ beta_t β √t (E.d + 1)/(E.d + 1 + D)` the ceiling `α = occurrenceLongCodeStepAlpha` satisfies
`0 < α ≤ 1` and `min(2 · prep1ToFinSoundnessFactor E G · UNSAT(G), α) ≤ UNSAT` of the round;
the round preserves `UNSAT = 0`; and its size is bounded by the closed alphabet factor times
`(1 + (E.d + 1 + D)^t)(D + 1) · |prep₁ G|`. -/
theorem exists_routedPrep1_occurrence_longCode_doubling_step
    (E : EdgeExpanderSupply S) (G : ConstraintGraph V S)
    (hnumEdges : 0 < G.numEdges) :
    ∃ (X : ConstraintGraph (Fin (Fintype.card (CloudVertex G))) S) (D : ℕ) (lam : ℝ)
      (hregX : X.IsRegularWithLoops D),
      2 ≤ D ∧ X.HasSelfLoops ∧
      (∀ σ : Assignment (Fin (Fintype.card (CloudVertex G))) S, X.unsatCount σ = 0) ∧
      Nonempty (SignedSpectralGapWitness X D lam) ∧
      (∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
        2 ≤
          (LongCode.concreteLongCodeAssignmentTester
            (V := Fin (Fintype.card (CloudVertex G)))
            (S := MultisetPowering.BallAlphabet (S := S) (E.d + 1 + D) t)).beta *
            β * Real.sqrt t *
              (((E.d + 1 : ℕ) : ℝ) / (((E.d + 1 : ℕ) : ℝ) + (D : ℝ))) →
        0 < occurrenceLongCodeStepAlpha
              (Fin (Fintype.card (CloudVertex G))) S (E.d + 1 + D) t β ∧
          occurrenceLongCodeStepAlpha
              (Fin (Fintype.card (CloudVertex G))) S (E.d + 1 + D) t β ≤ 1 ∧
          min (2 * (prep1ToFinSoundnessFactor E G * G.UNSAT))
              (occurrenceLongCodeStepAlpha
                (Fin (Fintype.card (CloudVertex G))) S (E.d + 1 + D) t β) ≤
            (routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).UNSAT) ∧
      (∀ t : ℕ, G.UNSAT = 0 →
        (routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).UNSAT = 0) ∧
      (∀ t : ℕ,
        ((routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).size : ℝ) ≤
          occurrenceLongCodeLocalAlphabetFactor
              ((Fintype.card S) ^ MultisetPowering.ballCap (E.d + 1 + D) t) *
            (((1 + (E.d + 1 + D) ^ t : ℕ) : ℝ) *
              (((D : ℝ) + 1) * ((prep1ToFinOfSupply E G).size : ℝ)))) := by
  classical
  have hn : 2 ≤ Fintype.card (CloudVertex G) :=
    two_le_card_cloudVertex_of_numEdges_pos G hnumEdges
  have : Nonempty (Fin (Fintype.card (CloudVertex G))) := ⟨⟨0, by omega⟩⟩
  obtain ⟨X, D, lam, hregX, hD, hloopsX, hnull, hW, hsound, hcomplete, hsize⟩ :=
    exists_nullExpander_occurrence_longCode_doubling_step
      (S := S) (n := Fintype.card (CloudVertex G)) hn
      (prep1ToFinOfSupply E G) (prep1ToFinOfSupply_isRegular E G)
  refine ⟨X, D, lam, hregX, hD, hloopsX, hnull, hW, ?_, ?_, ?_⟩
  · obtain ⟨β, hβ, T, hT⟩ := hsound
    refine ⟨β, hβ, T, fun t ht hchoice => ?_⟩
    obtain ⟨halpha_pos, halpha_le, hstep⟩ := hT t ht hchoice
    refine ⟨halpha_pos, halpha_le, ?_⟩
    have hprep := prep1ToFinOfSupply_soundness E G
    have htwo :
        2 * (prep1ToFinSoundnessFactor E G * G.UNSAT) ≤
          2 * (prep1ToFinOfSupply E G).UNSAT := by
      nlinarith
    exact le_trans (min_le_min htwo (le_refl _)) hstep
  · intro t hG
    have hprep0 : (prep1ToFinOfSupply E G).UNSAT = 0 := by
      rw [prep1ToFinOfSupply_UNSAT]
      exact prep1_completeness G (cloudEdgesOfSupply E G) hG
    simpa [routedPrep1OccurrenceLongCodeStep] using hcomplete t hprep0
  · intro t
    simpa [routedPrep1OccurrenceLongCodeStep] using hsize t

/-- `exists_routedPrep1_occurrence_longCode_doubling_step` with the factor `2` replaced by an
arbitrary `A > 0`: for `t ≥ T` with `A ≤ beta_t β √t (E.d + 1)/(E.d + 1 + D)`, the round
satisfies `min(A · prep1ToFinSoundnessFactor E G · UNSAT(G), α) ≤ UNSAT`. Taking `A` large
compensates the soundness loss of `prep₁`. -/
theorem exists_routedPrep1_occurrence_longCode_amplification_step
    (E : EdgeExpanderSupply S) (G : ConstraintGraph V S)
    (hnumEdges : 0 < G.numEdges) {A : ℝ} (hA : 0 < A) :
    ∃ (X : ConstraintGraph (Fin (Fintype.card (CloudVertex G))) S) (D : ℕ) (lam : ℝ)
      (hregX : X.IsRegularWithLoops D),
      2 ≤ D ∧ X.HasSelfLoops ∧
      (∀ σ : Assignment (Fin (Fintype.card (CloudVertex G))) S, X.unsatCount σ = 0) ∧
      Nonempty (SignedSpectralGapWitness X D lam) ∧
      (∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
        A ≤
          (LongCode.concreteLongCodeAssignmentTester
            (V := Fin (Fintype.card (CloudVertex G)))
            (S := MultisetPowering.BallAlphabet (S := S) (E.d + 1 + D) t)).beta *
            β * Real.sqrt t *
              (((E.d + 1 : ℕ) : ℝ) / (((E.d + 1 : ℕ) : ℝ) + (D : ℝ))) →
        0 < occurrenceLongCodeStepAlpha
              (Fin (Fintype.card (CloudVertex G))) S (E.d + 1 + D) t β ∧
          occurrenceLongCodeStepAlpha
              (Fin (Fintype.card (CloudVertex G))) S (E.d + 1 + D) t β ≤ 1 ∧
          min (A * (prep1ToFinSoundnessFactor E G * G.UNSAT))
              (occurrenceLongCodeStepAlpha
                (Fin (Fintype.card (CloudVertex G))) S (E.d + 1 + D) t β) ≤
            (routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).UNSAT) ∧
      (∀ t : ℕ, G.UNSAT = 0 →
        (routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).UNSAT = 0) ∧
      (∀ t : ℕ,
        ((routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).size : ℝ) ≤
          occurrenceLongCodeLocalAlphabetFactor
              ((Fintype.card S) ^ MultisetPowering.ballCap (E.d + 1 + D) t) *
            (((1 + (E.d + 1 + D) ^ t : ℕ) : ℝ) *
              (((D : ℝ) + 1) * ((prep1ToFinOfSupply E G).size : ℝ)))) := by
  classical
  have hn : 2 ≤ Fintype.card (CloudVertex G) :=
    two_le_card_cloudVertex_of_numEdges_pos G hnumEdges
  have : Nonempty (Fin (Fintype.card (CloudVertex G))) := ⟨⟨0, by omega⟩⟩
  obtain ⟨X, D, lam, hregX, hD, hloopsX, hnull, hW⟩ :=
    exists_nullExpanderWithLoops S (Fintype.card (CloudVertex G)) hn
  obtain ⟨WX⟩ := hW
  have hd2 : 2 ≤ E.d + 1 + D := le_trans hD (Nat.le_add_left D (E.d + 1))
  refine ⟨X, D, lam, hregX, hD, hloopsX, hnull, ⟨WX⟩, ?_, ?_, ?_⟩
  · obtain ⟨β, hβ, T, hT⟩ :=
      occurrenceLongCodeStep_amplification_data_of_witness_at_choice
        (A := A) (prep1ToFinOfSupply E G) X
        (prep1ToFinOfSupply_isRegular E G) hregX hloopsX WX hd2 hA
    refine ⟨β, hβ, T, fun t ht hchoice => ?_⟩
    obtain ⟨halpha_pos, halpha_le, hstep⟩ := hT t ht hchoice
    refine ⟨halpha_pos, halpha_le, ?_⟩
    have hprep := prep1ToFinOfSupply_soundness E G
    have hscaled :
        A * (prep1ToFinSoundnessFactor E G * G.UNSAT) ≤
          A * (prep1ToFinOfSupply E G).UNSAT :=
      mul_le_mul_of_nonneg_left hprep (le_of_lt hA)
    exact le_trans (min_le_min hscaled (le_refl _)) hstep
  · intro t hG
    have hprep0 : (prep1ToFinOfSupply E G).UNSAT = 0 := by
      rw [prep1ToFinOfSupply_UNSAT]
      exact prep1_completeness G (cloudEdgesOfSupply E G) hG
    simpa [routedPrep1OccurrenceLongCodeStep] using
      occurrenceLongCodeStep_completeness (prep1ToFinOfSupply E G) X
        (prep1ToFinOfSupply_isRegular E G) hregX hnull t hprep0
  · intro t
    have hsize :=
      occurrenceLongCodeStep_size_le_succDegree
        (prep1ToFinOfSupply E G) X (prep1ToFinOfSupply_isRegular E G) hregX t
    rw [occurrenceLocalLongCodeComposeFactor_ballAlphabet_eq] at hsize
    simpa [routedPrep1OccurrenceLongCodeStep] using hsize

/-- The case `A = 2 / prep1ToFinSoundnessFactor E G` of
`exists_routedPrep1_occurrence_longCode_amplification_step`: for `t ≥ T` with
`2 / prep1ToFinSoundnessFactor E G ≤ beta_t β √t (E.d + 1)/(E.d + 1 + D)`, the round satisfies
`min(2 · UNSAT(G), α) ≤ UNSAT`, relative to the original graph. -/
theorem exists_routedPrep1_occurrence_longCode_compensated_step
    (E : EdgeExpanderSupply S) (G : ConstraintGraph V S)
    (hnumEdges : 0 < G.numEdges) :
    ∃ (X : ConstraintGraph (Fin (Fintype.card (CloudVertex G))) S) (D : ℕ) (lam : ℝ)
      (hregX : X.IsRegularWithLoops D),
      2 ≤ D ∧ X.HasSelfLoops ∧
      (∀ σ : Assignment (Fin (Fintype.card (CloudVertex G))) S, X.unsatCount σ = 0) ∧
      Nonempty (SignedSpectralGapWitness X D lam) ∧
      (∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
        2 / prep1ToFinSoundnessFactor E G ≤
          (LongCode.concreteLongCodeAssignmentTester
            (V := Fin (Fintype.card (CloudVertex G)))
            (S := MultisetPowering.BallAlphabet (S := S) (E.d + 1 + D) t)).beta *
            β * Real.sqrt t *
              (((E.d + 1 : ℕ) : ℝ) / (((E.d + 1 : ℕ) : ℝ) + (D : ℝ))) →
        0 < occurrenceLongCodeStepAlpha
              (Fin (Fintype.card (CloudVertex G))) S (E.d + 1 + D) t β ∧
          occurrenceLongCodeStepAlpha
              (Fin (Fintype.card (CloudVertex G))) S (E.d + 1 + D) t β ≤ 1 ∧
          min (2 * G.UNSAT)
              (occurrenceLongCodeStepAlpha
                (Fin (Fintype.card (CloudVertex G))) S (E.d + 1 + D) t β) ≤
            (routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).UNSAT) ∧
      (∀ t : ℕ, G.UNSAT = 0 →
        (routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).UNSAT = 0) ∧
      (∀ t : ℕ,
        ((routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).size : ℝ) ≤
          occurrenceLongCodeLocalAlphabetFactor
              ((Fintype.card S) ^ MultisetPowering.ballCap (E.d + 1 + D) t) *
            (((1 + (E.d + 1 + D) ^ t : ℕ) : ℝ) *
              (((D : ℝ) + 1) * ((prep1ToFinOfSupply E G).size : ℝ)))) := by
  classical
  have hfactor_pos : 0 < prep1ToFinSoundnessFactor E G :=
    prep1ToFinSoundnessFactor_pos E G hnumEdges
  have hA : 0 < 2 / prep1ToFinSoundnessFactor E G :=
    div_pos (by norm_num) hfactor_pos
  obtain ⟨X, D, lam, hregX, hD, hloopsX, hnull, hW, hsound, hcomplete, hsize⟩ :=
    exists_routedPrep1_occurrence_longCode_amplification_step
      E G hnumEdges (A := 2 / prep1ToFinSoundnessFactor E G) hA
  refine ⟨X, D, lam, hregX, hD, hloopsX, hnull, hW, ?_, hcomplete, hsize⟩
  obtain ⟨β, hβ, T, hT⟩ := hsound
  refine ⟨β, hβ, T, fun t ht hchoice => ?_⟩
  obtain ⟨halpha_pos, halpha_le, hstep⟩ := hT t ht hchoice
  refine ⟨halpha_pos, halpha_le, ?_⟩
  have hcancel :
      (2 / prep1ToFinSoundnessFactor E G) *
          (prep1ToFinSoundnessFactor E G * G.UNSAT) = 2 * G.UNSAT := by
    field_simp [ne_of_gt hfactor_pos]
  rw [hcancel] at hstep
  exact hstep

/-- `exists_routedPrep1_occurrence_longCode_compensated_step` with the threshold written as
`2 / prep1ToFinSoundnessFactor E G = 2 (E.d + 1)(K + 1)`, `K = edgeExpanderSupplyK E`, which
depends only on the expander family. -/
theorem exists_routedPrep1_occurrence_longCode_constant_compensated_step
    (E : EdgeExpanderSupply S) (G : ConstraintGraph V S)
    (hnumEdges : 0 < G.numEdges) :
    ∃ (X : ConstraintGraph (Fin (Fintype.card (CloudVertex G))) S) (D : ℕ) (lam : ℝ)
      (hregX : X.IsRegularWithLoops D),
      2 ≤ D ∧ X.HasSelfLoops ∧
      (∀ σ : Assignment (Fin (Fintype.card (CloudVertex G))) S, X.unsatCount σ = 0) ∧
      Nonempty (SignedSpectralGapWitness X D lam) ∧
      (∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
        2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1)) ≤
          (LongCode.concreteLongCodeAssignmentTester
            (V := Fin (Fintype.card (CloudVertex G)))
            (S := MultisetPowering.BallAlphabet (S := S) (E.d + 1 + D) t)).beta *
            β * Real.sqrt t *
              (((E.d + 1 : ℕ) : ℝ) / (((E.d + 1 : ℕ) : ℝ) + (D : ℝ))) →
        0 < occurrenceLongCodeStepAlpha
              (Fin (Fintype.card (CloudVertex G))) S (E.d + 1 + D) t β ∧
          occurrenceLongCodeStepAlpha
              (Fin (Fintype.card (CloudVertex G))) S (E.d + 1 + D) t β ≤ 1 ∧
          min (2 * G.UNSAT)
              (occurrenceLongCodeStepAlpha
                (Fin (Fintype.card (CloudVertex G))) S (E.d + 1 + D) t β) ≤
            (routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).UNSAT) ∧
      (∀ t : ℕ, G.UNSAT = 0 →
        (routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).UNSAT = 0) ∧
      (∀ t : ℕ,
        ((routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).size : ℝ) ≤
          occurrenceLongCodeLocalAlphabetFactor
              ((Fintype.card S) ^ MultisetPowering.ballCap (E.d + 1 + D) t) *
            (((1 + (E.d + 1 + D) ^ t : ℕ) : ℝ) *
              (((D : ℝ) + 1) * ((prep1ToFinOfSupply E G).size : ℝ)))) := by
  classical
  obtain ⟨X, D, lam, hregX, hD, hloopsX, hnull, hW, hsound, hcomplete, hsize⟩ :=
    exists_routedPrep1_occurrence_longCode_compensated_step E G hnumEdges
  refine ⟨X, D, lam, hregX, hD, hloopsX, hnull, hW, ?_, hcomplete, hsize⟩
  obtain ⟨β, hβ, T, hT⟩ := hsound
  refine ⟨β, hβ, T, fun t ht hchoice => ?_⟩
  have htarget :
      2 / prep1ToFinSoundnessFactor E G =
        2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1)) := by
    rw [prep1ToFinSoundnessFactor_eq E G hnumEdges]
    have hC : (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1)) ≠ 0 := by
      positivity
    field_simp [hC]
  have hchoice' :
      2 / prep1ToFinSoundnessFactor E G ≤
        (LongCode.concreteLongCodeAssignmentTester
          (V := Fin (Fintype.card (CloudVertex G)))
          (S := MultisetPowering.BallAlphabet (S := S) (E.d + 1 + D) t)).beta *
          β * Real.sqrt t *
            (((E.d + 1 : ℕ) : ℝ) / (((E.d + 1 : ℕ) : ℝ) + (D : ℝ))) := by
    rwa [htarget]
  exact hT t ht hchoice'

/-- `exists_routedPrep1_occurrence_longCode_constant_compensated_step` with the null expander's
degree fixed to the constant `nullExpanderDegree`, so that both the threshold and the degree are
independent of the input graph. -/
theorem exists_routedPrep1_occurrence_longCode_fixedDegree_constant_step
    (E : EdgeExpanderSupply S) (G : ConstraintGraph V S)
    (hnumEdges : 0 < G.numEdges) :
    ∃ (X : ConstraintGraph (Fin (Fintype.card (CloudVertex G))) S) (lam : ℝ)
      (hregX : X.IsRegularWithLoops nullExpanderDegree),
      X.HasSelfLoops ∧
      (∀ σ : Assignment (Fin (Fintype.card (CloudVertex G))) S, X.unsatCount σ = 0) ∧
      Nonempty (SignedSpectralGapWitness X nullExpanderDegree lam) ∧
      (∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
        2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1)) ≤
          (LongCode.concreteLongCodeAssignmentTester
            (V := Fin (Fintype.card (CloudVertex G)))
            (S := MultisetPowering.BallAlphabet
              (S := S) (E.d + 1 + nullExpanderDegree) t)).beta *
            β * Real.sqrt t *
              (((E.d + 1 : ℕ) : ℝ) /
                (((E.d + 1 : ℕ) : ℝ) + (nullExpanderDegree : ℝ))) →
        0 < occurrenceLongCodeStepAlpha
              (Fin (Fintype.card (CloudVertex G))) S
              (E.d + 1 + nullExpanderDegree) t β ∧
          occurrenceLongCodeStepAlpha
              (Fin (Fintype.card (CloudVertex G))) S
              (E.d + 1 + nullExpanderDegree) t β ≤ 1 ∧
          min (2 * G.UNSAT)
              (occurrenceLongCodeStepAlpha
                (Fin (Fintype.card (CloudVertex G))) S
                (E.d + 1 + nullExpanderDegree) t β) ≤
            (routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).UNSAT) ∧
      (∀ t : ℕ, G.UNSAT = 0 →
        (routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).UNSAT = 0) ∧
      (∀ t : ℕ,
        ((routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).size : ℝ) ≤
          occurrenceLongCodeLocalAlphabetFactor
              ((Fintype.card S) ^
                MultisetPowering.ballCap (E.d + 1 + nullExpanderDegree) t) *
            (((1 + (E.d + 1 + nullExpanderDegree) ^ t : ℕ) : ℝ) *
              (((nullExpanderDegree : ℝ) + 1) *
                ((prep1ToFinOfSupply E G).size : ℝ)))) := by
  classical
  have hn : 2 ≤ Fintype.card (CloudVertex G) :=
    two_le_card_cloudVertex_of_numEdges_pos G hnumEdges
  have : Nonempty (Fin (Fintype.card (CloudVertex G))) := ⟨⟨0, by omega⟩⟩
  obtain ⟨X, hregX, hD, hloopsX, hnull, hW⟩ :=
    exists_nullExpanderWithLoops_fixedParameters S (Fintype.card (CloudVertex G)) hn
  have hfactor_pos : 0 < prep1ToFinSoundnessFactor E G :=
    prep1ToFinSoundnessFactor_pos E G hnumEdges
  have hA : 0 < 2 / prep1ToFinSoundnessFactor E G :=
    div_pos (by norm_num) hfactor_pos
  have hd2 : 2 ≤ E.d + 1 + nullExpanderDegree :=
    le_trans hD (Nat.le_add_left nullExpanderDegree (E.d + 1))
  refine ⟨X, nullExpanderLam, hregX, hloopsX, hnull, hW, ?_, ?_, ?_⟩
  · obtain ⟨β, hβ, T, hT⟩ :=
      occurrenceLongCodeStep_amplification_data_of_witness_at_choice
        (A := 2 / prep1ToFinSoundnessFactor E G) (prep1ToFinOfSupply E G) X
        (prep1ToFinOfSupply_isRegular E G) hregX hloopsX hW.some hd2 hA
    refine ⟨β, hβ, T, fun t ht hchoice => ?_⟩
    have htarget :
        2 / prep1ToFinSoundnessFactor E G =
          2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1)) := by
      rw [prep1ToFinSoundnessFactor_eq E G hnumEdges]
      have hC : (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1)) ≠ 0 := by
        have hdpos : (0 : ℝ) < ((E.d + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_pos E.d
        have hKpos : (0 : ℝ) < (edgeExpanderSupplyK E : ℝ) + 1 := by
          exact_mod_cast Nat.succ_pos (edgeExpanderSupplyK E)
        exact ne_of_gt (mul_pos hdpos hKpos)
      field_simp [hC]
    have hchoice' :
        2 / prep1ToFinSoundnessFactor E G ≤
          (LongCode.concreteLongCodeAssignmentTester
            (V := Fin (Fintype.card (CloudVertex G)))
            (S := MultisetPowering.BallAlphabet
              (S := S) (E.d + 1 + nullExpanderDegree) t)).beta *
            β * Real.sqrt t *
              (((E.d + 1 : ℕ) : ℝ) /
                (((E.d + 1 : ℕ) : ℝ) + (nullExpanderDegree : ℝ))) := by
      rwa [htarget]
    obtain ⟨halpha_pos, halpha_le, hstep⟩ := hT t ht hchoice'
    refine ⟨halpha_pos, halpha_le, ?_⟩
    have hprep := prep1ToFinOfSupply_soundness E G
    have hscaled :
        (2 / prep1ToFinSoundnessFactor E G) *
            (prep1ToFinSoundnessFactor E G * G.UNSAT) ≤
          (2 / prep1ToFinSoundnessFactor E G) * (prep1ToFinOfSupply E G).UNSAT :=
      mul_le_mul_of_nonneg_left hprep (le_of_lt hA)
    have htrans := le_trans (min_le_min hscaled (le_refl _)) hstep
    have hcancel :
        (2 / prep1ToFinSoundnessFactor E G) *
            (prep1ToFinSoundnessFactor E G * G.UNSAT) = 2 * G.UNSAT := by
      field_simp [ne_of_gt hfactor_pos]
    rw [hcancel] at htrans
    exact htrans
  · intro t hG
    have hprep0 : (prep1ToFinOfSupply E G).UNSAT = 0 := by
      rw [prep1ToFinOfSupply_UNSAT]
      exact prep1_completeness G (cloudEdgesOfSupply E G) hG
    simpa [routedPrep1OccurrenceLongCodeStep] using
      occurrenceLongCodeStep_completeness (prep1ToFinOfSupply E G) X
        (prep1ToFinOfSupply_isRegular E G) hregX hnull t hprep0
  · intro t
    have hsize :=
      occurrenceLongCodeStep_size_le_succDegree
        (prep1ToFinOfSupply E G) X (prep1ToFinOfSupply_isRegular E G) hregX t
    rw [occurrenceLocalLongCodeComposeFactor_ballAlphabet_eq] at hsize
    change
      ((occurrenceLongCodeStep (prep1ToFinOfSupply E G) X
        (prep1ToFinOfSupply_isRegular E G) hregX t).size : ℝ) ≤
          occurrenceLongCodeLocalAlphabetFactor
              ((Fintype.card S) ^
                MultisetPowering.ballCap (E.d + 1 + nullExpanderDegree) t) *
            (((1 + (E.d + 1 + nullExpanderDegree) ^ t : ℕ) : ℝ) *
              (((nullExpanderDegree : ℝ) + 1) *
                ((prep1ToFinOfSupply E G).size : ℝ)))
    exact hsize

/-- Routed `prep₁` followed by the one-hot-source round at a chosen powering length, under a
hypothesis: if the tester's `beta` on `BallAlphabet (E.d + 1 + D) t` is at least some `βLC0 > 0`
for all `t ≥ T`, then some `t ≥ T` gives `0 < α ≤ 1` and
`min(2 · prep1ToFinSoundnessFactor E G · UNSAT(G), α) ≤ UNSAT`. This tester's `beta` decreases
with `t`, so the hypothesis is not discharged here; the Hadamard-source version
`exists_routedPrep1_occurrence_hadamardLongCode_chosen_step` does not need it. -/
theorem exists_routedPrep1_occurrence_longCode_chosen_step_of_beta_floor
    (E : EdgeExpanderSupply S) (G : ConstraintGraph V S)
    (hnumEdges : 0 < G.numEdges) :
    ∃ (X : ConstraintGraph (Fin (Fintype.card (CloudVertex G))) S) (D : ℕ) (lam : ℝ)
      (hregX : X.IsRegularWithLoops D),
      2 ≤ D ∧ X.HasSelfLoops ∧
      (∀ σ : Assignment (Fin (Fintype.card (CloudVertex G))) S, X.unsatCount σ = 0) ∧
      Nonempty (SignedSpectralGapWitness X D lam) ∧
      (∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ βLC0 : ℝ, 0 < βLC0 →
        (∀ t : ℕ, T ≤ t →
          βLC0 ≤
            (LongCode.concreteLongCodeAssignmentTester
              (V := Fin (Fintype.card (CloudVertex G)))
              (S := MultisetPowering.BallAlphabet (S := S) (E.d + 1 + D) t)).beta) →
        ∃ t : ℕ, T ≤ t ∧
          0 < occurrenceLongCodeStepAlpha
              (Fin (Fintype.card (CloudVertex G))) S (E.d + 1 + D) t β ∧
          occurrenceLongCodeStepAlpha
              (Fin (Fintype.card (CloudVertex G))) S (E.d + 1 + D) t β ≤ 1 ∧
          min (2 * (prep1ToFinSoundnessFactor E G * G.UNSAT))
              (occurrenceLongCodeStepAlpha
                (Fin (Fintype.card (CloudVertex G))) S (E.d + 1 + D) t β) ≤
            (routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).UNSAT) ∧
      (∀ t : ℕ, G.UNSAT = 0 →
        (routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).UNSAT = 0) ∧
      (∀ t : ℕ,
        ((routedPrep1OccurrenceLongCodeStep E G hnumEdges X hregX t).size : ℝ) ≤
          occurrenceLongCodeLocalAlphabetFactor
              ((Fintype.card S) ^ MultisetPowering.ballCap (E.d + 1 + D) t) *
            (((1 + (E.d + 1 + D) ^ t : ℕ) : ℝ) *
              (((D : ℝ) + 1) * ((prep1ToFinOfSupply E G).size : ℝ)))) := by
  classical
  have hn : 2 ≤ Fintype.card (CloudVertex G) :=
    two_le_card_cloudVertex_of_numEdges_pos G hnumEdges
  have : Nonempty (Fin (Fintype.card (CloudVertex G))) := ⟨⟨0, by omega⟩⟩
  obtain ⟨X, D, lam, hregX, hD, hloopsX, hnull, hW, hsound, hcomplete, hsize⟩ :=
    exists_routedPrep1_occurrence_longCode_doubling_step E G hnumEdges
  refine ⟨X, D, lam, hregX, hD, hloopsX, hnull, hW, ?_, hcomplete, hsize⟩
  obtain ⟨β, hβ, T, hT⟩ := hsound
  refine ⟨β, hβ, T, fun βLC0 hβLC0 hLC => ?_⟩
  have hdG : 0 < E.d + 1 := Nat.succ_pos E.d
  obtain ⟨t, ht, hchoice⟩ :=
    exists_occurrence_t_for_choice_of_beta_floor
      (V := Fin (Fintype.card (CloudVertex G))) (S := S)
      (dG := E.d + 1) (dX := D) hdG hβ hβLC0 T hLC
  obtain ⟨halpha_pos, halpha_le, hstep⟩ := hT t ht hchoice
  exact ⟨t, ht, halpha_pos, halpha_le, hstep⟩

/-- Routed `prep₁` followed by the Hadamard-source round at a chosen powering length: there are a
null expander `X` of degree `nullExpanderDegree`, `β > 0`, `T` and `t` with
`T ≤ t ≤ hadamardOccurrenceChoiceCeil …`, such that the round satisfies
`min(2 · UNSAT(G), α₀) ≤ UNSAT` and `min(2 · UNSAT(G), α) ≤ UNSAT` for the floor `α₀` and the
ceiling `α` (with `0 < α₀ ≤ α ≤ 1`), preserves `UNSAT = 0`, has positive edge count, and has size
at most the round size factor (and its uniform bound) times `G.size`. No hypothesis on the
rejection factor is needed, since the Hadamard tester's is a positive constant. -/
theorem exists_routedPrep1_occurrence_hadamardLongCode_chosen_step
    (E : EdgeExpanderSupply S) (G : ConstraintGraph V S)
    (hnumEdges : 0 < G.numEdges) :
    ∃ (X : ConstraintGraph (Fin (Fintype.card (CloudVertex G))) S) (lam : ℝ)
      (hregX : X.IsRegularWithLoops nullExpanderDegree)
      (β : ℝ) (T t : ℕ),
      X.HasSelfLoops ∧
      (∀ σ : Assignment (Fin (Fintype.card (CloudVertex G))) S, X.unsatCount σ = 0) ∧
      Nonempty (SignedSpectralGapWitness X nullExpanderDegree lam) ∧
      0 < β ∧
      T ≤ t ∧
      t ≤ hadamardOccurrenceChoiceCeil (E.d + 1) nullExpanderDegree β
        (2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1))) T ∧
      0 < occurrenceHadamardLongCodeStepAlpha
            (Fin (Fintype.card (CloudVertex G))) S
            (E.d + 1 + nullExpanderDegree) t β ∧
      occurrenceHadamardLongCodeStepAlpha
            (Fin (Fintype.card (CloudVertex G))) S
            (E.d + 1 + nullExpanderDegree) t β ≤ 1 ∧
      0 < occurrenceHadamardLongCodeStepAlphaFloor β
            (hadamardOccurrenceChoiceCeil (E.d + 1) nullExpanderDegree β
              (2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1))) T) ∧
      occurrenceHadamardLongCodeStepAlphaFloor β
            (hadamardOccurrenceChoiceCeil (E.d + 1) nullExpanderDegree β
              (2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1))) T) ≤ 1 ∧
      occurrenceHadamardLongCodeStepAlphaFloor β
            (hadamardOccurrenceChoiceCeil (E.d + 1) nullExpanderDegree β
              (2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1))) T) ≤
        occurrenceHadamardLongCodeStepAlpha
            (Fin (Fintype.card (CloudVertex G))) S
            (E.d + 1 + nullExpanderDegree) t β ∧
      min (2 * G.UNSAT)
          (occurrenceHadamardLongCodeStepAlphaFloor β
            (hadamardOccurrenceChoiceCeil (E.d + 1) nullExpanderDegree β
              (2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1))) T)) ≤
        (routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).UNSAT ∧
      min (2 * G.UNSAT)
          (occurrenceHadamardLongCodeStepAlpha
            (Fin (Fintype.card (CloudVertex G))) S
            (E.d + 1 + nullExpanderDegree) t β) ≤
        (routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).UNSAT ∧
      (G.UNSAT = 0 →
        (routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).UNSAT = 0) ∧
      0 < (routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).numEdges ∧
      ((routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).size : ℝ) ≤
        routedPrep1OccurrenceHadamardRoundSizeFactor E t * (G.size : ℝ) ∧
      1 ≤ routedPrep1OccurrenceHadamardRoundSizeFactorBound E
            (hadamardOccurrenceChoiceCeil (E.d + 1) nullExpanderDegree β
              (2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1))) T) ∧
      ((routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).size : ℝ) ≤
        routedPrep1OccurrenceHadamardRoundSizeFactorBound E
            (hadamardOccurrenceChoiceCeil (E.d + 1) nullExpanderDegree β
              (2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1))) T) *
          (G.size : ℝ) := by
  classical
  have hn : 2 ≤ Fintype.card (CloudVertex G) :=
    two_le_card_cloudVertex_of_numEdges_pos G hnumEdges
  have : Nonempty (Fin (Fintype.card (CloudVertex G))) := ⟨⟨0, by omega⟩⟩
  obtain ⟨X, hregX, hD, hloopsX, hnull, hW⟩ :=
    exists_nullExpanderWithLoops_fixedParameters S (Fintype.card (CloudVertex G)) hn
  have hfactor_pos : 0 < prep1ToFinSoundnessFactor E G :=
    prep1ToFinSoundnessFactor_pos E G hnumEdges
  have hA : 0 < 2 / prep1ToFinSoundnessFactor E G :=
    div_pos (by norm_num) hfactor_pos
  have hCpos :
      0 < 2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1)) := by
    have hdpos : (0 : ℝ) < ((E.d + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos E.d
    have hKpos : (0 : ℝ) < (edgeExpanderSupplyK E : ℝ) + 1 := by
      exact_mod_cast Nat.succ_pos (edgeExpanderSupplyK E)
    exact mul_pos (by norm_num) (mul_pos hdpos hKpos)
  have htarget :
      2 / prep1ToFinSoundnessFactor E G =
        2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1)) := by
    rw [prep1ToFinSoundnessFactor_eq E G hnumEdges]
    have hC : (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1)) ≠ 0 := by
      have hdpos : (0 : ℝ) < ((E.d + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos E.d
      have hKpos : (0 : ℝ) < (edgeExpanderSupplyK E : ℝ) + 1 := by
        exact_mod_cast Nat.succ_pos (edgeExpanderSupplyK E)
      exact ne_of_gt (mul_pos hdpos hKpos)
    field_simp [hC]
  have hd2 : 2 ≤ E.d + 1 + nullExpanderDegree :=
    le_trans hD (Nat.le_add_left nullExpanderDegree (E.d + 1))
  obtain ⟨β, hβ, T, hT⟩ :=
    occurrenceHadamardLongCodeStep_soundness_degreeRatio_uniform_constants
      (S := S) (dG := E.d + 1) (dX := nullExpanderDegree)
      (lamX := nullExpanderLam) nullExpanderLam_lt_degree hd2
  obtain ⟨t, ht, htub, hchoice⟩ :=
    exists_hadamard_occurrence_t_for_threshold_bounded
      (dG := E.d + 1) (dX := nullExpanderDegree)
      (Nat.succ_pos E.d) hβ hCpos T
  have hchoice' :
      2 / prep1ToFinSoundnessFactor E G ≤
        occurrenceHadamardLongCodeBeta *
          β * Real.sqrt t *
            (((E.d + 1 : ℕ) : ℝ) / (((E.d + 1 : ℕ) : ℝ) + (nullExpanderDegree : ℝ))) := by
    rwa [htarget]
  have hraw :=
    hT (Fin (Fintype.card (CloudVertex G))) (prep1ToFinOfSupply E G) X
      (prep1ToFinOfSupply_isRegular E G) hregX hloopsX hW.some t ht
  have htpos : 0 < t := by
    by_contra ht0
    have htzero : t = 0 := Nat.eq_zero_of_not_pos ht0
    have hzero :
        occurrenceHadamardLongCodeBeta *
          β * Real.sqrt t *
            (((E.d + 1 : ℕ) : ℝ) / (((E.d + 1 : ℕ) : ℝ) + (nullExpanderDegree : ℝ))) = 0 := by
      rw [htzero]
      simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_mul]
    rw [hzero] at hchoice'
    exact (not_lt_of_ge hchoice' hA).elim
  have halpha_pos :
      0 < occurrenceHadamardLongCodeStepAlpha
            (Fin (Fintype.card (CloudVertex G))) S
            (E.d + 1 + nullExpanderDegree) t β :=
    occurrenceHadamardLongCodeStepAlpha_pos (V := Fin (Fintype.card (CloudVertex G)))
      (S := S) hβ htpos
  have halpha_le :
      occurrenceHadamardLongCodeStepAlpha
            (Fin (Fintype.card (CloudVertex G))) S
            (E.d + 1 + nullExpanderDegree) t β ≤ 1 :=
    occurrenceHadamardLongCodeStepAlpha_le_one
      (V := Fin (Fintype.card (CloudVertex G))) (S := S)
      (E.d + 1 + nullExpanderDegree) t β
  have hceil_pos :
      0 < hadamardOccurrenceChoiceCeil (E.d + 1) nullExpanderDegree β
        (2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1))) T :=
    lt_of_lt_of_le htpos htub
  have halpha_floor_pos :
      0 < occurrenceHadamardLongCodeStepAlphaFloor β
            (hadamardOccurrenceChoiceCeil (E.d + 1) nullExpanderDegree β
              (2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1))) T) :=
    occurrenceHadamardLongCodeStepAlphaFloor_pos hβ hceil_pos
  have halpha_floor_le_one :
      occurrenceHadamardLongCodeStepAlphaFloor β
            (hadamardOccurrenceChoiceCeil (E.d + 1) nullExpanderDegree β
              (2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1))) T) ≤ 1 :=
    occurrenceHadamardLongCodeStepAlphaFloor_le_one β _
  have halpha_floor_le :
      occurrenceHadamardLongCodeStepAlphaFloor β
            (hadamardOccurrenceChoiceCeil (E.d + 1) nullExpanderDegree β
              (2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1))) T) ≤
        occurrenceHadamardLongCodeStepAlpha
            (Fin (Fintype.card (CloudVertex G))) S
            (E.d + 1 + nullExpanderDegree) t β :=
    occurrenceHadamardLongCodeStepAlphaFloor_le_stepAlpha
      (V := Fin (Fintype.card (CloudVertex G))) (S := S) hβ htpos htub
  have hstep :=
    occurrenceHadamardLongCodeStep_soundness_amplifies_factor
      (prep1ToFinOfSupply E G) X (prep1ToFinOfSupply_isRegular E G) hregX
      (A := 2 / prep1ToFinSoundnessFactor E G)
      (hraw) hchoice'
      (occurrenceHadamardLongCodeStepAlpha_le_saturated
        (V := Fin (Fintype.card (CloudVertex G))) (S := S)
        (E.d + 1 + nullExpanderDegree) t β)
  have hselected_sound :
      min (2 * G.UNSAT)
          (occurrenceHadamardLongCodeStepAlpha
            (Fin (Fintype.card (CloudVertex G))) S
            (E.d + 1 + nullExpanderDegree) t β) ≤
        (routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).UNSAT := by
    have hprep := prep1ToFinOfSupply_soundness E G
    have hscaled :
        (2 / prep1ToFinSoundnessFactor E G) *
            (prep1ToFinSoundnessFactor E G * G.UNSAT) ≤
          (2 / prep1ToFinSoundnessFactor E G) * (prep1ToFinOfSupply E G).UNSAT :=
      mul_le_mul_of_nonneg_left hprep (le_of_lt hA)
    have htrans := le_trans (min_le_min hscaled (le_refl _)) hstep
    have hcancel :
        (2 / prep1ToFinSoundnessFactor E G) *
            (prep1ToFinSoundnessFactor E G * G.UNSAT) = 2 * G.UNSAT := by
      field_simp [ne_of_gt hfactor_pos]
    rw [hcancel] at htrans
    exact htrans
  have hfloor_sound :
      min (2 * G.UNSAT)
          (occurrenceHadamardLongCodeStepAlphaFloor β
            (hadamardOccurrenceChoiceCeil (E.d + 1) nullExpanderDegree β
              (2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1))) T)) ≤
        (routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).UNSAT :=
    le_trans (min_le_min (le_refl _) halpha_floor_le) hselected_sound
  refine ⟨X, nullExpanderLam, hregX, β, T, t, hloopsX, hnull, hW, hβ, ht,
    htub, halpha_pos, halpha_le, halpha_floor_pos, halpha_floor_le_one,
    halpha_floor_le, hfloor_sound, hselected_sound, ?_, ?_, ?_, ?_, ?_⟩
  · intro hG
    have hprep0 : (prep1ToFinOfSupply E G).UNSAT = 0 := by
      rw [prep1ToFinOfSupply_UNSAT]
      exact prep1_completeness G (cloudEdgesOfSupply E G) hG
    simpa [routedPrep1OccurrenceHadamardLongCodeStep] using
      occurrenceHadamardLongCodeStep_completeness (prep1ToFinOfSupply E G) X
        (prep1ToFinOfSupply_isRegular E G) hregX hnull t hprep0
  · exact routedPrep1OccurrenceHadamardLongCodeStep_numEdges_pos
      E G hnumEdges X hregX t
  · exact routedPrep1OccurrenceHadamardLongCodeStep_size_le_source
      E G hnumEdges X hregX t
  · exact one_le_routedPrep1OccurrenceHadamardRoundSizeFactorBound E _
  · have hsize := routedPrep1OccurrenceHadamardLongCodeStep_size_le_source
      E G hnumEdges X hregX t
    have hfactor :=
      routedPrep1OccurrenceHadamardRoundSizeFactor_le_bound (E := E) htub
    have hGsize : 0 ≤ (G.size : ℝ) := Nat.cast_nonneg _
    exact le_trans hsize (mul_le_mul_of_nonneg_right hfactor hGsize)

/-- One round with constants fixed in advance: for a fixed alphabet `S` and expander family `E`
there are `β > 0` and `T` such that the gap ceiling
`γ = routedPrep1OccurrenceHadamardAlphaFloor E β T` satisfies `0 < γ ≤ 1`, the size bound
`B = routedPrep1OccurrenceHadamardSizeBound E β T` satisfies `1 ≤ B`, and every graph `G` over
`S` with `0 < G.numEdges` admits a null expander and a length
`T ≤ t ≤ routedPrep1OccurrenceHadamardChoiceCeil E β T` for which the round satisfies
`min(2 · UNSAT(G), γ) ≤ UNSAT`, preserves `UNSAT = 0`, has positive edge count and has size at
most `B · G.size`. This is the round iterated in `PCP.Dinur.MainStep.RoutedHadamardIteration`. -/
theorem exists_routedPrep1_occurrence_hadamardLongCode_uniform_chosen_step
    (E : EdgeExpanderSupply S) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ,
      0 < routedPrep1OccurrenceHadamardAlphaFloor E β T ∧
      routedPrep1OccurrenceHadamardAlphaFloor E β T ≤ 1 ∧
      1 ≤ routedPrep1OccurrenceHadamardSizeBound E β T ∧
      ∀ {W : Type*} [Fintype W] [DecidableEq W],
        ∀ (G : ConstraintGraph W S) (hnumEdges : 0 < G.numEdges),
          ∃ (X : ConstraintGraph (Fin (Fintype.card (CloudVertex G))) S) (lam : ℝ)
            (hregX : X.IsRegularWithLoops nullExpanderDegree) (t : ℕ),
            X.HasSelfLoops ∧
            (∀ σ : Assignment (Fin (Fintype.card (CloudVertex G))) S,
              X.unsatCount σ = 0) ∧
            Nonempty (SignedSpectralGapWitness X nullExpanderDegree lam) ∧
            T ≤ t ∧
            t ≤ routedPrep1OccurrenceHadamardChoiceCeil E β T ∧
            min (2 * G.UNSAT) (routedPrep1OccurrenceHadamardAlphaFloor E β T) ≤
              (routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).UNSAT ∧
            (G.UNSAT = 0 →
              (routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).UNSAT = 0) ∧
            0 < (routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).numEdges ∧
            ((routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).size : ℝ) ≤
              routedPrep1OccurrenceHadamardSizeBound E β T * (G.size : ℝ) := by
  classical
  have hCpos :
      0 < 2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1)) := by
    have hdpos : (0 : ℝ) < ((E.d + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos E.d
    have hKpos : (0 : ℝ) < (edgeExpanderSupplyK E : ℝ) + 1 := by
      exact_mod_cast Nat.succ_pos (edgeExpanderSupplyK E)
    exact mul_pos (by norm_num) (mul_pos hdpos hKpos)
  have hd2 : 2 ≤ E.d + 1 + nullExpanderDegree :=
    le_trans two_le_nullExpanderDegree
      (Nat.le_add_left nullExpanderDegree (E.d + 1))
  obtain ⟨β, hβ, T, hT⟩ :=
    occurrenceHadamardLongCodeStep_soundness_degreeRatio_uniform_constants
      (S := S) (dG := E.d + 1) (dX := nullExpanderDegree)
      (lamX := nullExpanderLam) nullExpanderLam_lt_degree hd2
  obtain ⟨t0, _ht0, htub0, hchoice0⟩ :=
    exists_hadamard_occurrence_t_for_threshold_bounded
      (dG := E.d + 1) (dX := nullExpanderDegree)
      (Nat.succ_pos E.d) hβ hCpos T
  have ht0pos : 0 < t0 := by
    by_contra ht0
    have htzero : t0 = 0 := Nat.eq_zero_of_not_pos ht0
    have hzero :
        occurrenceHadamardLongCodeBeta *
          β * Real.sqrt t0 *
            (((E.d + 1 : ℕ) : ℝ) / (((E.d + 1 : ℕ) : ℝ) + (nullExpanderDegree : ℝ))) = 0 := by
      rw [htzero]
      simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_mul]
    rw [hzero] at hchoice0
    exact (not_lt_of_ge hchoice0 hCpos).elim
  have htub0_named : t0 ≤ routedPrep1OccurrenceHadamardChoiceCeil E β T := by
    simpa [routedPrep1OccurrenceHadamardChoiceCeil] using htub0
  have hceil_pos : 0 < routedPrep1OccurrenceHadamardChoiceCeil E β T :=
    lt_of_lt_of_le ht0pos htub0_named
  have halpha_floor_pos :
      0 < routedPrep1OccurrenceHadamardAlphaFloor E β T := by
    unfold routedPrep1OccurrenceHadamardAlphaFloor
    exact occurrenceHadamardLongCodeStepAlphaFloor_pos hβ hceil_pos
  have halpha_floor_le_one :
      routedPrep1OccurrenceHadamardAlphaFloor E β T ≤ 1 := by
    unfold routedPrep1OccurrenceHadamardAlphaFloor
    exact occurrenceHadamardLongCodeStepAlphaFloor_le_one β _
  have hsizeBound_one : 1 ≤ routedPrep1OccurrenceHadamardSizeBound E β T :=
    one_le_routedPrep1OccurrenceHadamardSizeBound E β T
  refine ⟨β, hβ, T, halpha_floor_pos, halpha_floor_le_one, hsizeBound_one, ?_⟩
  intro W _ _ G hnumEdges
  have hn : 2 ≤ Fintype.card (CloudVertex G) :=
    two_le_card_cloudVertex_of_numEdges_pos G hnumEdges
  have : Nonempty (Fin (Fintype.card (CloudVertex G))) := ⟨⟨0, by omega⟩⟩
  obtain ⟨X, hregX, hD, hloopsX, hnull, hW⟩ :=
    exists_nullExpanderWithLoops_fixedParameters S (Fintype.card (CloudVertex G)) hn
  have hfactor_pos : 0 < prep1ToFinSoundnessFactor E G :=
    prep1ToFinSoundnessFactor_pos E G hnumEdges
  have hA : 0 < 2 / prep1ToFinSoundnessFactor E G :=
    div_pos (by norm_num) hfactor_pos
  have htarget :
      2 / prep1ToFinSoundnessFactor E G =
        2 * (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1)) := by
    rw [prep1ToFinSoundnessFactor_eq E G hnumEdges]
    have hC : (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1)) ≠ 0 := by
      have hdpos : (0 : ℝ) < ((E.d + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos E.d
      have hKpos : (0 : ℝ) < (edgeExpanderSupplyK E : ℝ) + 1 := by
        exact_mod_cast Nat.succ_pos (edgeExpanderSupplyK E)
      exact ne_of_gt (mul_pos hdpos hKpos)
    field_simp [hC]
  obtain ⟨t, ht, htub, hchoice⟩ :=
    exists_hadamard_occurrence_t_for_threshold_bounded
      (dG := E.d + 1) (dX := nullExpanderDegree)
      (Nat.succ_pos E.d) hβ hCpos T
  have htub_named : t ≤ routedPrep1OccurrenceHadamardChoiceCeil E β T := by
    simpa [routedPrep1OccurrenceHadamardChoiceCeil] using htub
  have hchoice' :
      2 / prep1ToFinSoundnessFactor E G ≤
        occurrenceHadamardLongCodeBeta *
          β * Real.sqrt t *
            (((E.d + 1 : ℕ) : ℝ) / (((E.d + 1 : ℕ) : ℝ) + (nullExpanderDegree : ℝ))) := by
    rwa [htarget]
  have hraw :=
    hT (Fin (Fintype.card (CloudVertex G))) (prep1ToFinOfSupply E G) X
      (prep1ToFinOfSupply_isRegular E G) hregX hloopsX hW.some t ht
  have htpos : 0 < t := by
    by_contra ht0
    have htzero : t = 0 := Nat.eq_zero_of_not_pos ht0
    have hzero :
        occurrenceHadamardLongCodeBeta *
          β * Real.sqrt t *
            (((E.d + 1 : ℕ) : ℝ) / (((E.d + 1 : ℕ) : ℝ) + (nullExpanderDegree : ℝ))) = 0 := by
      rw [htzero]
      simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_mul]
    rw [hzero] at hchoice'
    exact (not_lt_of_ge hchoice' hA).elim
  have halpha_floor_le :
      routedPrep1OccurrenceHadamardAlphaFloor E β T ≤
        occurrenceHadamardLongCodeStepAlpha
            (Fin (Fintype.card (CloudVertex G))) S
            (E.d + 1 + nullExpanderDegree) t β := by
    unfold routedPrep1OccurrenceHadamardAlphaFloor
      routedPrep1OccurrenceHadamardChoiceCeil
    exact occurrenceHadamardLongCodeStepAlphaFloor_le_stepAlpha
      (V := Fin (Fintype.card (CloudVertex G))) (S := S) hβ htpos htub
  have hstep :=
    occurrenceHadamardLongCodeStep_soundness_amplifies_factor
      (prep1ToFinOfSupply E G) X (prep1ToFinOfSupply_isRegular E G) hregX
      (A := 2 / prep1ToFinSoundnessFactor E G)
      (hraw) hchoice'
      (occurrenceHadamardLongCodeStepAlpha_le_saturated
        (V := Fin (Fintype.card (CloudVertex G))) (S := S)
        (E.d + 1 + nullExpanderDegree) t β)
  have hselected_sound :
      min (2 * G.UNSAT)
          (occurrenceHadamardLongCodeStepAlpha
            (Fin (Fintype.card (CloudVertex G))) S
            (E.d + 1 + nullExpanderDegree) t β) ≤
        (routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).UNSAT := by
    have hprep := prep1ToFinOfSupply_soundness E G
    have hscaled :
        (2 / prep1ToFinSoundnessFactor E G) *
            (prep1ToFinSoundnessFactor E G * G.UNSAT) ≤
          (2 / prep1ToFinSoundnessFactor E G) * (prep1ToFinOfSupply E G).UNSAT :=
      mul_le_mul_of_nonneg_left hprep (le_of_lt hA)
    have htrans := le_trans (min_le_min hscaled (le_refl _)) hstep
    have hcancel :
        (2 / prep1ToFinSoundnessFactor E G) *
            (prep1ToFinSoundnessFactor E G * G.UNSAT) = 2 * G.UNSAT := by
      field_simp [ne_of_gt hfactor_pos]
    rw [hcancel] at htrans
    exact htrans
  have hfloor_sound :
      min (2 * G.UNSAT) (routedPrep1OccurrenceHadamardAlphaFloor E β T) ≤
        (routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).UNSAT :=
    le_trans (min_le_min (le_refl _) halpha_floor_le) hselected_sound
  have hcomplete :
      G.UNSAT = 0 →
        (routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).UNSAT = 0 := by
    intro hG
    have hprep0 : (prep1ToFinOfSupply E G).UNSAT = 0 := by
      rw [prep1ToFinOfSupply_UNSAT]
      exact prep1_completeness G (cloudEdgesOfSupply E G) hG
    simpa [routedPrep1OccurrenceHadamardLongCodeStep] using
      occurrenceHadamardLongCodeStep_completeness (prep1ToFinOfSupply E G) X
        (prep1ToFinOfSupply_isRegular E G) hregX hnull t hprep0
  have hnumEdges_next :
      0 < (routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).numEdges :=
    routedPrep1OccurrenceHadamardLongCodeStep_numEdges_pos
      E G hnumEdges X hregX t
  have hsizeBound :
      ((routedPrep1OccurrenceHadamardLongCodeStep E G hnumEdges X hregX t).size : ℝ) ≤
        routedPrep1OccurrenceHadamardSizeBound E β T * (G.size : ℝ) := by
    have hsize := routedPrep1OccurrenceHadamardLongCodeStep_size_le_source
      E G hnumEdges X hregX t
    have hfactor :=
      routedPrep1OccurrenceHadamardRoundSizeFactor_le_bound (E := E) htub_named
    have hGsize : 0 ≤ (G.size : ℝ) := Nat.cast_nonneg _
    have hbound := le_trans hsize (mul_le_mul_of_nonneg_right hfactor hGsize)
    simpa [routedPrep1OccurrenceHadamardSizeBound] using hbound
  exact ⟨X, nullExpanderLam, hregX, t, hloopsX, hnull, hW, ht, htub_named,
    hfloor_sound, hcomplete, hnumEdges_next, hsizeBound⟩

end RoutedPrep1
end ConstraintGraph
end
end PCP.Dinur
