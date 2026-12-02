import UniqueGames.ConstantRegime.InfluenceList.Projection.FractionalSoundness
import UniqueGames.ConstantRegime.InfluenceList.Projection.MosselCompilerWitness

/-!
# Fractional projection Mossel compiler

This file turns the fractional projection soundness route into the public
projection-Mossel compiler endpoint for ordinary outer soundness plus a
fractional product-overlap scalar budget.
It replaces the edge-local list-soundness scalar with the fractional budget

`((ΔU * D * BL) * (ΔV * BR) * s) / κ ≤ ν`.
-/

namespace UniqueGames.ConstantRegime

open Invariance.Mossel
open Invariance.Mossel.FiniteProbabilityMass
open scoped BigOperators

noncomputable section

section
open UniqueGames.ProjectionOuter

variable {RL RR D : ℕ} (G : ProjectionOuter RL RR D)

/-- The new `ordinaryValue` agrees with the older deterministic projection value. -/
theorem _root_.UniqueGames.ProjectionOuter.ordinaryValue_eq_value (labU : G.U → Fin RL) (labV : G.V → Fin RR) :
    G.ordinaryValue labU labV = G.value labU labV := by
  classical
  unfold ordinaryValue value edgeSatisfied
  apply avg_congr
  intro e
  by_cases h : labV (G.target e) = G.proj e (labU (G.source e))
  · have h' : G.proj e (labU (G.source e)) = labV (G.target e) := h.symm
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : G.proj e (labU (G.source e)) ≠ labV (G.target e) := by
      intro hproj
      exact h hproj.symm
    rw [ite_eq_right h, ite_eq_right h']

/-- Convert the older deterministic-value soundness API to `OrdinarySound`. -/
theorem _root_.UniqueGames.ProjectionOuter.OrdinarySound.of_valueSound {s : ℝ}
    (hSound : ∀ labU : G.U → Fin RL, ∀ labV : G.V → Fin RR, G.value labU labV ≤ s) :
    G.OrdinarySound s := by
  intro labU labV
  rw [G.ordinaryValue_eq_value labU labV]
  exact hSound labU labV

theorem _root_.UniqueGames.ProjectionOuter.sourceEdges_card_le_of_edgeDegreeBounds
    {ΔL ΔR : ℕ} (Hdeg : G.EdgeDegreeBounds ΔL ΔR) (u : G.U) :
    (G.sourceEdges u).card ≤ ΔL := by
  simpa [sourceEdges, leftIncidentEdges] using Hdeg.left u

theorem _root_.UniqueGames.ProjectionOuter.targetEdges_card_le_of_edgeDegreeBounds
    {ΔL ΔR : ℕ} (Hdeg : G.EdgeDegreeBounds ΔL ΔR) (v : G.V) :
    (G.targetEdges v).card ≤ ΔR := by
  simpa [targetEdges, rightIncidentEdges] using Hdeg.right v

/--
Fractional edge-local block compiler endpoint.  This is the public structural
replacement for the old edge-local list endpoint: local product-overlap
threshold soundness plus ordinary outer soundness gives the global inner bound
under the scalar fractional budget.
-/
theorem _root_.UniqueGames.ProjectionOuter.edgeLocalBlockFractionalSoundness
    {S : G.EdgeLocalBlockScores} {s BL BR τ κ ν : ℝ} {ΔL ΔR : ℕ}
    (defaultU : Fin RL) (defaultV : Fin RR)
    (Hdeg : G.EdgeDegreeBounds ΔL ΔR)
    (Hbudget : G.EdgeLocalBlockScoreBudget S BL BR)
    (hsound : G.OrdinarySound s)
    (hscalar :
      ((((ΔL : ℝ) * (D : ℝ) * BL) * ((ΔR : ℝ) * BR) * s) / κ) ≤ ν)
    (hτ_le_one : τ ≤ 1)
    (hκ : 0 < κ)
    {acc : G.E → ℝ}
    (hacc_le_one : ∀ e, acc e ≤ 1)
    (hlocal :
      ∀ e, G.edgeLocalProductOverlap S.left S.right e ≤ κ → acc e ≤ τ) :
    Probability.avg acc ≤ τ + (1 - τ) * ν := by
  have hmain :
      Probability.avg acc
        ≤
      τ + (1 - τ) *
        ((((ΔL : ℝ) * (D : ℝ) * BL) * ((ΔR : ℝ) * BR) * s) / κ) := by
    exact G.projectionInnerValue_le_of_fractionalSoundness
      defaultU defaultV hsound
      Hbudget.left_nonneg Hbudget.right_nonneg
      (by
        intro e j
        simpa [projectionFiber] using Hbudget.left_empty e j)
      Hbudget.left_sum_le Hbudget.right_sum_le
      Hbudget.left_budget_nonneg Hbudget.right_budget_nonneg
      (G.sourceEdges_card_le_of_edgeDegreeBounds Hdeg)
      (G.targetEdges_card_le_of_edgeDegreeBounds Hdeg)
      hacc_le_one hτ_le_one hκ hlocal
  have hcoef_nonneg : 0 ≤ 1 - τ := sub_nonneg.mpr hτ_le_one
  have hscaled :
      (1 - τ) *
          ((((ΔL : ℝ) * (D : ℝ) * BL) * ((ΔR : ℝ) * BR) * s) / κ)
        ≤
      (1 - τ) * ν :=
    mul_le_mul_of_nonneg_left hscalar hcoef_nonneg
  nlinarith

end

section
open UniqueGames.ProjectionOuter

variable {RL N D : ℕ} (G : ProjectionOuter RL (N + 1) D)

/--
One folded projection edge: direct product-overlap threshold soundness for the
answer-summed common-padded block scores.  This uses `κ` directly, avoiding the
loss from converting through a no-common threshold.
-/
theorem _root_.UniqueGames.ProjectionOuter.foldedProjectionEdgeAcceptance_le_of_commonPaddedBlockProductOverlap
    {q : ℕ} [NeZero q] {ρ r ε κ : ℝ} {Lblock : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (Hbound :
      ∀ {RL' N' : ℕ} (hρ0' : 0 ≤ ρ) (hρ1' : ρ < 1)
        (π : Fin RL' → Fin (N' + 1))
        (hmult :
          ∀ j : Fin (N' + 1), Fintype.card (Invariance.Mossel.ProjectionFiber π j) ≤ D)
        (f :
          NonemptyTensorPowerType
            (Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedLeft q D) N' → ℝ)
        (g :
          NonemptyTensorPowerType
            (Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedRight q D) N' → ℝ),
        CompleteFiniteOrthonormalEnsemble.PairFunctionsMemIccLeftRight f g →
        Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedBlockProductOverlap
            hρ0' hρ1' π hmult Lblock f g ≤ κ →
        Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedPairAvg
            hρ0' hρ1' π hmult f g
          ≤
        stabThrMax₂ r
          (Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedLeftAvg
            hρ0' hρ1' π hmult f)
          (Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedRightAvg
            hρ0' hρ1' π hmult g) + ε / (q : ℝ))
    (F : G.FoldedProofFamily q) (e : G.E)
    (hproduct :
      G.edgeLocalProductOverlap
          (G.foldedCommonPaddedBlockScores hρ0 hρ1 Lblock F).left
          (G.foldedCommonPaddedBlockScores hρ0 hρ1 Lblock F).right e
        ≤ κ) :
    longCodeProjectionPartitionCrossAcceptanceLR
        (q := q) (RL := RL) (RR := N + 1) ρ (G.proj e)
        (longCodeFiberPartition (q := q) (R := RL) (F.leftTable (G.source e)))
        (longCodeFiberPartition (q := q) (R := N + 1) (F.rightTable (G.target e)))
      ≤ qaryGaussianBenchmark q r + ε := by
  classical
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  let hρ : 0 ≤ ρ ∧ ρ ≤ 1 := ⟨hρ0, le_of_lt hρ1⟩
  let S : G.EdgeLocalBlockScores := G.foldedCommonPaddedBlockScores hρ0 hρ1 Lblock F
  have Hbudget :
      G.EdgeLocalBlockScoreBudget S
        (commonPaddedAnswerBlockBudget q Lblock)
        (commonPaddedAnswerBlockBudget q Lblock) := by
    simpa [S] using G.foldedCommonPaddedBlockScores_budget hρ0 hρ1 Lblock F
  let hmult :
      ∀ j : Fin (N + 1),
        Fintype.card (Invariance.Mossel.ProjectionFiber (G.proj e) j) ≤ D :=
    Invariance.Mossel.projectionFiber_card_le_of_multiplicity
      (G.proj e) (G.multiplicity e)
  have hfiber :
      ∀ a : LongCodeValue q,
        longCodeProjectionInnerLR
            (q := q) (RL := RL) (RR := N + 1) ρ (G.proj e)
            (longCodeFiber (F.leftTable (G.source e)) a)
            (longCodeFiber (F.rightTable (G.target e)) a)
          ≤
        (qaryGaussianBenchmark q r + ε) / (q : ℝ) := by
    intro a
    let f :
        NonemptyTensorPowerType
          (Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedLeft q D) N → ℝ :=
      Invariance.Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftLift
        (G.proj e) hmult (longCodeFiber (F.leftTable (G.source e)) a)
    let g :
        NonemptyTensorPowerType
          (Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedRight q D) N → ℝ :=
      Invariance.Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightLift
        (D := D) (longCodeFiber (F.rightTable (G.target e)) a)
    have hfg :
        CompleteFiniteOrthonormalEnsemble.PairFunctionsMemIccLeftRight f g := by
      constructor
      · intro x
        dsimp [f, Invariance.Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftLift,
          longCodeFiber]
        split <;> norm_num
      · intro y
        dsimp [g, Invariance.Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightLift,
          longCodeFiber]
        split <;> norm_num
    let leftScore : Fin (N + 1) → ℝ :=
      fun j =>
        Invariance.Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBlockInfluence
          hρ0 hρ1 (G.proj e) hmult Lblock
          (longCodeFiber (F.leftTable (G.source e)) a) j
    let rightScore : Fin (N + 1) → ℝ :=
      fun j =>
        Invariance.Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBlockInfluence
          hρ0 hρ1 (G.proj e) hmult Lblock
          (longCodeFiber (F.rightTable (G.target e)) a) j
    have hoverlap_eq :
        Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedBlockProductOverlap
            hρ0 hρ1 (G.proj e) hmult Lblock f g
          =
        ∑ j : Fin (N + 1), leftScore j * rightScore j := by
      simp [Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedBlockProductOverlap,
        CompleteFiniteOrthonormalEnsemble.mistPaperBlockProductOverlap,
        leftScore, rightScore, f, g,
        Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedPXY,
        Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedLeftBasisSeq,
        Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedRightBasisSeq,
        Invariance.Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBlockInfluence,
        Invariance.Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBlockInfluence]
    have hoverlap_le_edge :
        Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedBlockProductOverlap
            hρ0 hρ1 (G.proj e) hmult Lblock f g
          ≤
        G.edgeLocalProductOverlap S.left S.right e := by
      calc
        Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedBlockProductOverlap
            hρ0 hρ1 (G.proj e) hmult Lblock f g
            =
          ∑ j : Fin (N + 1), leftScore j * rightScore j := hoverlap_eq
        _ ≤ ∑ j : Fin (N + 1), S.left e j * S.right e j := by
            refine Finset.sum_le_sum ?_
            intro j _hj
            have hleft_le : leftScore j ≤ S.left e j := by
              dsimp [leftScore, S]
              exact G.foldedCommonPaddedBlockScores_fiberLeft_le e a j
            have hright_le : rightScore j ≤ S.right e j := by
              dsimp [rightScore, S]
              exact G.foldedCommonPaddedBlockScores_fiberRight_le e a j
            have hright_nonneg : 0 ≤ rightScore j := by
              dsimp [rightScore]
              exact
                UniqueGames.ConstantRegime.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBlockInfluence_nonneg
                  hρ0 hρ1 (G.proj e) hmult Lblock
                  (longCodeFiber (F.rightTable (G.target e)) a) j
            exact mul_le_mul hleft_le hright_le hright_nonneg (Hbudget.left_nonneg e j)
        _ = G.edgeLocalProductOverlap S.left S.right e := by
            rfl
    have hoverlap :
        Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedBlockProductOverlap
            hρ0 hρ1 (G.proj e) hmult Lblock f g ≤ κ :=
      hoverlap_le_edge.trans (by simpa [S] using hproduct)
    have hpaper :=
      Hbound hρ0 hρ1 (G.proj e) hmult f g hfg hoverlap
    have hpaper_selected :
        Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedPairAvg
            hρ0 hρ1 (G.proj e) hmult f g
          ≤
        stabThrMax₂ r
          ((marginalLeft
            (projectionLRJointMass
              q RL (N + 1) ρ hρ (G.proj e))).avg
              (longCodeFiber (F.leftTable (G.source e)) a))
          ((marginalRight
            (projectionLRJointMass
              q RL (N + 1) ρ hρ (G.proj e))).avg
              (longCodeFiber (F.rightTable (G.target e)) a))
          + ε / (q : ℝ) := by
      exact hpaper.trans_eq
        (by
          dsimp [Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedLeftAvg,
            Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedRightAvg,
            Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedPXY, f, g]
          rw [Invariance.Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftLift_marginal_avg_eq_projectionLR
            (q := q) (RL := RL) (N := N) (D := D)
            hρ (G.proj e) hmult
            (longCodeFiber (F.leftTable (G.source e)) a)]
          rw [Invariance.Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightLift_marginal_avg_eq_projectionLR
            (q := q) (RL := RL) (N := N) (D := D)
            hρ (G.proj e) hmult
            (longCodeFiber (F.rightTable (G.target e)) a)])
    have hinner_selected :
        longCodeProjectionInnerLR
            (q := q) (RL := RL) (RR := N + 1) ρ (G.proj e)
            (longCodeFiber (F.leftTable (G.source e)) a)
            (longCodeFiber (F.rightTable (G.target e)) a)
          ≤
        stabThrMax₂ r
          ((marginalLeft
            (projectionLRJointMass
              q RL (N + 1) ρ hρ (G.proj e))).avg
              (longCodeFiber (F.leftTable (G.source e)) a))
          ((marginalRight
            (projectionLRJointMass
              q RL (N + 1) ρ hρ (G.proj e))).avg
              (longCodeFiber (F.rightTable (G.target e)) a))
          + ε / (q : ℝ) := by
      calc
        longCodeProjectionInnerLR
            (q := q) (RL := RL) (RR := N + 1) ρ (G.proj e)
            (longCodeFiber (F.leftTable (G.source e)) a)
            (longCodeFiber (F.rightTable (G.target e)) a)
            =
          Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedPairAvg
            hρ0 hρ1 (G.proj e) hmult f g := by
            simpa [Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedPairAvg,
              Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedPXY, f, g] using
              Invariance.Mossel.ProjectionPaddedProductOverlap.longCodeProjectionInnerLR_eq_mistPaperPairSource_commonPadded
                (q := q) (RL := RL) (N := N) (D := D)
                hρ (G.proj e) hmult
                (longCodeFiber (F.leftTable (G.source e)) a)
                (longCodeFiber (F.rightTable (G.target e)) a)
        _ ≤
          stabThrMax₂ r
            ((marginalLeft
              (projectionLRJointMass
                q RL (N + 1) ρ hρ (G.proj e))).avg
                (longCodeFiber (F.leftTable (G.source e)) a))
            ((marginalRight
              (projectionLRJointMass
                q RL (N + 1) ρ hρ (G.proj e))).avg
                (longCodeFiber (F.rightTable (G.target e)) a))
            + ε / (q : ℝ) := hpaper_selected
    have hmeans :=
      projectionLRJointMass_marginal_avgs_longCodeFiber_eq_inv
        (q := q) (RL := RL) (RR := N + 1)
        hρ (G.proj e) (F.leftFolded (G.source e))
        (F.rightFolded (G.target e)) a
    have hbench :
        stabThrMax₂ r (1 / q) (1 / q) + ε / (q : ℝ)
          =
        (qaryGaussianBenchmark q r + ε) / (q : ℝ) := by
      unfold qaryGaussianBenchmark
      field_simp [hq_ne]
    calc
      longCodeProjectionInnerLR
          (q := q) (RL := RL) (RR := N + 1) ρ (G.proj e)
          (longCodeFiber (F.leftTable (G.source e)) a)
          (longCodeFiber (F.rightTable (G.target e)) a)
          ≤
        stabThrMax₂ r
          ((marginalLeft
            (projectionLRJointMass
              q RL (N + 1) ρ hρ (G.proj e))).avg
              (longCodeFiber (F.leftTable (G.source e)) a))
          ((marginalRight
            (projectionLRJointMass
              q RL (N + 1) ρ hρ (G.proj e))).avg
              (longCodeFiber (F.rightTable (G.target e)) a))
          + ε / (q : ℝ) := hinner_selected
      _ = (qaryGaussianBenchmark q r + ε) / (q : ℝ) := by
        rw [hmeans.1, hmeans.2, hbench]
  unfold longCodeProjectionPartitionCrossAcceptanceLR
  calc
    (∑ a : LongCodeValue q,
        Probability.avg (fun y : LongCodePoint q (N + 1) =>
          longCodeProjectionNoiseLR
              (q := q) (RL := RL) (RR := N + 1) ρ (G.proj e)
              ((longCodeFiberPartition (q := q) (R := RL)
                (F.leftTable (G.source e))) a) y *
            (longCodeFiberPartition (q := q) (R := N + 1)
              (F.rightTable (G.target e))) a y))
        ≤ ∑ _a : LongCodeValue q, (qaryGaussianBenchmark q r + ε) / (q : ℝ) := by
          exact Finset.sum_le_sum fun a _ha => by
            simpa [longCodeProjectionInnerLR, longCodeFiberPartition] using hfiber a
    _ = qaryGaussianBenchmark q r + ε := by
          simp [Finset.sum_const, nsmul_eq_mul, LongCodeValue, ZMod.card]
          field_simp [hq_ne]

variable [NeZero RL]

/--
Folded projection soundness from the common-padded product-overlap theorem and
ordinary outer soundness, using the fractional budget instead of list soundness.
-/
theorem _root_.UniqueGames.ProjectionOuter.foldedProjectionInnerValue_le_of_commonPaddedProductOverlap_fractionalSoundness
    {q : ℕ} [NeZero q] {ρ r η s ν : ℝ} {Lblock : ℕ} {κ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (Hbound :
      ∀ {RL' N' : ℕ} (hρ0' : 0 ≤ ρ) (hρ1' : ρ < 1)
        (π : Fin RL' → Fin (N' + 1))
        (hmult :
          ∀ j : Fin (N' + 1), Fintype.card (Invariance.Mossel.ProjectionFiber π j) ≤ D)
        (f :
          NonemptyTensorPowerType
            (Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedLeft q D) N' → ℝ)
        (g :
          NonemptyTensorPowerType
            (Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedRight q D) N' → ℝ),
        CompleteFiniteOrthonormalEnsemble.PairFunctionsMemIccLeftRight f g →
        Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedBlockProductOverlap
            hρ0' hρ1' π hmult Lblock f g ≤ κ →
        Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedPairAvg
            hρ0' hρ1' π hmult f g
          ≤
        stabThrMax₂ r
          (Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedLeftAvg
            hρ0' hρ1' π hmult f)
          (Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedRightAvg
            hρ0' hρ1' π hmult g) + η / (q : ℝ))
    {ΔL ΔR : ℕ}
    (Hdeg : G.EdgeDegreeBounds ΔL ΔR)
    (hsound : G.OrdinarySound s)
    (hscalar :
      ((((ΔL : ℝ) * (D : ℝ) * commonPaddedAnswerBlockBudget q Lblock) *
          ((ΔR : ℝ) * commonPaddedAnswerBlockBudget q Lblock) * s) / κ) ≤ ν)
    (hτ_le_one : qaryGaussianBenchmark q r + η ≤ 1)
    (hκ : 0 < κ)
    (F : G.FoldedProofFamily q) :
    G.foldedProjectionInnerValue (q := q) ρ F
      ≤
    (qaryGaussianBenchmark q r + η) +
      (1 - (qaryGaussianBenchmark q r + η)) * ν := by
  classical
  let S : G.EdgeLocalBlockScores :=
    G.foldedCommonPaddedBlockScores hρ0 hρ1 Lblock F
  let τ : ℝ := qaryGaussianBenchmark q r + η
  let acc : G.E → ℝ := fun e =>
    longCodeProjectionPartitionCrossAcceptanceLR
      (q := q) (RL := RL) (RR := N + 1) ρ (G.proj e)
      (longCodeFiberPartition (q := q) (R := RL) (F.leftTable (G.source e)))
      (longCodeFiberPartition (q := q) (R := N + 1) (F.rightTable (G.target e)))
  have Hbudget :
      G.EdgeLocalBlockScoreBudget S
        (commonPaddedAnswerBlockBudget q Lblock)
        (commonPaddedAnswerBlockBudget q Lblock) := by
    simpa [S] using
      G.foldedCommonPaddedBlockScores_budget hρ0 hρ1 Lblock F
  have hlocal :
      ∀ e : G.E, G.edgeLocalProductOverlap S.left S.right e ≤ κ → acc e ≤ τ := by
    intro e hprod
    simpa [acc, τ, S] using
      G.foldedProjectionEdgeAcceptance_le_of_commonPaddedBlockProductOverlap
        (q := q) (ρ := ρ) (r := r) (ε := η) (κ := κ)
        (Lblock := Lblock) hρ0 hρ1 Hbound F e hprod
  have hone : ∀ e : G.E, acc e ≤ 1 := by
    intro e
    exact longCodeProjectionPartitionCrossAcceptanceLR_le_one
      (q := q) (RL := RL) (RR := N + 1)
      ⟨hρ0, le_of_lt hρ1⟩ (G.proj e)
      (longCodeFiberPartition_nonneg (q := q) (R := RL)
        (F.leftTable (G.source e)))
      (longCodeFiberPartition_nonneg (q := q) (R := N + 1)
        (F.rightTable (G.target e)))
      (longCodeFiberPartition_sumsToOne (q := q) (R := RL)
        (F.leftTable (G.source e)))
      (longCodeFiberPartition_sumsToOne (q := q) (R := N + 1)
        (F.rightTable (G.target e)))
  change Probability.avg acc ≤ τ + (1 - τ) * ν
  exact G.edgeLocalBlockFractionalSoundness
    (defaultU := ⟨0, Nat.pos_of_neZero RL⟩)
    (defaultV := ⟨0, Nat.succ_pos N⟩)
    (S := S) (s := s)
    (BL := commonPaddedAnswerBlockBudget q Lblock)
    (BR := commonPaddedAnswerBlockBudget q Lblock)
    (τ := τ) (κ := κ) (ν := ν)
    (ΔL := ΔL) (ΔR := ΔR)
    Hdeg Hbudget hsound hscalar hτ_le_one hκ hone hlocal

end

namespace AffineProjectionOuter

variable {qOuter deg : ℕ} [NeZero qOuter] (G : AffineProjectionOuter qOuter deg)

/--
Compiler-shaped fixed-outer theorem for the successor-right affine projection
outer using the fractional product-overlap route.  This is the direct
replacement for the old list-soundness endpoint: the NO branch needs only
ordinary outer soundness plus the scalar fractional budget.
-/
theorem toSuccRightProjectionOuter_nativeUG_gapCompiler_of_commonPaddedProductOverlapWitness_fractional
    [Nonempty G.U] [NeZero deg]
    {q : ℕ} [NeZero q] {ρ r η ν epsOut s : ℝ} {B : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (W :
      Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedProductOverlapWitness
        q G.leftCoordCard ρ r (η / (q : ℝ)))
    (hright : G.RightDegreeBound B)
    (hepsOut : 0 ≤ epsOut) :
    ((((deg : ℝ) * (G.leftCoordCard : ℝ) *
          ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock) *
        ((B : ℝ) * ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock) * s) /
        W.kappa ≤ ν) →
    qaryGaussianBenchmark q r + η ≤ 1 →
      ((∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
          1 - epsOut ≤ G.value labU labV) →
        ∃ ℓ : (G.toSuccRightProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
          1 - epsOut - longCodeDictatorCompletenessLoss q ρ
            ≤ ((G.toSuccRightProjectionOuter).nativeFoldedProjectionUG
              (q := q) ⟨hρ0, le_of_lt hρ1⟩).val ℓ) ∧
      ((∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
          G.value labU labV ≤ s) →
        ∀ ℓ : (G.toSuccRightProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
          ((G.toSuccRightProjectionOuter).nativeFoldedProjectionUG
              (q := q) ⟨hρ0, le_of_lt hρ1⟩).val ℓ
            ≤
          (qaryGaussianBenchmark q r + η) +
            (1 - (qaryGaussianBenchmark q r + η)) * ν) := by
  intro hscalar hτ_le_one
  constructor
  · intro hOuterComplete
    exact G.toSuccRightProjectionOuter_nativeUG_completeness_of_affineCompleteness
      (q := q) (ρ := ρ) (epsOut := epsOut)
      ⟨hρ0, le_of_lt hρ1⟩ hepsOut hOuterComplete
  · intro hOrdinarySound ℓ
    let projOuter := G.toSuccRightProjectionOuter
    let F := projOuter.nativeFoldedUGLabelingToProofFamily (q := q) ℓ
    have hProjSound : projOuter.OrdinarySound s := by
      refine ProjectionOuter.OrdinarySound.of_valueSound (G := projOuter) ?_
      intro labU labV
      dsimp [projOuter]
      rw [G.toSuccRightProjectionOuter_value_eq_of_fin labU labV]
      exact hOrdinarySound _ _
    have hfolded :
        projOuter.foldedProjectionInnerValue (q := q) ρ F
          ≤
        (qaryGaussianBenchmark q r + η) +
          (1 - (qaryGaussianBenchmark q r + η)) * ν := by
      exact projOuter.foldedProjectionInnerValue_le_of_commonPaddedProductOverlap_fractionalSoundness
        (q := q) (ρ := ρ) (r := r) (η := η) (s := s) (ν := ν)
        (Lblock := W.Lblock) (κ := W.kappa)
        hρ0 hρ1 W.bound
        (G.toSuccRightProjectionOuter_edgeDegreeBounds_of_rightDegreeBound
          (deg := deg) hright)
        hProjSound hscalar hτ_le_one W.kappa_pos F
    calc
      ((G.toSuccRightProjectionOuter).nativeFoldedProjectionUG
          (q := q) ⟨hρ0, le_of_lt hρ1⟩).val ℓ
          =
        projOuter.foldedProjectionInnerValue (q := q) ρ F := by
          dsimp [projOuter, F]
          exact G.toSuccRightProjectionOuter.nativeFoldedProjectionUG_value_eq_foldedProjectionInnerValue
            (q := q) (ρ := ρ) ⟨hρ0, le_of_lt hρ1⟩ ℓ
      _ ≤
        (qaryGaussianBenchmark q r + η) +
          (1 - (qaryGaussianBenchmark q r + η)) * ν := hfolded

/--
Existential compiler surface obtained from the mixture-correlation
product-overlap analytic theorem, with the fractional scalar budget exposed.
-/
theorem toSuccRightProjectionOuter_nativeUG_gapCompiler_of_uniformProductOverlap_mixture_fractional
    [Nonempty G.U] [NeZero deg]
    {q : ℕ} [NeZero q] {ρ r η ν epsOut s : ℝ} {B : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η)
    (Hprod :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
        (projectionBlockCommonSquarePadUniformAtomLower q G.leftCoordCard ρ)
        (projectionBlockMixtureCorrelationBound G.leftCoordCard ρ)
        r)
    (hright : G.RightDegreeBound B)
    (hepsOut : 0 ≤ epsOut) :
    ∃ Lblock : ℕ, ∃ κ : ℝ, 0 < κ ∧
      (((((deg : ℝ) * (G.leftCoordCard : ℝ) *
              ProjectionOuter.commonPaddedAnswerBlockBudget q Lblock) *
            ((B : ℝ) * ProjectionOuter.commonPaddedAnswerBlockBudget q Lblock) * s) /
            κ ≤ ν) →
        qaryGaussianBenchmark q r + η ≤ 1 →
          ((∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
              1 - epsOut ≤ G.value labU labV) →
            ∃ ℓ : (G.toSuccRightProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
              1 - epsOut - longCodeDictatorCompletenessLoss q ρ
                ≤ ((G.toSuccRightProjectionOuter).nativeFoldedProjectionUG
                  (q := q) ⟨hρ0, le_of_lt hρ1⟩).val ℓ) ∧
          ((∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
              G.value labU labV ≤ s) →
            ∀ ℓ : (G.toSuccRightProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
              ((G.toSuccRightProjectionOuter).nativeFoldedProjectionUG
                  (q := q) ⟨hρ0, le_of_lt hρ1⟩).val ℓ
                ≤
              (qaryGaussianBenchmark q r + η) +
                (1 - (qaryGaussianBenchmark q r + η)) * ν)) := by
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hη_div_q : 0 < η / (q : ℝ) := div_pos hη hq_pos
  let W :
      Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedProductOverlapWitness
        q G.leftCoordCard ρ r (η / (q : ℝ)) :=
    Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedProductOverlapWitness_of_uniformAtomMixtureCorrelation
      (Hprod.witness hη_div_q)
  refine ⟨W.Lblock, W.kappa, W.kappa_pos, ?_⟩
  intro hscalar hτ_le_one
  exact G.toSuccRightProjectionOuter_nativeUG_gapCompiler_of_commonPaddedProductOverlapWitness_fractional
    hρ0 hρ1 W hright hepsOut hscalar hτ_le_one

end AffineProjectionOuter

namespace AffineProjectionOuterGapReductionFamily

universe u v w

variable {qOuter : ℕ} [NeZero qOuter]
variable {Source : Type w} {IsYes : Source → Prop}

/--
Source-instance form of the successor-right fractional projection compiler.
This is the source-pipeline replacement for the old edge-local list endpoint:
the NO branch consumes ordinary soundness and the fractional scalar budget
directly.
-/
theorem nativeSuccRightProjectionUG_gap_of_uniformProductOverlap_mixture_fractional
    (F : AffineProjectionOuterGapReductionFamily.{u, v, w} qOuter Source IsYes)
    {ε s ρ r η ν : ℝ} {q : ℕ} [NeZero q]
    (hε : 0 < ε) (hs : 0 < s) (φ : Source)
    [Nonempty (F.outer ε s hε hs φ).U]
    [NeZero (F.reduce ε s hε hs φ).1]
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η)
    (Hprod :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
        (projectionBlockCommonSquarePadUniformAtomLower q
          (F.outer ε s hε hs φ).leftCoordCard ρ)
        (projectionBlockMixtureCorrelationBound
          (F.outer ε s hε hs φ).leftCoordCard ρ)
        r) :
    ∃ B : ℕ, ∃ Lblock : ℕ, ∃ κ : ℝ, 0 < κ ∧
      ((((((F.reduce ε s hε hs φ).1 : ℝ) *
              ((F.outer ε s hε hs φ).leftCoordCard : ℝ) *
              ProjectionOuter.commonPaddedAnswerBlockBudget q Lblock) *
            ((B : ℝ) * ProjectionOuter.commonPaddedAnswerBlockBudget q Lblock) * s) /
            κ ≤ ν) →
        qaryGaussianBenchmark q r + η ≤ 1 →
          (IsYes φ →
            ∃ ℓ :
              ((F.outer ε s hε hs φ).toSuccRightProjectionOuter).NativeFoldedVertex q →
                LongCodeValue q,
              1 - ε - longCodeDictatorCompletenessLoss q ρ
                ≤ (((F.outer ε s hε hs φ).toSuccRightProjectionOuter).nativeFoldedProjectionUG
                  (q := q) ⟨hρ0, le_of_lt hρ1⟩).val ℓ) ∧
          (¬ IsYes φ →
            ∀ ℓ :
              ((F.outer ε s hε hs φ).toSuccRightProjectionOuter).NativeFoldedVertex q →
                LongCodeValue q,
              (((F.outer ε s hε hs φ).toSuccRightProjectionOuter).nativeFoldedProjectionUG
                  (q := q) ⟨hρ0, le_of_lt hρ1⟩).val ℓ
                ≤
              (qaryGaussianBenchmark q r + η) +
                (1 - (qaryGaussianBenchmark q r + η)) * ν)) := by
  rcases F.rightDegreeBound ε s hε hs with ⟨B, hB⟩
  let G := F.outer ε s hε hs φ
  have hcompiler :=
    G.toSuccRightProjectionOuter_nativeUG_gapCompiler_of_uniformProductOverlap_mixture_fractional
      (q := q) (ρ := ρ) (r := r) (η := η) (ν := ν)
      (epsOut := ε) (s := s) (B := B)
      hρ0 hρ1 hη Hprod (hB φ) (le_of_lt hε)
  rcases hcompiler with ⟨Lblock, κ, hκ, hmain⟩
  refine ⟨B, Lblock, κ, hκ, ?_⟩
  intro hscalar hτ_le_one
  have hbranches := hmain hscalar hτ_le_one
  constructor
  · intro hyes
    exact hbranches.1 (F.completeness ε s hε hs φ hyes)
  · intro hno
    exact hbranches.2 (F.soundness ε s hε hs φ hno)

end AffineProjectionOuterGapReductionFamily

end

end UniqueGames.ConstantRegime
