import Invariance.Mossel.LongCode.PaddedProjection.AnalyticOverlap
import UniqueGames.ConstantRegime.InfluenceList.EdgeLocal.Soundness
import Invariance.Mossel.LongCode.Projection.FoldedBalance
import Invariance.Mossel.TensorPrefix.CoordinateIndependence

/-!
# Padded projection MIST via edge-local block lists

This file connects the common-padded projection block MIST theorem to the
edge-local list decoder from `ProjectionEdgeLocalBlockListSoundness`.  This is
the projection-specific route that keeps the block scores local to each edge,
unions high blocks over bounded-degree incidences, and avoids the obsolete
block-to-individual Fourier comparison.
-/

namespace Invariance
section


open Invariance.Mossel.FiniteProbabilityMass Probability.FiniteProbabilityMass Invariance.Mossel.FiniteProbabilityMass
open scoped BigOperators
open UniqueGames

noncomputable section

section
open Invariance.Mossel Invariance.Mossel.FiniteProbabilityMass

theorem _root_.UniqueGames.ConstantRegime.FiniteProbabilityMass.projectionFiberCommonPaddedProductLeftCore_eq_of_eq_off_empty
    {q RL N D : ℕ} [NeZero q]
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    {j : Fin (N + 1)}
    (hempty : Fintype.card (ProjectionFiber π j) = 0)
    {x y : (j : Fin (N + 1)) → ProjectionCommonPaddedBlockLeft q D}
    (hxy : ∀ k : Fin (N + 1), k ≠ j → x k = y k) :
    projectionFiberCommonPaddedProductLeftCore π hmult x =
      projectionFiberCommonPaddedProductLeftCore π hmult y := by
  funext k i
  unfold projectionFiberCommonPaddedProductLeftCore
  have hk_ne : k ≠ j := by
    intro hkj
    have hpos_k : 0 < Fintype.card (ProjectionFiber π k) :=
      Fintype.card_pos_iff.mpr ⟨i⟩
    have hpos : 0 < Fintype.card (ProjectionFiber π j) := by
      simpa [hkj] using hpos_k
    exact (Nat.ne_of_gt hpos) hempty
  rw [hxy k hk_ne]

end

section
open Invariance.Mossel Invariance.Mossel.ProjectionPaddedProductOverlap

theorem _root_.UniqueGames.ConstantRegime.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftLift_independent_of_empty
    {q RL N D : ℕ} [NeZero q]
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (f : LongCodeRealFunc q RL) (j : Fin (N + 1))
    (hempty : Fintype.card (ProjectionFiber π j) = 0) :
    ∀ x y :
        NonemptyTensorPowerType
          (FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D) N,
      (∀ k : Fin (N + 1), k ≠ j →
        FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
            (FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D) N x k =
          FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
            (FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D) N y k) →
      projectionFiberCommonPaddedLeftLift π hmult f x =
        projectionFiberCommonPaddedLeftLift π hmult f y := by
  intro x y hxy
  dsimp [projectionFiberCommonPaddedLeftLift]
  have hcore :
      FiniteProbabilityMass.projectionFiberCommonPaddedProductLeftCore π hmult
          (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
            (FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D) N x)
        =
      FiniteProbabilityMass.projectionFiberCommonPaddedProductLeftCore π hmult
          (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
            (FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D) N y) :=
    UniqueGames.ConstantRegime.FiniteProbabilityMass.projectionFiberCommonPaddedProductLeftCore_eq_of_eq_off_empty
      π hmult hempty hxy
  rw [hcore]

theorem _root_.UniqueGames.ConstantRegime.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBlockInfluence_eq_zero_of_empty
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (Lblock : ℕ) (f : LongCodeRealFunc q RL) (j : Fin (N + 1))
    (hempty : Fintype.card (ProjectionFiber π j) = 0) :
    projectionFiberCommonPaddedLeftBlockInfluence
      hρ0 hρ1 π hmult Lblock f j = 0 := by
  unfold projectionFiberCommonPaddedLeftBlockInfluence
    CompleteFiniteOrthonormalEnsemble.mistPaperLeftBlockInfluence
    CompleteFiniteOrthonormalEnsemble.pairLeftSourceModel
  exact
    CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel_lowDegreeInfluence_eq_zero_of_finCoordinateIndependent
      (projectionFiberCommonPaddedLeftBasisSeq hρ0 hρ1 π hmult)
      N Lblock
      (projectionFiberCommonPaddedLeftLift π hmult f) j
      (UniqueGames.ConstantRegime.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftLift_independent_of_empty
        π hmult f j hempty)

theorem _root_.UniqueGames.ConstantRegime.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBlockInfluence_nonneg
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (Lblock : ℕ) (f : LongCodeRealFunc q RL) (j : Fin (N + 1)) :
    0 ≤ projectionFiberCommonPaddedLeftBlockInfluence
      hρ0 hρ1 π hmult Lblock f j := by
  unfold projectionFiberCommonPaddedLeftBlockInfluence
  exact CompleteFiniteOrthonormalEnsemble.mistPaperLeftBlockInfluence_nonneg
    (projectionFiberCommonPaddedPXY q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult)
    (projectionFiberCommonPaddedLeftBasisSeq hρ0 hρ1 π hmult)
    N Lblock
    (projectionFiberCommonPaddedLeftLift π hmult f) j

theorem _root_.UniqueGames.ConstantRegime.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBlockInfluence_nonneg
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (Lblock : ℕ) (g : LongCodeRealFunc q (N + 1)) (j : Fin (N + 1)) :
    0 ≤ projectionFiberCommonPaddedRightBlockInfluence
      hρ0 hρ1 π hmult Lblock g j := by
  unfold projectionFiberCommonPaddedRightBlockInfluence
  exact CompleteFiniteOrthonormalEnsemble.mistPaperRightBlockInfluence_nonneg
    (projectionFiberCommonPaddedPXY q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult)
    (projectionFiberCommonPaddedRightBasisSeq hρ0 hρ1 π hmult)
    N Lblock
    (projectionFiberCommonPaddedRightLift (D := D) g) j

theorem _root_.UniqueGames.ConstantRegime.ProjectionPaddedProductOverlap.sum_projectionFiberCommonPaddedLeftBlockInfluence_le_degree
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (Lblock : ℕ) (f : LongCodeRealFunc q RL)
    (hf : ∀ x : LongCodePoint q RL, 0 ≤ f x ∧ f x ≤ 1) :
    (∑ j : Fin (N + 1),
        projectionFiberCommonPaddedLeftBlockInfluence
          hρ0 hρ1 π hmult Lblock f j)
      ≤ (Lblock : ℝ) := by
  unfold projectionFiberCommonPaddedLeftBlockInfluence
  exact CompleteFiniteOrthonormalEnsemble.sum_mistPaperLeftBlockInfluence_le_degree
    (projectionFiberCommonPaddedPXY q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult)
    (projectionFiberCommonPaddedLeftBasisSeq hρ0 hρ1 π hmult)
    N Lblock
    (projectionFiberCommonPaddedLeftLift π hmult f)
    (fun x => hf _)

theorem _root_.UniqueGames.ConstantRegime.ProjectionPaddedProductOverlap.sum_projectionFiberCommonPaddedRightBlockInfluence_le_degree
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (Lblock : ℕ) (g : LongCodeRealFunc q (N + 1))
    (hg : ∀ y : LongCodePoint q (N + 1), 0 ≤ g y ∧ g y ≤ 1) :
    (∑ j : Fin (N + 1),
        projectionFiberCommonPaddedRightBlockInfluence
          hρ0 hρ1 π hmult Lblock g j)
      ≤ (Lblock : ℝ) := by
  unfold projectionFiberCommonPaddedRightBlockInfluence
  exact CompleteFiniteOrthonormalEnsemble.sum_mistPaperRightBlockInfluence_le_degree
    (projectionFiberCommonPaddedPXY q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult)
    (projectionFiberCommonPaddedRightBasisSeq hρ0 hρ1 π hmult)
    N Lblock
    (projectionFiberCommonPaddedRightLift (D := D) g)
    (fun y => hg _)

end

end

end
end Invariance

namespace Invariance
section
open Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators

noncomputable section

section
open UniqueGames UniqueGames.ProjectionOuter UniqueGames

variable {RL N D : ℕ} (G : ProjectionOuter RL (N + 1) D)

/-- Common-padded block influence budget after summing over all q answer fibers. -/
def _root_.UniqueGames.ProjectionOuter.commonPaddedAnswerBlockBudget (q Lblock : ℕ) [NeZero q] : ℝ :=
  (Fintype.card (LongCodeValue q) : ℝ) * (Lblock : ℝ)

/--
The edge-local common-padded block profiles obtained from a folded proof family,
with answer fibers already summed.  These are the `A_e(j)` and `B_e(j)` scores
used by the bounded-degree union decoder.
-/
def _root_.UniqueGames.ProjectionOuter.foldedCommonPaddedBlockScores
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (Lblock : ℕ) (F : G.FoldedProofFamily q) :
    G.EdgeLocalBlockScores where
  left e j :=
    ∑ a : LongCodeValue q,
      Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBlockInfluence
        hρ0 hρ1 (G.proj e)
        (Mossel.projectionFiber_card_le_of_multiplicity
          (G.proj e) (G.multiplicity e))
        Lblock (longCodeFiber (F.leftTable (G.source e)) a) j
  right e j :=
    ∑ a : LongCodeValue q,
      Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBlockInfluence
        hρ0 hρ1 (G.proj e)
        (Mossel.projectionFiber_card_le_of_multiplicity
          (G.proj e) (G.multiplicity e))
        Lblock (longCodeFiber (F.rightTable (G.target e)) a) j

/--
Support condition for edge-local scores: an empty projection fiber has zero
left block score.  It is proved below from coordinate independence of the
common-padded lift, and is kept named because it is also the score-budget field.
-/
def _root_.UniqueGames.ProjectionOuter.FoldedCommonPaddedLeftEmptyBlockZero
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (Lblock : ℕ) (F : G.FoldedProofFamily q) : Prop :=
  ∀ e : G.E, ∀ j : Fin (N + 1),
    (G.projectionFiber e j).card = 0 →
      (G.foldedCommonPaddedBlockScores hρ0 hρ1 Lblock F).left e j = 0

theorem _root_.UniqueGames.ProjectionOuter.foldedCommonPaddedBlockScores_left_empty
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (Lblock : ℕ) (F : G.FoldedProofFamily q) :
    G.FoldedCommonPaddedLeftEmptyBlockZero hρ0 hρ1 Lblock F := by
  classical
  intro e j hempty
  have hempty_type :
      Fintype.card (Mossel.ProjectionFiber (G.proj e) j) = 0 := by
    rw [Mossel.projectionFiber_card_eq_filter_card]
    simpa [ProjectionOuter.projectionFiber] using hempty
  unfold foldedCommonPaddedBlockScores
  refine Finset.sum_eq_zero ?_
  intro a _ha
  exact
    UniqueGames.ConstantRegime.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBlockInfluence_eq_zero_of_empty
      hρ0 hρ1 (G.proj e)
      (Mossel.projectionFiber_card_le_of_multiplicity
        (G.proj e) (G.multiplicity e))
      Lblock (longCodeFiber (F.leftTable (G.source e)) a) j hempty_type

theorem _root_.UniqueGames.ProjectionOuter.foldedCommonPaddedBlockScores_budget
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (Lblock : ℕ) (F : G.FoldedProofFamily q) :
    G.EdgeLocalBlockScoreBudget
      (G.foldedCommonPaddedBlockScores hρ0 hρ1 Lblock F)
      (commonPaddedAnswerBlockBudget q Lblock)
      (commonPaddedAnswerBlockBudget q Lblock) := by
  classical
  constructor
  · intro e j
    exact Finset.sum_nonneg fun a _ha =>
      UniqueGames.ConstantRegime.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBlockInfluence_nonneg
        hρ0 hρ1 (G.proj e)
        (Mossel.projectionFiber_card_le_of_multiplicity
          (G.proj e) (G.multiplicity e))
        Lblock (longCodeFiber (F.leftTable (G.source e)) a) j
  · intro e j
    exact Finset.sum_nonneg fun a _ha =>
      UniqueGames.ConstantRegime.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBlockInfluence_nonneg
        hρ0 hρ1 (G.proj e)
        (Mossel.projectionFiber_card_le_of_multiplicity
          (G.proj e) (G.multiplicity e))
        Lblock (longCodeFiber (F.rightTable (G.target e)) a) j
  · intro e
    calc
      (∑ j : Fin (N + 1),
          (G.foldedCommonPaddedBlockScores hρ0 hρ1 Lblock F).left e j)
          =
        ∑ a : LongCodeValue q,
          ∑ j : Fin (N + 1),
            Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBlockInfluence
              hρ0 hρ1 (G.proj e)
              (Mossel.projectionFiber_card_le_of_multiplicity
                (G.proj e) (G.multiplicity e))
              Lblock (longCodeFiber (F.leftTable (G.source e)) a) j := by
            change
              (∑ j : Fin (N + 1), ∑ a : LongCodeValue q,
                Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBlockInfluence
                  hρ0 hρ1 (G.proj e)
                  (Mossel.projectionFiber_card_le_of_multiplicity
                    (G.proj e) (G.multiplicity e))
                  Lblock (longCodeFiber (F.leftTable (G.source e)) a) j)
                =
              ∑ a : LongCodeValue q, ∑ j : Fin (N + 1),
                Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBlockInfluence
                  hρ0 hρ1 (G.proj e)
                  (Mossel.projectionFiber_card_le_of_multiplicity
                    (G.proj e) (G.multiplicity e))
                  Lblock (longCodeFiber (F.leftTable (G.source e)) a) j
            exact Finset.sum_comm
      _ ≤ ∑ _a : LongCodeValue q, (Lblock : ℝ) := by
            exact Finset.sum_le_sum fun a _ha =>
              UniqueGames.ConstantRegime.ProjectionPaddedProductOverlap.sum_projectionFiberCommonPaddedLeftBlockInfluence_le_degree
                hρ0 hρ1 (G.proj e)
                (Mossel.projectionFiber_card_le_of_multiplicity
                  (G.proj e) (G.multiplicity e))
                Lblock (longCodeFiber (F.leftTable (G.source e)) a)
                (fun x => by
                  by_cases hx : F.leftTable (G.source e) x = a <;>
                    simp [longCodeFiber, hx])
      _ = commonPaddedAnswerBlockBudget q Lblock := by
            simp [commonPaddedAnswerBlockBudget, Finset.sum_const, nsmul_eq_mul]
  · intro e
    calc
      (∑ j : Fin (N + 1),
          (G.foldedCommonPaddedBlockScores hρ0 hρ1 Lblock F).right e j)
          =
        ∑ a : LongCodeValue q,
          ∑ j : Fin (N + 1),
            Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBlockInfluence
              hρ0 hρ1 (G.proj e)
              (Mossel.projectionFiber_card_le_of_multiplicity
                (G.proj e) (G.multiplicity e))
              Lblock (longCodeFiber (F.rightTable (G.target e)) a) j := by
            change
              (∑ j : Fin (N + 1), ∑ a : LongCodeValue q,
                Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBlockInfluence
                  hρ0 hρ1 (G.proj e)
                  (Mossel.projectionFiber_card_le_of_multiplicity
                    (G.proj e) (G.multiplicity e))
                  Lblock (longCodeFiber (F.rightTable (G.target e)) a) j)
                =
              ∑ a : LongCodeValue q, ∑ j : Fin (N + 1),
                Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBlockInfluence
                  hρ0 hρ1 (G.proj e)
                  (Mossel.projectionFiber_card_le_of_multiplicity
                    (G.proj e) (G.multiplicity e))
                  Lblock (longCodeFiber (F.rightTable (G.target e)) a) j
            exact Finset.sum_comm
      _ ≤ ∑ _a : LongCodeValue q, (Lblock : ℝ) := by
            exact Finset.sum_le_sum fun a _ha =>
              UniqueGames.ConstantRegime.ProjectionPaddedProductOverlap.sum_projectionFiberCommonPaddedRightBlockInfluence_le_degree
                hρ0 hρ1 (G.proj e)
                (Mossel.projectionFiber_card_le_of_multiplicity
                  (G.proj e) (G.multiplicity e))
                Lblock (longCodeFiber (F.rightTable (G.target e)) a)
                (fun y => by
                  by_cases hy : F.rightTable (G.target e) y = a <;>
                    simp [longCodeFiber, hy])
      _ = commonPaddedAnswerBlockBudget q Lblock := by
            simp [commonPaddedAnswerBlockBudget, Finset.sum_const, nsmul_eq_mul]
  · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact G.foldedCommonPaddedBlockScores_left_empty hρ0 hρ1 Lblock F

theorem _root_.UniqueGames.ProjectionOuter.foldedCommonPaddedBlockScores_fiberLeft_le
    {q : ℕ} [NeZero q] {ρ : ℝ}
    {hρ0 : 0 ≤ ρ} {hρ1 : ρ < 1}
    {Lblock : ℕ} {F : G.FoldedProofFamily q}
    (e : G.E) (a : LongCodeValue q) (j : Fin (N + 1)) :
    Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBlockInfluence
        hρ0 hρ1 (G.proj e)
        (Mossel.projectionFiber_card_le_of_multiplicity
          (G.proj e) (G.multiplicity e))
        Lblock (longCodeFiber (F.leftTable (G.source e)) a) j
      ≤
    (G.foldedCommonPaddedBlockScores hρ0 hρ1 Lblock F).left e j := by
  classical
  unfold foldedCommonPaddedBlockScores
  exact Finset.single_le_sum
    (fun b _hb =>
      UniqueGames.ConstantRegime.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBlockInfluence_nonneg
        hρ0 hρ1 (G.proj e)
        (Mossel.projectionFiber_card_le_of_multiplicity
          (G.proj e) (G.multiplicity e))
        Lblock (longCodeFiber (F.leftTable (G.source e)) b) j)
    (Finset.mem_univ a)

theorem _root_.UniqueGames.ProjectionOuter.foldedCommonPaddedBlockScores_fiberRight_le
    {q : ℕ} [NeZero q] {ρ : ℝ}
    {hρ0 : 0 ≤ ρ} {hρ1 : ρ < 1}
    {Lblock : ℕ} {F : G.FoldedProofFamily q}
    (e : G.E) (a : LongCodeValue q) (j : Fin (N + 1)) :
    Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBlockInfluence
        hρ0 hρ1 (G.proj e)
        (Mossel.projectionFiber_card_le_of_multiplicity
          (G.proj e) (G.multiplicity e))
        Lblock (longCodeFiber (F.rightTable (G.target e)) a) j
      ≤
    (G.foldedCommonPaddedBlockScores hρ0 hρ1 Lblock F).right e j := by
  classical
  unfold foldedCommonPaddedBlockScores
  exact Finset.single_le_sum
    (fun b _hb =>
      UniqueGames.ConstantRegime.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBlockInfluence_nonneg
        hρ0 hρ1 (G.proj e)
        (Mossel.projectionFiber_card_le_of_multiplicity
          (G.proj e) (G.multiplicity e))
        Lblock (longCodeFiber (F.rightTable (G.target e)) b) j)
    (Finset.mem_univ a)

/--
One projection edge: if the answer-summed edge-local common-padded block scores
have no common high block, the folded edge acceptance is bounded by the
Gaussian benchmark plus the selected analytic error.
-/
theorem _root_.UniqueGames.ProjectionOuter.foldedProjectionEdgeAcceptance_le_of_commonPaddedBlockNoCommon
    {q : ℕ} [NeZero q] {ρ r ε κ Θ : ℝ} {Lblock : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (Hbound :
      ∀ {RL' N' : ℕ} (hρ0' : 0 ≤ ρ) (hρ1' : ρ < 1)
        (π : Fin RL' → Fin (N' + 1))
        (hmult :
          ∀ j : Fin (N' + 1), Fintype.card (Mossel.ProjectionFiber π j) ≤ D)
        (f :
          NonemptyTensorPowerType
            (Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedLeft q D) N' → ℝ)
        (g :
          NonemptyTensorPowerType
            (Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedRight q D) N' → ℝ),
        CompleteFiniteOrthonormalEnsemble.PairFunctionsMemIccLeftRight f g →
        Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedBlockProductOverlap
            hρ0' hρ1' π hmult Lblock f g ≤ κ →
        Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedPairAvg
            hρ0' hρ1' π hmult f g
          ≤
        stabThrMax₂ r
          (Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedLeftAvg
            hρ0' hρ1' π hmult f)
          (Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedRightAvg
            hρ0' hρ1' π hmult g) + ε / (q : ℝ))
    (hΘ_nonneg : 0 ≤ Θ)
    (hΘκ : 2 * (Lblock : ℝ) * Θ ≤ κ)
    (F : G.FoldedProofFamily q) (e : G.E)
    (hnoCommon :
      G.EdgeLocalBlockNoCommon
        (G.foldedCommonPaddedBlockScores hρ0 hρ1 Lblock F) Θ e) :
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
  let hmult :
      ∀ j : Fin (N + 1),
        Fintype.card (Mossel.ProjectionFiber (G.proj e) j) ≤ D :=
    Mossel.projectionFiber_card_le_of_multiplicity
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
          (Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedLeft q D) N → ℝ :=
      Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftLift
        (G.proj e) hmult (longCodeFiber (F.leftTable (G.source e)) a)
    let g :
        NonemptyTensorPowerType
          (Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedRight q D) N → ℝ :=
      Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightLift
        (D := D) (longCodeFiber (F.rightTable (G.target e)) a)
    have hfg :
        CompleteFiniteOrthonormalEnsemble.PairFunctionsMemIccLeftRight f g := by
      constructor
      · intro x
        dsimp [f, Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftLift,
          longCodeFiber]
        split <;> norm_num
      · intro y
        dsimp [g, Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightLift,
          longCodeFiber]
        split <;> norm_num
    have hblock :
        CompleteFiniteOrthonormalEnsemble.MistPaperBlockNoCommon
          (Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedPXY
            q D ρ hρ0 hρ1 (G.proj e) hmult)
          (Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedLeftBasisSeq
            hρ0 hρ1 (G.proj e) hmult)
          (Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedRightBasisSeq
            hρ0 hρ1 (G.proj e) hmult)
          N Lblock f g Θ := by
      intro j
      have hleft_le :=
        G.foldedCommonPaddedBlockScores_fiberLeft_le
          (hρ0 := hρ0) (hρ1 := hρ1)
          (Lblock := Lblock) (F := F) e a j
      have hright_le :=
        G.foldedCommonPaddedBlockScores_fiberRight_le
          (hρ0 := hρ0) (hρ1 := hρ1)
          (Lblock := Lblock) (F := F) e a j
      have hmin_le :
          min
            (Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBlockInfluence
              hρ0 hρ1 (G.proj e) hmult Lblock
              (longCodeFiber (F.leftTable (G.source e)) a) j)
            (Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBlockInfluence
              hρ0 hρ1 (G.proj e) hmult Lblock
              (longCodeFiber (F.rightTable (G.target e)) a) j)
          ≤
          min
            ((G.foldedCommonPaddedBlockScores hρ0 hρ1 Lblock F).left e j)
            ((G.foldedCommonPaddedBlockScores hρ0 hρ1 Lblock F).right e j) :=
        min_le_min hleft_le hright_le
      simpa [f, g, Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedPXY,
        Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedLeftBasisSeq,
        Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedRightBasisSeq,
        Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBlockInfluence,
        Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBlockInfluence] using
        hmin_le.trans (hnoCommon j)
    have hoverlap :
        Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedBlockProductOverlap
            hρ0 hρ1 (G.proj e) hmult Lblock f g ≤ κ := by
      calc
        Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedBlockProductOverlap
            hρ0 hρ1 (G.proj e) hmult Lblock f g
            ≤ 2 * (Lblock : ℝ) * Θ := by
              exact
                CompleteFiniteOrthonormalEnsemble.mistPaperBlockProductOverlap_le_two_degree_mul_threshold_of_noCommon
                  (Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedPXY
                    q D ρ hρ0 hρ1 (G.proj e) hmult)
                  (Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedLeftBasisSeq
                    hρ0 hρ1 (G.proj e) hmult)
                  (Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedRightBasisSeq
                    hρ0 hρ1 (G.proj e) hmult)
                  N Lblock f g hfg hΘ_nonneg hblock
        _ ≤ κ := hΘκ
    have hpaper :=
      Hbound hρ0 hρ1 (G.proj e) hmult f g hfg hoverlap
    have hpaper_selected :
        Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedPairAvg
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
          dsimp [Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedLeftAvg,
            Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedRightAvg,
            Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedPXY, f, g]
          rw [Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftLift_marginal_avg_eq_projectionLR
            (q := q) (RL := RL) (N := N) (D := D)
            hρ (G.proj e) hmult
            (longCodeFiber (F.leftTable (G.source e)) a)]
          rw [Mossel.ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightLift_marginal_avg_eq_projectionLR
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
          Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedPairAvg
            hρ0 hρ1 (G.proj e) hmult f g := by
            simpa [Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedPairAvg,
              Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedPXY, f, g] using
              Mossel.ProjectionPaddedProductOverlap.longCodeProjectionInnerLR_eq_mistPaperPairSource_commonPadded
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

/--
Global folded projection soundness from the common-padded product-overlap
theorem using edge-local block lists.  Empty projection fibers are handled by
coordinate independence of the common-padded lift, not by a
block-to-individual Fourier comparison.
-/
theorem _root_.UniqueGames.ProjectionOuter.exists_foldedProjectionInnerValue_le_of_commonPaddedProductOverlap_edgeLocal_listSound
    {q : ℕ} [NeZero q] {ρ r η ν : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η)
    (Hcommon :
      Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedProductOverlapUpperBound
        q D ρ r) :
    ∃ Lblock : ℕ, ∃ Θ : ℝ, 0 < Θ ∧
      ∀ {ΔL ΔR NU NV : ℕ},
        G.EdgeDegreeBounds ΔL ΔR →
        G.ListSound NU NV ν →
        (ΔL : ℝ) * (D : ℝ) *
            (commonPaddedAnswerBlockBudget q Lblock / Θ) ≤ (NU : ℝ) →
        (ΔR : ℝ) *
            (commonPaddedAnswerBlockBudget q Lblock / Θ) ≤ (NV : ℝ) →
        qaryGaussianBenchmark q r + η ≤ 1 →
        ∀ F : G.FoldedProofFamily q,
          G.foldedProjectionInnerValue (q := q) ρ F
            ≤
          (qaryGaussianBenchmark q r + η) +
            (1 - (qaryGaussianBenchmark q r + η)) * ν := by
  classical
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hη_div_q : 0 < η / (q : ℝ) := div_pos hη hq_pos
  rcases Hcommon.bound hη_div_q with ⟨Lblock, κ, hκ_pos, Hbound⟩
  let Θ : ℝ :=
    CompleteFiniteOrthonormalEnsemble.productOverlapNoCommonThreshold Lblock κ
  have hΘ_pos : 0 < Θ :=
    CompleteFiniteOrthonormalEnsemble.productOverlapNoCommonThreshold_pos hκ_pos
  have hΘ_nonneg : 0 ≤ Θ := le_of_lt hΘ_pos
  have hΘκ :
      2 * (Lblock : ℝ) * Θ ≤ κ := by
    simpa [Θ] using
      CompleteFiniteOrthonormalEnsemble.two_degree_mul_productOverlapNoCommonThreshold_le
        (L := Lblock) hκ_pos
  refine ⟨Lblock, Θ, hΘ_pos, ?_⟩
  intro ΔL ΔR NU NV Hdeg hListSound hNU hNV hτ_le_one F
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
      ∀ e : G.E, G.EdgeLocalBlockNoCommon S Θ e → acc e ≤ τ := by
    intro e hnoCommon
    simpa [acc, τ, S] using
      G.foldedProjectionEdgeAcceptance_le_of_commonPaddedBlockNoCommon
        (q := q) (ρ := ρ) (r := r) (ε := η) (κ := κ)
        (Θ := Θ) (Lblock := Lblock)
        hρ0 hρ1 Hbound hΘ_nonneg hΘκ F e hnoCommon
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
  exact G.edgeLocalBlockListSoundness
    (S := S) (Θ := Θ) (σ := τ) (ν := ν)
    (BL := commonPaddedAnswerBlockBudget q Lblock)
    (BR := commonPaddedAnswerBlockBudget q Lblock)
    (ΔL := ΔL) (ΔR := ΔR) (NU := NU) (NV := NV)
    (acc := acc)
    hΘ_pos hτ_le_one Hdeg Hbudget hNU hNV hListSound hlocal hone

theorem _root_.UniqueGames.ProjectionOuter.exists_foldedProjectionInnerValue_le_of_uniformProductOverlap_edgeLocal_listSound
    {q : ℕ} [NeZero q] {ρ r η ν : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η)
    (Hprod :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
        (projectionBlockCommonSquarePadUniformAtomLower q D ρ)
        (projectionBlockMistCorrelationBound q D ρ)
        r) :
    ∃ Lblock : ℕ, ∃ Θ : ℝ, 0 < Θ ∧
      ∀ {ΔL ΔR NU NV : ℕ},
        G.EdgeDegreeBounds ΔL ΔR →
        G.ListSound NU NV ν →
        (ΔL : ℝ) * (D : ℝ) *
            (commonPaddedAnswerBlockBudget q Lblock / Θ) ≤ (NU : ℝ) →
        (ΔR : ℝ) *
            (commonPaddedAnswerBlockBudget q Lblock / Θ) ≤ (NV : ℝ) →
        qaryGaussianBenchmark q r + η ≤ 1 →
        ∀ F : G.FoldedProofFamily q,
          G.foldedProjectionInnerValue (q := q) ρ F
            ≤
          (qaryGaussianBenchmark q r + η) +
            (1 - (qaryGaussianBenchmark q r + η)) * ν := by
  exact
    G.exists_foldedProjectionInnerValue_le_of_commonPaddedProductOverlap_edgeLocal_listSound
      hρ0 hρ1 hη
      (Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedProductOverlapUpperBound_of_uniformAtomCorrelation
        Hprod)

end

end

end
end Invariance
