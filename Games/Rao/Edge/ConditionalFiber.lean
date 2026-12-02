import Games.Rao.Edge.SmallSupport
import Games.Rao.Averages
import Games.Rao.Edge.Sampling

/-!
# Rao conditional-fiber estimates

This file proves the statistical-distance estimates that compare the endpoint-conditioned laws of
Rao's auxiliary variables with their true hidden-edge-conditioned laws.  Each estimate says that,
conditioned on winning the coordinates in `S`, the average over coordinates `i ∉ S` of
`∑ₑ P(e) · tv(law given one endpoint of e, law given e)` is at most `18β`.  It is proved for the
full auxiliary sample `EdgeRaoSample`, for the mask-retaining encoding of `(A, R_{-i})`, and for
Rao's printed `(A, R_{-i})` with the target mask bit erased.  For `β ≥ 1/18` the bound is trivial;
for `β < 1/18` it comes from the fixed-event estimates of Claim 30, assumed through the classes
`RaoPaperFixedEventSmallSupportTv` and `RaoFixedEventSampleCompletionTv`.

The statements are phrased at the `EdgeRaoSample` level, not at the raw hidden-edge-vector level:
the raw vector fibers expose the target hidden edge, and a comparison at that level is stronger
than what Rao's argument provides.
-/

namespace Games.Rao

noncomputable section

section
open Probability Games.EdgeProjectionGame

universe uX uY uA uB uE

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB} {E : Type uE}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- For each coordinate `i`, the edge-weighted statistical distance between the Alice
endpoint-conditioned sample law and the true reference law is at most one.  This gives the
large-`β` case of Rao's conditional-mutual-information estimate. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoSampleGivenLeft_trueReferenceLaw_weighted_tv_sum_le_one
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (G.edgeRaoSampleGivenLeftCoord n σ S hS i (G.left e))
        (G.edgeRaoTrueReferenceLaw n σ S hS i e)) ≤ 1 := by
  let Pe := G.conditionedCoordinateEdgeMarginal n σ S hS i
  have hmass : (∑ e, (Pe.p e : ℝ)) = 1 := Pe.sum_real_p_eq_one
  calc
    (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (G.edgeRaoSampleGivenLeftCoord n σ S hS i (G.left e))
        (G.edgeRaoTrueReferenceLaw n σ S hS i e))
        ≤ ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) * 1 := by
          refine Finset.sum_le_sum ?_
          intro e _he
          exact mul_le_mul_of_nonneg_left
            (FDist.tv_le_one
              (G.edgeRaoSampleGivenLeftCoord n σ S hS i (G.left e))
              (G.edgeRaoTrueReferenceLaw n σ S hS i e))
            (NNReal.coe_nonneg _)
    _ = 1 := by
          simp [Pe, hmass]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- For each coordinate `i`, the edge-weighted statistical distance between the true reference law
and the Bob endpoint-conditioned sample law is at most one. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoSampleGivenRight_trueReferenceLaw_weighted_tv_sum_le_one
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (G.edgeRaoTrueReferenceLaw n σ S hS i e)
        (G.edgeRaoSampleGivenRightCoord n σ S hS i (G.right e))) ≤ 1 := by
  let Pe := G.conditionedCoordinateEdgeMarginal n σ S hS i
  have hmass : (∑ e, (Pe.p e : ℝ)) = 1 := Pe.sum_real_p_eq_one
  calc
    (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (G.edgeRaoTrueReferenceLaw n σ S hS i e)
        (G.edgeRaoSampleGivenRightCoord n σ S hS i (G.right e)))
        ≤ ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) * 1 := by
          refine Finset.sum_le_sum ?_
          intro e _he
          exact mul_le_mul_of_nonneg_left
            (FDist.tv_le_one
              (G.edgeRaoTrueReferenceLaw n σ S hS i e)
              (G.edgeRaoSampleGivenRightCoord n σ S hS i (G.right e)))
            (NNReal.coe_nonneg _)
    _ = 1 := by
          simp [Pe, hmass]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- For `β ≥ 1/18`, the Alice endpoint-fiber estimate for the auxiliary sample holds trivially:
the average is at most `1 ≤ 18β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoSampleGivenLeft_trueReferenceLaw_tv_le_of_large_beta
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hlarge : (1 : ℝ) / 18 ≤ β) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoSampleGivenLeftCoord n σ S hS i (G.left e))
            (G.edgeRaoTrueReferenceLaw n σ S hS i e))
      ≤ 18 * β := by
  have havg_le_one :
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (G.edgeRaoSampleGivenLeftCoord n σ S hS i (G.left e))
              (G.edgeRaoTrueReferenceLaw n σ S hS i e)) ≤ 1 := by
    exact avgOutside_le_of_forall_le S _ (by norm_num) (by
      intro i _hi
      exact G.edgeRaoSampleGivenLeft_trueReferenceLaw_weighted_tv_sum_le_one n σ S hS i)
  have hone : (1 : ℝ) ≤ 18 * β := by nlinarith
  exact le_trans havg_le_one hone

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- For `β ≥ 1/18`, the Bob endpoint-fiber estimate for the auxiliary sample holds trivially:
the average is at most `1 ≤ 18β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoSampleGivenRight_trueReferenceLaw_tv_le_of_large_beta
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hlarge : (1 : ℝ) / 18 ≤ β) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoTrueReferenceLaw n σ S hS i e)
            (G.edgeRaoSampleGivenRightCoord n σ S hS i (G.right e)))
      ≤ 18 * β := by
  have havg_le_one :
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (G.edgeRaoTrueReferenceLaw n σ S hS i e)
              (G.edgeRaoSampleGivenRightCoord n σ S hS i (G.right e))) ≤ 1 := by
    exact avgOutside_le_of_forall_le S _ (by norm_num) (by
      intro i _hi
      exact G.edgeRaoSampleGivenRight_trueReferenceLaw_weighted_tv_sum_le_one n σ S hS i)
  have hone : (1 : ℝ) ≤ 18 * β := by nlinarith
  exact le_trans havg_le_one hone

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- For each coordinate `i`, the edge-weighted statistical distance between the Alice
endpoint-conditioned and true laws of the mask-retaining `(A, R_{-i})` is at most one. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusGivenLeft_trueReferenceLaw_weighted_tv_sum_le_one
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (G.edgeRaoARMinusGivenLeftCoord n σ S hS i (G.left e))
        (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e)) ≤ 1 := by
  let Pe := G.conditionedCoordinateEdgeMarginal n σ S hS i
  have hmass : (∑ e, (Pe.p e : ℝ)) = 1 := Pe.sum_real_p_eq_one
  calc
    (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (G.edgeRaoARMinusGivenLeftCoord n σ S hS i (G.left e))
        (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e))
        ≤ ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) * 1 := by
          refine Finset.sum_le_sum ?_
          intro e _he
          exact mul_le_mul_of_nonneg_left
            (FDist.tv_le_one
              (G.edgeRaoARMinusGivenLeftCoord n σ S hS i (G.left e))
              (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e))
            (NNReal.coe_nonneg _)
    _ = 1 := by
          simp [Pe, hmass]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- For each coordinate `i`, the edge-weighted statistical distance between the true and Bob
endpoint-conditioned laws of the mask-retaining `(A, R_{-i})` is at most one. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusGivenRight_trueReferenceLaw_weighted_tv_sum_le_one
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e)
        (G.edgeRaoARMinusGivenRightCoord n σ S hS i (G.right e))) ≤ 1 := by
  let Pe := G.conditionedCoordinateEdgeMarginal n σ S hS i
  have hmass : (∑ e, (Pe.p e : ℝ)) = 1 := Pe.sum_real_p_eq_one
  calc
    (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e)
        (G.edgeRaoARMinusGivenRightCoord n σ S hS i (G.right e)))
        ≤ ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) * 1 := by
          refine Finset.sum_le_sum ?_
          intro e _he
          exact mul_le_mul_of_nonneg_left
            (FDist.tv_le_one
              (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e)
              (G.edgeRaoARMinusGivenRightCoord n σ S hS i (G.right e)))
            (NNReal.coe_nonneg _)
    _ = 1 := by
          simp [Pe, hmass]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- For `β ≥ 1/18`, the Alice endpoint-fiber estimate for the mask-retaining `(A, R_{-i})` holds
trivially. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusGivenLeft_trueReferenceLaw_tv_le_of_large_beta
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hlarge : (1 : ℝ) / 18 ≤ β) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoARMinusGivenLeftCoord n σ S hS i (G.left e))
            (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e))
      ≤ 18 * β := by
  have havg_le_one :
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (G.edgeRaoARMinusGivenLeftCoord n σ S hS i (G.left e))
              (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e)) ≤ 1 := by
    exact avgOutside_le_of_forall_le S _ (by norm_num) (by
      intro i _hi
      exact G.edgeRaoARMinusGivenLeft_trueReferenceLaw_weighted_tv_sum_le_one n σ S hS i)
  have hone : (1 : ℝ) ≤ 18 * β := by nlinarith
  exact le_trans havg_le_one hone

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- For `β ≥ 1/18`, the Bob endpoint-fiber estimate for the mask-retaining `(A, R_{-i})` holds
trivially. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusGivenRight_trueReferenceLaw_tv_le_of_large_beta
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hlarge : (1 : ℝ) / 18 ≤ β) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e)
            (G.edgeRaoARMinusGivenRightCoord n σ S hS i (G.right e)))
      ≤ 18 * β := by
  have havg_le_one :
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e)
              (G.edgeRaoARMinusGivenRightCoord n σ S hS i (G.right e))) ≤ 1 := by
    exact avgOutside_le_of_forall_le S _ (by norm_num) (by
      intro i _hi
      exact G.edgeRaoARMinusGivenRight_trueReferenceLaw_weighted_tv_sum_le_one n σ S hS i)
  have hone : (1 : ℝ) ≤ 18 * β := by nlinarith
  exact le_trans havg_le_one hone

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- For each coordinate `i`, the edge-weighted statistical distance between the Alice
endpoint-conditioned and true laws of Rao's printed `(A, R_{-i})` is at most one. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoPaperARMinusGivenLeft_trueReferenceLaw_weighted_tv_sum_le_one
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (G.edgeRaoPaperARMinusGivenLeftCoord n σ S hS i (G.left e))
        (G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e)) ≤ 1 := by
  let Pe := G.conditionedCoordinateEdgeMarginal n σ S hS i
  have hmass : (∑ e, (Pe.p e : ℝ)) = 1 := Pe.sum_real_p_eq_one
  calc
    (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (G.edgeRaoPaperARMinusGivenLeftCoord n σ S hS i (G.left e))
        (G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e))
        ≤ ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) * 1 := by
          refine Finset.sum_le_sum ?_
          intro e _he
          exact mul_le_mul_of_nonneg_left
            (FDist.tv_le_one
              (G.edgeRaoPaperARMinusGivenLeftCoord n σ S hS i (G.left e))
              (G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e))
            (NNReal.coe_nonneg _)
    _ = 1 := by
          simp [Pe, hmass]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- For each coordinate `i`, the edge-weighted statistical distance between the true and Bob
endpoint-conditioned laws of Rao's printed `(A, R_{-i})` is at most one. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoPaperARMinusGivenRight_trueReferenceLaw_weighted_tv_sum_le_one
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e)
        (G.edgeRaoPaperARMinusGivenRightCoord n σ S hS i (G.right e))) ≤ 1 := by
  let Pe := G.conditionedCoordinateEdgeMarginal n σ S hS i
  have hmass : (∑ e, (Pe.p e : ℝ)) = 1 := Pe.sum_real_p_eq_one
  calc
    (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e)
        (G.edgeRaoPaperARMinusGivenRightCoord n σ S hS i (G.right e)))
        ≤ ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) * 1 := by
          refine Finset.sum_le_sum ?_
          intro e _he
          exact mul_le_mul_of_nonneg_left
            (FDist.tv_le_one
              (G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e)
              (G.edgeRaoPaperARMinusGivenRightCoord n σ S hS i (G.right e)))
            (NNReal.coe_nonneg _)
    _ = 1 := by
          simp [Pe, hmass]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- For `β ≥ 1/18`, the Alice endpoint-fiber estimate for Rao's printed `(A, R_{-i})` holds
trivially. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoPaperARMinusGivenLeft_trueReferenceLaw_tv_le_of_large_beta
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hlarge : (1 : ℝ) / 18 ≤ β) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoPaperARMinusGivenLeftCoord n σ S hS i (G.left e))
            (G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e))
      ≤ 18 * β := by
  have havg_le_one :
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (G.edgeRaoPaperARMinusGivenLeftCoord n σ S hS i (G.left e))
              (G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e)) ≤ 1 := by
    exact avgOutside_le_of_forall_le S _ (by norm_num) (by
      intro i _hi
      exact G.edgeRaoPaperARMinusGivenLeft_trueReferenceLaw_weighted_tv_sum_le_one
        n σ S hS i)
  have hone : (1 : ℝ) ≤ 18 * β := by nlinarith
  exact le_trans havg_le_one hone

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- For `β ≥ 1/18`, the Bob endpoint-fiber estimate for Rao's printed `(A, R_{-i})` holds
trivially. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoPaperARMinusGivenRight_trueReferenceLaw_tv_le_of_large_beta
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hlarge : (1 : ℝ) / 18 ≤ β) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e)
            (G.edgeRaoPaperARMinusGivenRightCoord n σ S hS i (G.right e)))
      ≤ 18 * β := by
  have havg_le_one :
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e)
              (G.edgeRaoPaperARMinusGivenRightCoord n σ S hS i (G.right e))) ≤ 1 := by
    exact avgOutside_le_of_forall_le S _ (by norm_num) (by
      intro i _hi
      exact G.edgeRaoPaperARMinusGivenRight_trueReferenceLaw_weighted_tv_sum_le_one
        n σ S hS i)
  have hone : (1 : ℝ) ≤ 18 * β := by nlinarith
  exact le_trans havg_le_one hone

/-- For `0 < β < 1/18`, the Alice endpoint-fiber estimate (average at most `18β`) for Rao's printed
`(A, R_{-i})`, assuming the class `RaoPaperFixedEventSmallSupportTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoPaperARMinusGivenLeft_trueReferenceLaw_tv_le_of_small_beta
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoPaperARMinusGivenLeftCoord n σ S hS i (G.left e))
            (G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e))
      ≤ 18 * β := by
  have htv :=
    G.avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le
      n σ S hβ hsmall hS hsize hdense
  have hfun :
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoPaperARMinusGivenLeftCoord n σ S hS i (G.left e))
            (G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e)) =
        fun i => G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i := by
    funext i
    exact (G.edgeRaoLeftPaperARMinusCondFiberTv_eq_weighted_paper_arMinus_true_tv
      n σ S hS i).symm
  rwa [hfun]

/-- For `0 < β < 1/18`, the Bob endpoint-fiber estimate (average at most `18β`) for Rao's printed
`(A, R_{-i})`, assuming the class `RaoPaperFixedEventSmallSupportTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoPaperARMinusGivenRight_trueReferenceLaw_tv_le_of_small_beta
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e)
            (G.edgeRaoPaperARMinusGivenRightCoord n σ S hS i (G.right e)))
      ≤ 18 * β := by
  have htv :=
    G.avgOutside_edgeRaoRightPaperARMinusCondFiberTv_le
      n σ S hβ hsmall hS hsize hdense
  have hfun :
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e)
            (G.edgeRaoPaperARMinusGivenRightCoord n σ S hS i (G.right e))) =
        fun i => G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i := by
    funext i
    exact (G.edgeRaoRightPaperARMinusCondFiberTv_eq_weighted_true_paper_arMinus_tv
      n σ S hS i).symm
  rwa [hfun]

/-- Rao's Alice endpoint statistical-distance estimate for the printed `(A, R_{-i})`: for `β > 0`
under the size and density hypotheses on `S`, the average edge-weighted distance is at most `18β`.
Assumes the class `RaoPaperFixedEventSmallSupportTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoPaperARMinusGivenLeft_trueReferenceLaw_tv_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoPaperARMinusGivenLeftCoord n σ S hS i (G.left e))
            (G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e))
      ≤ 18 * β := by
  by_cases hlarge : (1 : ℝ) / 18 ≤ β
  · exact
      G.avgOutside_edgeRaoPaperARMinusGivenLeft_trueReferenceLaw_tv_le_of_large_beta
        n σ S hS hlarge
  · exact
      G.avgOutside_edgeRaoPaperARMinusGivenLeft_trueReferenceLaw_tv_le_of_small_beta
        n σ S hβ (lt_of_not_ge hlarge) hS hsize hdense

/-- Rao's Bob endpoint statistical-distance estimate for the printed `(A, R_{-i})`: for `β > 0`
under the size and density hypotheses on `S`, the average edge-weighted distance is at most `18β`.
Assumes the class `RaoPaperFixedEventSmallSupportTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoPaperARMinusGivenRight_trueReferenceLaw_tv_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e)
            (G.edgeRaoPaperARMinusGivenRightCoord n σ S hS i (G.right e)))
      ≤ 18 * β := by
  by_cases hlarge : (1 : ℝ) / 18 ≤ β
  · exact
      G.avgOutside_edgeRaoPaperARMinusGivenRight_trueReferenceLaw_tv_le_of_large_beta
        n σ S hS hlarge
  · exact
      G.avgOutside_edgeRaoPaperARMinusGivenRight_trueReferenceLaw_tv_le_of_small_beta
        n σ S hβ (lt_of_not_ge hlarge) hS hsize hdense

/-- For `0 < β < 1/18`, the Alice endpoint-fiber estimate for the mask-retaining `(A, R_{-i})`,
transferred from the printed variable; assumes the class `RaoPaperFixedEventSmallSupportTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusGivenLeft_trueReferenceLaw_tv_le_of_small_beta
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoARMinusGivenLeftCoord n σ S hS i (G.left e))
            (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e))
      ≤ 18 * β := by
  have htv :=
    G.avgOutside_edgeRaoLeftARMinusCondFiberTv_le_of_paper
      n σ S hβ hsmall hS hsize hdense
  have hfun :
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoARMinusGivenLeftCoord n σ S hS i (G.left e))
            (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e)) =
        fun i => G.edgeRaoLeftARMinusCondFiberTv n σ S hS i := by
    funext i
    exact (G.edgeRaoLeftARMinusCondFiberTv_eq_weighted_arMinus_true_tv n σ S hS i).symm
  rwa [hfun]

/-- For `0 < β < 1/18`, the Bob endpoint-fiber estimate for the mask-retaining `(A, R_{-i})`,
transferred from the printed variable; assumes the class `RaoPaperFixedEventSmallSupportTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusGivenRight_trueReferenceLaw_tv_le_of_small_beta
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e)
            (G.edgeRaoARMinusGivenRightCoord n σ S hS i (G.right e)))
      ≤ 18 * β := by
  have htv :=
    G.avgOutside_edgeRaoRightARMinusCondFiberTv_le_of_paper
      n σ S hβ hsmall hS hsize hdense
  have hfun :
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e)
            (G.edgeRaoARMinusGivenRightCoord n σ S hS i (G.right e))) =
        fun i => G.edgeRaoRightARMinusCondFiberTv n σ S hS i := by
    funext i
    exact (G.edgeRaoRightARMinusCondFiberTv_eq_weighted_true_arMinus_tv n σ S hS i).symm
  rwa [hfun]

/-- Rao's Alice endpoint statistical-distance estimate for the mask-retaining `(A, R_{-i})`: for
`β > 0` under the size and density hypotheses on `S`, the average is at most `18β`.  Assumes the
class `RaoPaperFixedEventSmallSupportTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusGivenLeft_trueReferenceLaw_tv_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoARMinusGivenLeftCoord n σ S hS i (G.left e))
            (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e))
      ≤ 18 * β := by
  by_cases hlarge : (1 : ℝ) / 18 ≤ β
  · exact
      G.avgOutside_edgeRaoARMinusGivenLeft_trueReferenceLaw_tv_le_of_large_beta
        n σ S hS hlarge
  · exact
      G.avgOutside_edgeRaoARMinusGivenLeft_trueReferenceLaw_tv_le_of_small_beta
        n σ S hβ (lt_of_not_ge hlarge) hS hsize hdense

/-- Rao's Bob endpoint statistical-distance estimate for the mask-retaining `(A, R_{-i})`: for
`β > 0` under the size and density hypotheses on `S`, the average is at most `18β`.  Assumes the
class `RaoPaperFixedEventSmallSupportTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusGivenRight_trueReferenceLaw_tv_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e)
            (G.edgeRaoARMinusGivenRightCoord n σ S hS i (G.right e)))
      ≤ 18 * β := by
  by_cases hlarge : (1 : ℝ) / 18 ≤ β
  · exact
      G.avgOutside_edgeRaoARMinusGivenRight_trueReferenceLaw_tv_le_of_large_beta
        n σ S hS hlarge
  · exact
      G.avgOutside_edgeRaoARMinusGivenRight_trueReferenceLaw_tv_le_of_small_beta
        n σ S hβ (lt_of_not_ge hlarge) hS hsize hdense

/-- For `0 < β < 1/18`, the Alice endpoint-fiber estimate for the full auxiliary sample (Rao's
heavy-answer statistical-distance estimate), assuming the class `RaoFixedEventSampleCompletionTv`.
-/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoSampleGivenLeft_trueReferenceLaw_tv_le_of_small_beta
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoSampleGivenLeftCoord n σ S hS i (G.left e))
            (G.edgeRaoTrueReferenceLaw n σ S hS i e))
      ≤ 18 * β := by
  have htv :=
    G.avgOutside_edgeRaoLeftCondFiberTv_le_of_smallSupport
      n σ S hβ hsmall hS hsize hdense
  have hfun :
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoSampleGivenLeftCoord n σ S hS i (G.left e))
            (G.edgeRaoTrueReferenceLaw n σ S hS i e)) =
        fun i => G.edgeRaoLeftCondFiberTv n σ S hS i := by
    funext i
    exact (G.edgeRaoLeftCondFiberTv_eq_weighted_sample_true_tv n σ S hS i).symm
  rwa [hfun]

/-- For `0 < β < 1/18`, the Bob endpoint-fiber estimate for the full auxiliary sample (Rao's
heavy-answer statistical-distance estimate), assuming the class `RaoFixedEventSampleCompletionTv`.
-/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoSampleGivenRight_trueReferenceLaw_tv_le_of_small_beta
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoTrueReferenceLaw n σ S hS i e)
            (G.edgeRaoSampleGivenRightCoord n σ S hS i (G.right e)))
      ≤ 18 * β := by
  have htv :=
    G.avgOutside_edgeRaoRightCondFiberTv_le_of_smallSupport
      n σ S hβ hsmall hS hsize hdense
  have hfun :
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoTrueReferenceLaw n σ S hS i e)
            (G.edgeRaoSampleGivenRightCoord n σ S hS i (G.right e))) =
        fun i => G.edgeRaoRightCondFiberTv n σ S hS i := by
    funext i
    exact (G.edgeRaoRightCondFiberTv_eq_weighted_true_sample_tv n σ S hS i).symm
  rwa [hfun]

/-- Rao's conditional-fiber statistical-distance estimate for Alice endpoint fibers, assuming the
class `RaoFixedEventSampleCompletionTv`: for `β > 0` under the size and density hypotheses on `S`,
the average over `i ∉ S` of the edge-weighted distance is at most `18β`.

After conditioning on the selected coordinates winning, the average endpoint-conditioned Rao
auxiliary law is close to the true hidden-edge-conditioned auxiliary law.  The comparison is made
after postprocessing, rather than on raw edge-vector fibers (which would be too strong): the
postprocessed Rao sample hides the target hidden edge and only retains Alice's target endpoint on
the Alice side. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoSampleGivenLeft_trueReferenceLaw_tv_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoSampleGivenLeftCoord n σ S hS i (G.left e))
            (G.edgeRaoTrueReferenceLaw n σ S hS i e))
      ≤ 18 * β := by
  by_cases hlarge : (1 : ℝ) / 18 ≤ β
  · exact
      G.avgOutside_edgeRaoSampleGivenLeft_trueReferenceLaw_tv_le_of_large_beta
        n σ S hS hlarge
  · exact
      G.avgOutside_edgeRaoSampleGivenLeft_trueReferenceLaw_tv_le_of_small_beta
        n σ S hβ (lt_of_not_ge hlarge) hS hsize hdense

/-- Rao's conditional-fiber statistical-distance estimate for Bob endpoint fibers, assuming the
class `RaoFixedEventSampleCompletionTv`; the Bob-side analogue of
`avgOutside_edgeRaoSampleGivenLeft_trueReferenceLaw_tv_le`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoSampleGivenRight_trueReferenceLaw_tv_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoTrueReferenceLaw n σ S hS i e)
            (G.edgeRaoSampleGivenRightCoord n σ S hS i (G.right e)))
      ≤ 18 * β := by
  by_cases hlarge : (1 : ℝ) / 18 ≤ β
  · exact
      G.avgOutside_edgeRaoSampleGivenRight_trueReferenceLaw_tv_le_of_large_beta
        n σ S hS hlarge
  · exact
      G.avgOutside_edgeRaoSampleGivenRight_trueReferenceLaw_tv_le_of_small_beta
        n σ S hβ (lt_of_not_ge hlarge) hS hsize hdense

end

end

end Games.Rao
