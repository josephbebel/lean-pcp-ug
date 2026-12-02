import UniqueGames.InfluenceList.Projection.LabelCover
import Invariance.Mossel.Multilinear.HighInfluenceSet

/-!
# Edge-local block-list soundness for projection Label Cover

This file implements the bounded-degree union-decoding route for projection
Label Cover.  The point is to keep the analytic block scores local to each
projection edge: high right blocks are unioned into right vertex lists, and
high left blocks are pulled back through the projection fibers and unioned into
left vertex lists.  No comparison with edge-independent individual Fourier
influences is required.
-/

namespace Invariance
section

open scoped BigOperators


noncomputable section

section
open UniqueGames UniqueGames.ProjectionOuter UniqueGames

variable {RL RR D : ℕ} (G : ProjectionOuter RL RR D)

/-- The `{0,1}` indicator for projection-list satisfaction on one edge. -/
def _root_.UniqueGames.ProjectionOuter.listSatisfiedIndicator
    (LU : G.U → Finset (Fin RL)) (LV : G.V → Finset (Fin RR)) (e : G.E) : ℝ := by
  classical
  exact if G.listSatisfied LU LV e then 1 else 0

theorem _root_.UniqueGames.ProjectionOuter.listValue_eq_avg_listSatisfiedIndicator
    (LU : G.U → Finset (Fin RL)) (LV : G.V → Finset (Fin RR)) :
    G.listValue LU LV =
      Probability.avg fun e : G.E => G.listSatisfiedIndicator LU LV e := by
  rfl

/-- Edges incident to a left vertex. -/
def _root_.UniqueGames.ProjectionOuter.leftIncidentEdges (u : G.U) : Finset G.E := by
  classical
  exact Finset.univ.filter fun e : G.E => G.source e = u

/-- Edges incident to a right vertex. -/
def _root_.UniqueGames.ProjectionOuter.rightIncidentEdges (v : G.V) : Finset G.E := by
  classical
  exact Finset.univ.filter fun e : G.E => G.target e = v

@[simp]
theorem _root_.UniqueGames.ProjectionOuter.mem_leftIncidentEdges_iff {u : G.U} {e : G.E} :
    e ∈ G.leftIncidentEdges u ↔ G.source e = u := by
  classical
  simp [leftIncidentEdges]

@[simp]
theorem _root_.UniqueGames.ProjectionOuter.mem_rightIncidentEdges_iff {v : G.V} {e : G.E} :
    e ∈ G.rightIncidentEdges v ↔ G.target e = v := by
  classical
  simp [rightIncidentEdges]

/-- Left/right degree bounds for the projection outer incidence graph. -/
structure _root_.UniqueGames.ProjectionOuter.EdgeDegreeBounds (ΔL ΔR : ℕ) : Prop where
  left : ∀ u : G.U, (G.leftIncidentEdges u).card ≤ ΔL
  right : ∀ v : G.V, (G.rightIncidentEdges v).card ≤ ΔR

/-- Edge-local right-label block scores produced by the padded projection block theorem. -/
structure _root_.UniqueGames.ProjectionOuter.EdgeLocalBlockScores where
  left : G.E → Fin RR → ℝ
  right : G.E → Fin RR → ℝ

/-- The projection fiber over a right block on one edge. -/
def _root_.UniqueGames.ProjectionOuter.projectionFiber (e : G.E) (j : Fin RR) : Finset (Fin RL) := by
  classical
  exact Finset.univ.filter fun i : Fin RL => G.proj e i = j

@[simp]
theorem _root_.UniqueGames.ProjectionOuter.mem_projectionFiber_iff {e : G.E} {j : Fin RR} {i : Fin RL} :
    i ∈ G.projectionFiber e j ↔ G.proj e i = j := by
  classical
  simp [projectionFiber]

/-- High left blocks on an edge, indexed by right labels after projection. -/
def _root_.UniqueGames.ProjectionOuter.highLeftBlocks (S : G.EdgeLocalBlockScores) (Θ : ℝ) (e : G.E) :
    Finset (Fin RR) := by
  classical
  exact Finset.univ.filter fun j : Fin RR => Θ < S.left e j

/-- High right blocks on an edge. -/
def _root_.UniqueGames.ProjectionOuter.highRightBlocks (S : G.EdgeLocalBlockScores) (Θ : ℝ) (e : G.E) :
    Finset (Fin RR) := by
  classical
  exact Finset.univ.filter fun j : Fin RR => Θ < S.right e j

@[simp]
theorem _root_.UniqueGames.ProjectionOuter.mem_highLeftBlocks_iff
    {S : G.EdgeLocalBlockScores} {Θ : ℝ} {e : G.E} {j : Fin RR} :
    j ∈ G.highLeftBlocks S Θ e ↔ Θ < S.left e j := by
  classical
  simp [highLeftBlocks]

@[simp]
theorem _root_.UniqueGames.ProjectionOuter.mem_highRightBlocks_iff
    {S : G.EdgeLocalBlockScores} {Θ : ℝ} {e : G.E} {j : Fin RR} :
    j ∈ G.highRightBlocks S Θ e ↔ Θ < S.right e j := by
  classical
  simp [highRightBlocks]

/--
Budget and support facts for edge-local block scores.  The `left_empty` field
is the formal version of the empty-fiber observation: a left block with no
preimage has zero score.
-/
structure _root_.UniqueGames.ProjectionOuter.EdgeLocalBlockScoreBudget
    (S : G.EdgeLocalBlockScores) (BL BR : ℝ) : Prop where
  left_nonneg : ∀ e : G.E, ∀ j : Fin RR, 0 ≤ S.left e j
  right_nonneg : ∀ e : G.E, ∀ j : Fin RR, 0 ≤ S.right e j
  left_sum_le : ∀ e : G.E, (∑ j : Fin RR, S.left e j) ≤ BL
  right_sum_le : ∀ e : G.E, (∑ j : Fin RR, S.right e j) ≤ BR
  left_budget_nonneg : 0 ≤ BL
  right_budget_nonneg : 0 ≤ BR
  left_empty : ∀ e : G.E, ∀ j : Fin RR,
    (G.projectionFiber e j).card = 0 → S.left e j = 0

/--
The left vertex list obtained by unioning all incident high left blocks, pulled
back along the projection fibers.
-/
def _root_.UniqueGames.ProjectionOuter.edgeLocalLeftBlockList
    (S : G.EdgeLocalBlockScores) (Θ : ℝ) (u : G.U) : Finset (Fin RL) := by
  classical
  exact (G.leftIncidentEdges u).biUnion fun e =>
    (G.highLeftBlocks S Θ e).biUnion fun j =>
      G.projectionFiber e j

/-- The right vertex list obtained by unioning all incident high right blocks. -/
def _root_.UniqueGames.ProjectionOuter.edgeLocalRightBlockList
    (S : G.EdgeLocalBlockScores) (Θ : ℝ) (v : G.V) : Finset (Fin RR) := by
  classical
  exact (G.rightIncidentEdges v).biUnion fun e =>
    G.highRightBlocks S Θ e

/-- A block profile is no-common on an edge when no right block is high on both sides. -/
def _root_.UniqueGames.ProjectionOuter.EdgeLocalBlockNoCommon
    (S : G.EdgeLocalBlockScores) (Θ : ℝ) (e : G.E) : Prop :=
  ∀ j : Fin RR, min (S.left e j) (S.right e j) ≤ Θ

theorem _root_.UniqueGames.ProjectionOuter.highBlocks_card_le_of_budget
    {ι : Type*} [Fintype ι] (score : ι → ℝ) {Θ B : ℝ}
    (hΘ : 0 < Θ)
    (hscore_nonneg : ∀ i : ι, 0 ≤ score i)
    (hbudget : (∑ i : ι, score i) ≤ B) :
    (((Finset.univ.filter fun i : ι => Θ < score i).card : ℝ) ≤ B / Θ) := by
  classical
  let high : Finset ι := Finset.univ.filter fun i : ι => Θ < score i
  have hlarge : ∀ i ∈ high, Θ ≤ score i := by
    intro i hi
    exact le_of_lt (by simpa [high] using hi)
  have hselected :
      (high.card : ℝ) * Θ ≤ ∑ i ∈ high, score i :=
    Mossel.finset_card_mul_le_sum_of_le high score hlarge
  have hto_univ :
      ∑ i ∈ high, score i ≤ ∑ i : ι, score i :=
    Mossel.finset_sum_le_univ_sum_of_nonneg high score hscore_nonneg
  rw [le_div_iff₀ hΘ]
  exact hselected.trans (hto_univ.trans hbudget)

theorem _root_.UniqueGames.ProjectionOuter.edgeLocalLeftBlockList_card_real_le
    {S : G.EdgeLocalBlockScores} {Θ BL BR : ℝ} {ΔL ΔR : ℕ}
    (hΘ : 0 < Θ)
    (Hdeg : G.EdgeDegreeBounds ΔL ΔR)
    (Hbudget : G.EdgeLocalBlockScoreBudget S BL BR)
    (u : G.U) :
    ((G.edgeLocalLeftBlockList S Θ u).card : ℝ)
      ≤ (ΔL : ℝ) * (D : ℝ) * (BL / Θ) := by
  classical
  have hcard_nat :
      (G.edgeLocalLeftBlockList S Θ u).card ≤
        (G.leftIncidentEdges u).sum fun e =>
          ((G.highLeftBlocks S Θ e).biUnion fun j =>
            G.projectionFiber e j).card := by
    unfold edgeLocalLeftBlockList
    exact Finset.card_biUnion_le
  have hcard_real :
      ((G.edgeLocalLeftBlockList S Θ u).card : ℝ) ≤
        ∑ e ∈ G.leftIncidentEdges u,
          (((G.highLeftBlocks S Θ e).biUnion fun j =>
            G.projectionFiber e j).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hinner :
      ∀ e ∈ G.leftIncidentEdges u,
        (((G.highLeftBlocks S Θ e).biUnion fun j =>
            G.projectionFiber e j).card : ℝ)
          ≤ (D : ℝ) * (BL / Θ) := by
    intro e _he
    have hinner_nat :
        ((G.highLeftBlocks S Θ e).biUnion fun j =>
            G.projectionFiber e j).card
          ≤
        (G.highLeftBlocks S Θ e).sum fun j => D := by
      calc
        ((G.highLeftBlocks S Θ e).biUnion fun j =>
            G.projectionFiber e j).card
            ≤
          (G.highLeftBlocks S Θ e).sum fun j =>
            (G.projectionFiber e j).card := by
              exact Finset.card_biUnion_le
        _ ≤ (G.highLeftBlocks S Θ e).sum fun _j => D := by
              exact Finset.sum_le_sum fun j _hj =>
                by simpa [projectionFiber] using G.multiplicity e j
    have hinner_real :
        (((G.highLeftBlocks S Θ e).biUnion fun j =>
            G.projectionFiber e j).card : ℝ)
          ≤
        ∑ j ∈ G.highLeftBlocks S Θ e, (D : ℝ) := by
      exact_mod_cast hinner_nat
    have hhigh :
        ((G.highLeftBlocks S Θ e).card : ℝ) ≤ BL / Θ := by
      simpa [highLeftBlocks] using
        highBlocks_card_le_of_budget
          (score := fun j : Fin RR => S.left e j)
          (Θ := Θ) (B := BL) hΘ (Hbudget.left_nonneg e)
          (Hbudget.left_sum_le e)
    calc
      (((G.highLeftBlocks S Θ e).biUnion fun j =>
          G.projectionFiber e j).card : ℝ)
          ≤ ∑ j ∈ G.highLeftBlocks S Θ e, (D : ℝ) := hinner_real
      _ = (G.highLeftBlocks S Θ e).card * (D : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (BL / Θ) * (D : ℝ) := by
            exact mul_le_mul_of_nonneg_right hhigh (Nat.cast_nonneg D)
      _ = (D : ℝ) * (BL / Θ) := by ring
  have hsum :
      (∑ e ∈ G.leftIncidentEdges u,
          (((G.highLeftBlocks S Θ e).biUnion fun j =>
            G.projectionFiber e j).card : ℝ))
        ≤
      ∑ _e ∈ G.leftIncidentEdges u, (D : ℝ) * (BL / Θ) := by
    exact Finset.sum_le_sum hinner
  have hdegree_real : ((G.leftIncidentEdges u).card : ℝ) ≤ ΔL := by
    exact_mod_cast Hdeg.left u
  have hunit_nonneg : 0 ≤ (D : ℝ) * (BL / Θ) := by
    exact mul_nonneg (Nat.cast_nonneg D)
      (div_nonneg Hbudget.left_budget_nonneg (le_of_lt hΘ))
  calc
    ((G.edgeLocalLeftBlockList S Θ u).card : ℝ)
        ≤ ∑ e ∈ G.leftIncidentEdges u,
            (((G.highLeftBlocks S Θ e).biUnion fun j =>
              G.projectionFiber e j).card : ℝ) := hcard_real
    _ ≤ ∑ _e ∈ G.leftIncidentEdges u, (D : ℝ) * (BL / Θ) := hsum
    _ = (G.leftIncidentEdges u).card * ((D : ℝ) * (BL / Θ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ΔL : ℝ) * ((D : ℝ) * (BL / Θ)) := by
          exact mul_le_mul_of_nonneg_right hdegree_real hunit_nonneg
    _ = (ΔL : ℝ) * (D : ℝ) * (BL / Θ) := by ring

theorem _root_.UniqueGames.ProjectionOuter.edgeLocalRightBlockList_card_real_le
    {S : G.EdgeLocalBlockScores} {Θ BL BR : ℝ} {ΔL ΔR : ℕ}
    (hΘ : 0 < Θ)
    (Hdeg : G.EdgeDegreeBounds ΔL ΔR)
    (Hbudget : G.EdgeLocalBlockScoreBudget S BL BR)
    (v : G.V) :
    ((G.edgeLocalRightBlockList S Θ v).card : ℝ)
      ≤ (ΔR : ℝ) * (BR / Θ) := by
  classical
  have hcard_nat :
      (G.edgeLocalRightBlockList S Θ v).card ≤
        (G.rightIncidentEdges v).sum fun e =>
          (G.highRightBlocks S Θ e).card := by
    unfold edgeLocalRightBlockList
    exact Finset.card_biUnion_le
  have hcard_real :
      ((G.edgeLocalRightBlockList S Θ v).card : ℝ) ≤
        ∑ e ∈ G.rightIncidentEdges v,
          ((G.highRightBlocks S Θ e).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hinner :
      ∀ e ∈ G.rightIncidentEdges v,
        ((G.highRightBlocks S Θ e).card : ℝ) ≤ BR / Θ := by
    intro e _he
    simpa [highRightBlocks] using
      highBlocks_card_le_of_budget
        (score := fun j : Fin RR => S.right e j)
        (Θ := Θ) (B := BR) hΘ (Hbudget.right_nonneg e)
        (Hbudget.right_sum_le e)
  have hsum :
      (∑ e ∈ G.rightIncidentEdges v,
          ((G.highRightBlocks S Θ e).card : ℝ))
        ≤
      ∑ _e ∈ G.rightIncidentEdges v, BR / Θ := by
    exact Finset.sum_le_sum hinner
  have hdegree_real : ((G.rightIncidentEdges v).card : ℝ) ≤ ΔR := by
    exact_mod_cast Hdeg.right v
  have hunit_nonneg : 0 ≤ BR / Θ :=
    div_nonneg Hbudget.right_budget_nonneg (le_of_lt hΘ)
  calc
    ((G.edgeLocalRightBlockList S Θ v).card : ℝ)
        ≤ ∑ e ∈ G.rightIncidentEdges v,
            ((G.highRightBlocks S Θ e).card : ℝ) := hcard_real
    _ ≤ ∑ _e ∈ G.rightIncidentEdges v, BR / Θ := hsum
    _ = (G.rightIncidentEdges v).card * (BR / Θ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ΔR : ℝ) * (BR / Θ) := by
          exact mul_le_mul_of_nonneg_right hdegree_real hunit_nonneg

theorem _root_.UniqueGames.ProjectionOuter.edgeLocalLeftBlockList_card_le
    {S : G.EdgeLocalBlockScores} {Θ BL BR : ℝ} {ΔL ΔR NU : ℕ}
    (hΘ : 0 < Θ)
    (Hdeg : G.EdgeDegreeBounds ΔL ΔR)
    (Hbudget : G.EdgeLocalBlockScoreBudget S BL BR)
    (hNU : (ΔL : ℝ) * (D : ℝ) * (BL / Θ) ≤ (NU : ℝ))
    (u : G.U) :
    (G.edgeLocalLeftBlockList S Θ u).card ≤ NU := by
  have hreal :
      ((G.edgeLocalLeftBlockList S Θ u).card : ℝ) ≤ (NU : ℝ) :=
    (G.edgeLocalLeftBlockList_card_real_le hΘ Hdeg Hbudget u).trans hNU
  exact_mod_cast hreal

theorem _root_.UniqueGames.ProjectionOuter.edgeLocalRightBlockList_card_le
    {S : G.EdgeLocalBlockScores} {Θ BL BR : ℝ} {ΔL ΔR NV : ℕ}
    (hΘ : 0 < Θ)
    (Hdeg : G.EdgeDegreeBounds ΔL ΔR)
    (Hbudget : G.EdgeLocalBlockScoreBudget S BL BR)
    (hNV : (ΔR : ℝ) * (BR / Θ) ≤ (NV : ℝ))
    (v : G.V) :
    (G.edgeLocalRightBlockList S Θ v).card ≤ NV := by
  have hreal :
      ((G.edgeLocalRightBlockList S Θ v).card : ℝ) ≤ (NV : ℝ) :=
    (G.edgeLocalRightBlockList_card_real_le hΘ Hdeg Hbudget v).trans hNV
  exact_mod_cast hreal

theorem _root_.UniqueGames.ProjectionOuter.edgeLocalBlockNoCommon_of_not_listSatisfied
    {S : G.EdgeLocalBlockScores} {Θ : ℝ}
    (hΘ : 0 < Θ)
    (Hbudget : G.EdgeLocalBlockScoreBudget S BL BR)
    {e : G.E}
    (hnot :
      ¬ G.listSatisfied
          (G.edgeLocalLeftBlockList S Θ)
          (G.edgeLocalRightBlockList S Θ) e) :
    G.EdgeLocalBlockNoCommon S Θ e := by
  classical
  intro j
  by_cases hleft : Θ < S.left e j
  · by_cases hright : Θ < S.right e j
    · have hfiber_card_ne : (G.projectionFiber e j).card ≠ 0 := by
        intro hzero
        have hleft_zero := Hbudget.left_empty e j hzero
        nlinarith
      have hfiber_nonempty : (G.projectionFiber e j).Nonempty :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero hfiber_card_ne)
      rcases hfiber_nonempty with ⟨i, hi⟩
      have hproj : G.proj e i = j := (G.mem_projectionFiber_iff).mp hi
      have hi_left :
          i ∈ G.edgeLocalLeftBlockList S Θ (G.source e) := by
        unfold edgeLocalLeftBlockList
        rw [Finset.mem_biUnion]
        refine ⟨e, ?_, ?_⟩
        · simp
        · rw [Finset.mem_biUnion]
          refine ⟨j, ?_, hi⟩
          simp [hleft]
      have hi_right :
          G.proj e i ∈ G.edgeLocalRightBlockList S Θ (G.target e) := by
        unfold edgeLocalRightBlockList
        rw [Finset.mem_biUnion]
        refine ⟨e, ?_, ?_⟩
        · simp
        · simp [hproj, hright]
      exact (hnot ⟨i, hi_left, hi_right⟩).elim
    · have hright_le : S.right e j ≤ Θ := le_of_not_gt hright
      exact (min_le_right (S.left e j) (S.right e j)).trans hright_le
  · have hleft_le : S.left e j ≤ Θ := le_of_not_gt hleft
    exact (min_le_left (S.left e j) (S.right e j)).trans hleft_le

theorem _root_.UniqueGames.ProjectionOuter.edgeLocal_acceptance_le_sigma_add_indicator
    {S : G.EdgeLocalBlockScores} {Θ σ : ℝ} {acc : G.E → ℝ}
    (hΘ : 0 < Θ)
    (Hbudget : G.EdgeLocalBlockScoreBudget S BL BR)
    (hlocal : ∀ e : G.E, G.EdgeLocalBlockNoCommon S Θ e → acc e ≤ σ)
    (hone : ∀ e : G.E, acc e ≤ 1)
    (e : G.E) :
    acc e ≤
      σ + (1 - σ) *
        G.listSatisfiedIndicator
          (G.edgeLocalLeftBlockList S Θ)
          (G.edgeLocalRightBlockList S Θ) e := by
  classical
  by_cases hsat :
      G.listSatisfied
        (G.edgeLocalLeftBlockList S Θ)
        (G.edgeLocalRightBlockList S Θ) e
  · simp [listSatisfiedIndicator, hsat]
    exact hone e
  · simp [listSatisfiedIndicator, hsat]
    exact hlocal e
      (G.edgeLocalBlockNoCommon_of_not_listSatisfied hΘ Hbudget hsat)

/--
Main edge-local block-list soundness theorem.  A local block MIST theorem on
unsatisfied edges plus bounded-degree union decoding gives the usual
`σ + (1 - σ) * ν` global bound, without converting block scores to
edge-independent coordinate influences.
-/
theorem _root_.UniqueGames.ProjectionOuter.edgeLocalBlockListSoundness
    {S : G.EdgeLocalBlockScores} {Θ σ ν BL BR : ℝ}
    {ΔL ΔR NU NV : ℕ} {acc : G.E → ℝ}
    (hΘ : 0 < Θ)
    (hσ_le_one : σ ≤ 1)
    (Hdeg : G.EdgeDegreeBounds ΔL ΔR)
    (Hbudget : G.EdgeLocalBlockScoreBudget S BL BR)
    (hNU : (ΔL : ℝ) * (D : ℝ) * (BL / Θ) ≤ (NU : ℝ))
    (hNV : (ΔR : ℝ) * (BR / Θ) ≤ (NV : ℝ))
    (hListSound : G.ListSound NU NV ν)
    (hlocal : ∀ e : G.E, G.EdgeLocalBlockNoCommon S Θ e → acc e ≤ σ)
    (hone : ∀ e : G.E, acc e ≤ 1) :
    Probability.avg acc ≤ σ + (1 - σ) * ν := by
  classical
  let LU : G.U → Finset (Fin RL) := G.edgeLocalLeftBlockList S Θ
  let LV : G.V → Finset (Fin RR) := G.edgeLocalRightBlockList S Θ
  have hpoint :
      ∀ e : G.E,
        acc e ≤
          σ + (1 - σ) *
            G.listSatisfiedIndicator LU LV e := by
    intro e
    simpa [LU, LV] using
      G.edgeLocal_acceptance_le_sigma_add_indicator
        (S := S) (Θ := Θ) (σ := σ) (acc := acc)
        hΘ Hbudget hlocal hone e
  have havg_point :
      Probability.avg acc ≤
        Probability.avg (fun e : G.E =>
          σ + (1 - σ) * G.listSatisfiedIndicator LU LV e) :=
    influenceListAvg_le_avg_of_mono hpoint
  have havg_affine :
      Probability.avg (fun e : G.E =>
          σ + (1 - σ) * G.listSatisfiedIndicator LU LV e)
        =
      σ + (1 - σ) * G.listValue LU LV := by
    rw [G.listValue_eq_avg_listSatisfiedIndicator LU LV]
    exact influenceListAvg_const_add_mul σ (1 - σ)
      (fun e : G.E => G.listSatisfiedIndicator LU LV e)
  have hLU : ∀ u, (LU u).card ≤ NU := by
    intro u
    exact G.edgeLocalLeftBlockList_card_le
      (S := S) (Θ := Θ) (BL := BL) (BR := BR)
      (ΔL := ΔL) (ΔR := ΔR) (NU := NU)
      hΘ Hdeg Hbudget hNU u
  have hLV : ∀ v, (LV v).card ≤ NV := by
    intro v
    exact G.edgeLocalRightBlockList_card_le
      (S := S) (Θ := Θ) (BL := BL) (BR := BR)
      (ΔL := ΔL) (ΔR := ΔR) (NV := NV)
      hΘ Hdeg Hbudget hNV v
  have houter : G.listValue LU LV ≤ ν := hListSound LU LV hLU hLV
  have hcoef_nonneg : 0 ≤ 1 - σ := sub_nonneg.mpr hσ_le_one
  calc
    Probability.avg acc
        ≤ Probability.avg (fun e : G.E =>
          σ + (1 - σ) * G.listSatisfiedIndicator LU LV e) :=
          havg_point
    _ = σ + (1 - σ) * G.listValue LU LV := havg_affine
    _ ≤ σ + (1 - σ) * ν := by
          have hmul :
              (1 - σ) * G.listValue LU LV ≤ (1 - σ) * ν :=
            mul_le_mul_of_nonneg_left houter hcoef_nonneg
          nlinarith

end

end

end
end Invariance
