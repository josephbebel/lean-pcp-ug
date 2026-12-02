import Probability.FDist.Pi.Update
import Games.Rao.General.Variables.SourceProduct

/-!
# Coarse target support for arbitrary-game Rao variables

Conditioning a finite distribution on an event of positive mass cannot create new support, even
after a deterministic map. Applied to Rao's source (repeated questions with a side mask)
conditioned on winning the selected coordinates, this shows that every value of a coarsening
`Coarse : X × Y → C` of the target question with positive conditioned mass already has positive
mass under the one-shot question law `G.q`. This is used when a fresh target question is resampled
from `G.q` inside a fiber of `Coarse`.
-/

namespace Games.Rao

noncomputable section

section
open Probability

/-- Conditioning on a positive event cannot create new support after deterministic
postprocessing. -/
theorem _root_.Probability.FDist.map_ne_zero_of_cond_map_ne_zero_general
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FDist α) (E : α → Prop) [DecidablePred E]
    (hE : μ.probNNReal E ≠ 0) (f : α → β) (b : β)
    (hb : ((μ.cond E hE).map f).p b ≠ 0) :
    (μ.map f).p b ≠ 0 := by
  classical
  intro hbase
  have hsub :
      μ.probNNReal (fun a => E a ∧ f a = b) = 0 := by
    have hle :
        μ.probNNReal (fun a => E a ∧ f a = b) ≤
          μ.probNNReal (fun a => f a = b) :=
      μ.probNNReal_mono (by
        intro a ha
        exact ha.2)
    have hbaseProb : μ.probNNReal (fun a => f a = b) = 0 := by
      simpa [FDist.map_apply] using hbase
    exact le_antisymm (by simpa [hbaseProb] using hle) (zero_le)
  have hcond := FDist.cond_map_apply_event μ E hE f b
  rw [hsub] at hcond
  simp at hcond
  have hcondMap : ((μ.cond E hE).map f).p b = 0 := by
    simpa [FDist.map_apply] using hcond
  exact hb hcondMap

/-- Conditioning on a positive event cannot create new point support. -/
theorem _root_.Probability.FDist.point_ne_zero_of_cond_ne_zero_general
    {α : Type*} [Fintype α]
    (μ : FDist α) (E : α → Prop) [DecidablePred E]
    (hE : μ.probNNReal E ≠ 0) (a : α)
    (ha : (μ.cond E hE).p a ≠ 0) :
    μ.p a ≠ 0 := by
  classical
  by_cases hEa : E a
  · intro hzero
    have hcond : (μ.cond E hE).p a = 0 := by
      rw [FDist.cond_apply_of_mem μ E hE hEa]
      simp [hzero]
    exact ha hcond
  · have hcond : (μ.cond E hE).p a = 0 := by
      rw [FDist.cond_apply_of_not_mem μ E hE hEa]
    exact False.elim (ha hcond)

end

section
open Probability Games.Game

universe uX uY uA uB uC

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB} {C : Type uC}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq C]

local instance _root_.Games.Game.generalRaoCoarseSupportSourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

/-- Conditioning Rao's source on winning the selected coordinates cannot introduce a new coarse
target-question value: any value of `Coarse` at the target question with positive conditioned mass
has positive mass under `G.q.map Coarse`. -/
theorem _root_.Games.Game.generalRaoConditionedSource_coarseTarget_support_le_q
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (Coarse : X × Y → C) (c : C)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0)
    (hc : (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => Coarse (rv.1 i))).p c ≠ 0) :
    (G.q.map Coarse).p c ≠ 0 := by
  classical
  let μQ : FDist (Fin n → X × Y) := G.conditionedQuestionsOnWins n σ S hS
  have hsource :
      ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
          (fun rv : (Fin n → X × Y) × (Fin n → Bool) => Coarse (rv.1 i)) =
        μQ.map fun q => Coarse (q i) := by
    rw [G.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask n σ S hS hW]
    exact
      FDist.prod_map_fst_fn
        (G.conditionedQuestionsOnWins n σ S hS)
        (FDist.iid generalRaoFairBool n)
        (fun q => Coarse (q i))
  have hcQ : (μQ.map fun q => Coarse (q i)).p c ≠ 0 := by
    simpa [hsource] using hc
  have hcCond :
      (((FDist.iid G.q n).cond (fun q => G.rawWinsOn n σ S q) hS).map
        (fun q => Coarse (q i))).p c ≠ 0 := by
    simpa [μQ, conditionedQuestionsOnWins] using hcQ
  have hbase :
      ((FDist.iid G.q n).map (fun q => Coarse (q i))).p c ≠ 0 :=
    FDist.map_ne_zero_of_cond_map_ne_zero_general
      (FDist.iid G.q n)
      (fun q => G.rawWinsOn n σ S q)
      hS
      (fun q => Coarse (q i))
      c
      hcCond
  have hmap :
      (FDist.iid G.q n).map (fun q => Coarse (q i)) =
        G.q.map Coarse := by
    calc
      (FDist.iid G.q n).map (fun q => Coarse (q i)) =
          ((FDist.iid G.q n).map fun q => q i).map Coarse := by
            rw [FDist.map_map]
      _ = G.q.map Coarse := by
            rw [FDist.iid_map_coord]
  simpa [hmap] using hbase

end

end

end Games.Rao
