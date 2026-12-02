import Probability.FDist.Pi.Update
import Games.Rao.General.Variables.SourceProduct

/-!
# The target mask bit in arbitrary-game Rao variables

Winning the selected coordinates depends only on the repeated question vector, so after
conditioning Rao's source on this event the fair coin mask remains independent of the questions.
In particular the mask bit `V_i` at the target coordinate, which `GeneralRaoR` records, is still a
fair coin, independent of the target question `(X_i, Y_i)`, and conditioning on it does not change
the law of `(X_i, Y_i)`. The file also proves the general facts about conditioning product
distributions that these statements use.
-/

namespace Games.Rao

noncomputable section

section
open Probability

variable {α β γ : Type*}
variable [Fintype α] [Fintype β] [Fintype γ]

/-- Pushing an independent product through a function of the second coordinate gives the
pushforward of the second marginal. -/
theorem _root_.Probability.FDist.prod_map_snd_fn (μ : FDist α) (ν : FDist β) (g : β → γ) :
    (μ.prod ν).map (fun z => g z.2) = ν.map g := by
  classical
  apply FDist.ext
  intro c
  rw [FDist.map_apply, FDist.map_apply]
  have hprod :
      (μ.prod ν).probNNReal (fun z : α × β => (fun _ : α => True) z.1 ∧ g z.2 = c) =
        μ.probNNReal (fun _ : α => True) * ν.probNNReal (fun b => g b = c) :=
    FDist.probNNReal_prod_event μ ν (fun _ : α => True) (fun b => g b = c)
  calc
    (μ.prod ν).probNNReal (fun z : α × β => g z.2 = c) =
      (μ.prod ν).probNNReal (fun z : α × β => (fun _ : α => True) z.1 ∧ g z.2 = c) := by
        apply FDist.probNNReal_congr
        intro z
        simp
    _ = μ.probNNReal (fun _ : α => True) * ν.probNNReal (fun b => g b = c) := hprod
    _ = ν.probNNReal (fun b => g b = c) := by
        simp

/-- Conditioning a pushed-forward pair law on a second-coordinate event agrees with conditioning
the original law on the event preimage before projecting the first coordinate. -/
theorem _root_.Probability.FDist.cond_map_pair_snd_event_map_fst_via_preimage
    {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (μ : FDist Ω) (f : Ω → α) (g : Ω → β) (b : β)
    (hgb : μ.probNNReal (fun ω => g ω = b) ≠ 0) :
    ((μ.cond (fun ω => g ω = b) hgb).map f) =
      (((μ.map fun ω => (f ω, g ω)).cond (fun z : α × β => z.2 = b)
        (by
          rw [FDist.probNNReal_map_preimage]
          exact hgb)).map Prod.fst) := by
  classical
  apply FDist.ext
  intro a
  rw [FDist.map_apply, FDist.map_apply]
  rw [FDist.cond_probNNReal_eq, FDist.cond_probNNReal_eq]
  rw [FDist.probNNReal_map_preimage, FDist.probNNReal_map_preimage]

/-- Conditioning an independent product on a positive event in the second coordinate does not
change any statistic of the first coordinate. -/
theorem _root_.Probability.FDist.prod_cond_snd_event_map_fst_fn_general
    (μ : FDist α) (ν : FDist β)
    (E : β → Prop) [DecidablePred E]
    (hE : ν.probNNReal E ≠ 0)
    (f : α → γ) :
    (((μ.prod ν).cond (fun z : α × β => E z.2)
        (by
          rw [FDist.probNNReal_prod_snd_event]
          exact hE)).map (fun z => f z.1)) =
      μ.map f := by
  classical
  have htrue : μ.probNNReal (fun _ => True) ≠ 0 := by
    simp
  have hcond :
      (μ.prod ν).cond (fun z : α × β => E z.2)
        (by
          rw [FDist.probNNReal_prod_snd_event]
          exact hE) =
        (μ.prod ν).cond (fun z : α × β => (fun _ : α => True) z.1 ∧ E z.2)
          (by
            rw [FDist.probNNReal_prod_event
              (μ := μ) (ν := ν) (E := fun _ : α => True) (F := E)]
            exact mul_ne_zero htrue hE) := by
    exact
      FDist.cond_congr (μ.prod ν)
        (fun z : α × β => by simp)
        (by
          rw [FDist.probNNReal_prod_snd_event]
          exact hE)
        (by
          rw [FDist.probNNReal_prod_event
            (μ := μ) (ν := ν) (E := fun _ : α => True) (F := E)]
          exact mul_ne_zero htrue hE)
  calc
    (((μ.prod ν).cond (fun z : α × β => E z.2)
        (by
          rw [FDist.probNNReal_prod_snd_event]
          exact hE)).map (fun z => f z.1)) =
      (((μ.prod ν).cond (fun z : α × β => (fun _ : α => True) z.1 ∧ E z.2)
        (by
          rw [FDist.probNNReal_prod_event
            (μ := μ) (ν := ν) (E := fun _ : α => True) (F := E)]
          exact mul_ne_zero htrue hE)).map (fun z => f z.1)) := by
        rw [hcond]
    _ =
      (((μ.cond (fun _ => True) htrue).prod (ν.cond E hE)).map
        (fun z => f z.1)) := by
        rw [FDist.cond_prod_event
          (μ := μ) (ν := ν) (E := fun _ : α => True) (F := E) htrue hE]
    _ =
      (μ.cond (fun _ => True) htrue).map f := by
        rw [FDist.prod_map_fst_fn]
    _ = μ.map f := by
        rw [FDist.cond_true]

/-- If the pushed-forward pair law factors as an independent product, then conditioning on the
second coordinate does not change the first-coordinate marginal. -/
theorem _root_.Probability.FDist.cond_map_pair_snd_event_map_fst_of_eq_prod_general
    {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (μ : FDist Ω) (ν : FDist α) (ξ : FDist β)
    (f : Ω → α) (g : Ω → β) (b : β)
    (hpair : μ.map (fun ω => (f ω, g ω)) = ν.prod ξ)
    (hgb : μ.probNNReal (fun ω => g ω = b) ≠ 0)
    (hξb : ξ.probNNReal (fun y => y = b) ≠ 0) :
    ((μ.cond (fun ω => g ω = b) hgb).map f) = ν := by
  classical
  calc
    ((μ.cond (fun ω => g ω = b) hgb).map f) =
        (((μ.map fun ω => (f ω, g ω)).cond (fun z : α × β => z.2 = b)
          (by
            rw [FDist.probNNReal_map_preimage]
            exact hgb)).map Prod.fst) := by
          exact FDist.cond_map_pair_snd_event_map_fst_via_preimage μ f g b hgb
    _ =
        (((ν.prod ξ).cond (fun z : α × β => z.2 = b)
          (by
            rw [FDist.probNNReal_prod_snd_event (μ := ν) (ν := ξ)
              (F := fun y => y = b)]
            exact hξb)).map Prod.fst) := by
          congr 1
          apply FDist.ext
          intro z
          by_cases hz : z.2 = b
          · simp [FDist.cond_apply_of_mem, hz, hpair]
          · simp [FDist.cond_apply_of_not_mem, hz]
    _ = ν := by
          simpa using
            (FDist.prod_cond_snd_event_map_fst_fn_general ν ξ
              (fun y => y = b) hξb id)

end

section
open Games.Game Probability

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]

local instance _root_.Games.Game.generalRaoTargetMaskSourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

omit [DecidableEq X] [DecidableEq Y] in
/-- The mask bit at `i` recorded in the `R_{-i}` component of a Rao sample is the source's mask
bit `V_i`. -/
theorem _root_.Games.Game.generalRaoARMinusOfSample_targetMask
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (q : Fin n → X × Y) (v : Fin n → Bool) :
    (generalRaoARMinusOfSample (G.generalRaoSample n σ S i q v)).2.mask i = v i := by
  simp [generalRaoARMinusOfSample, generalRaoSample, generalRaoR]

omit [DecidableEq X] [DecidableEq Y] in
/-- Under Rao's source conditioned on winning `S`, the target mask bit `V_i` recorded in
`R_{-i}` is a fair coin. -/
theorem _root_.Games.Game.generalRaoConditionedSource_arMinusTargetMask_marginal
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
        (fun rv =>
          (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i) =
      generalRaoFairBool := by
  classical
  rw [G.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask n σ S hS hW]
  have hfun :
      (fun rv : (Fin n → X × Y) × (Fin n → Bool) =>
          (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i) =
        fun rv => rv.2 i := by
    funext rv
    exact G.generalRaoARMinusOfSample_targetMask n σ S i rv.1 rv.2
  rw [hfun]
  calc
    ((G.conditionedQuestionsOnWins n σ S hS).prod
        (FDist.iid generalRaoFairBool n)).map
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.2 i) =
      (FDist.iid generalRaoFairBool n).map (fun v => v i) := by
        exact
          FDist.prod_map_snd_fn
            (G.conditionedQuestionsOnWins n σ S hS)
            (FDist.iid generalRaoFairBool n)
            (fun v => v i)
    _ = generalRaoFairBool := FDist.iid_map_coord generalRaoFairBool i

omit [DecidableEq X] [DecidableEq Y] in
/-- Under Rao's source conditioned on winning `S`, the target question `(X_i, Y_i)` and the target
mask bit `V_i` are independent, with `V_i` a fair coin. -/
theorem _root_.Games.Game.generalRaoConditionedSource_targetQuestion_arMinusTargetMask_marginal
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
        (fun rv =>
          (rv.1 i,
            (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i)) =
      ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).prod generalRaoFairBool := by
  classical
  rw [G.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask n σ S hS hW]
  have hfun :
      (fun rv : (Fin n → X × Y) × (Fin n → Bool) =>
          (rv.1 i,
            (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i)) =
        fun rv => (rv.1 i, rv.2 i) := by
    funext rv
    rw [G.generalRaoARMinusOfSample_targetMask n σ S i rv.1 rv.2]
  rw [hfun]
  calc
    ((G.conditionedQuestionsOnWins n σ S hS).prod
        (FDist.iid generalRaoFairBool n)).map
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => (rv.1 i, rv.2 i)) =
      ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).prod
        ((FDist.iid generalRaoFairBool n).map fun v => v i) := by
        exact
          FDist.prod_map_pair
            (G.conditionedQuestionsOnWins n σ S hS)
            (FDist.iid generalRaoFairBool n)
            (fun q => q i) (fun v => v i)
    _ =
      ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).prod
        generalRaoFairBool := by
        rw [FDist.iid_map_coord]

omit [DecidableEq X] [DecidableEq Y] in
/-- Under Rao's source conditioned on winning `S`, each value `b` of the target mask bit `V_i`
has positive probability. -/
theorem _root_.Games.Game.generalRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (b : Bool)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).probNNReal
        (fun rv =>
          (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i = b) ≠
      0 := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  change μ.probNNReal
      (fun rv =>
        (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i = b) ≠
    0
  rw [← FDist.map_apply μ
    (fun rv =>
      (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i) b]
  rw [G.generalRaoConditionedSource_arMinusTargetMask_marginal n σ S hS i hW]
  simp [generalRaoFairBool, FDist.uniform_apply]

omit [DecidableEq X] [DecidableEq Y] in
/-- Under Rao's source conditioned on winning `S`, further conditioning on `V_i = b` leaves the
law of the target question `(X_i, Y_i)` unchanged. -/
theorem _root_.Games.Game.generalRaoConditionedSource_condArMinusTargetMask_targetQuestion_marginal
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (b : Bool)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).cond
        (fun rv =>
          (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i = b)
        (G.generalRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero
          n σ S hS i b hW)).map
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 i) =
      (G.conditionedQuestionsOnWins n σ S hS).map fun q => q i := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let ν : FDist (X × Y) :=
    (G.conditionedQuestionsOnWins n σ S hS).map fun q => q i
  let f : ((Fin n → X × Y) × (Fin n → Bool)) → X × Y := fun rv => rv.1 i
  let g : ((Fin n → X × Y) × (Fin n → Bool)) → Bool :=
    fun rv => (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i
  have hpair : μ.map (fun rv => (f rv, g rv)) = ν.prod generalRaoFairBool := by
    simpa [μ, ν, f, g] using
      G.generalRaoConditionedSource_targetQuestion_arMinusTargetMask_marginal
        n σ S hS i hW
  have hbranch : μ.probNNReal (fun rv => g rv = b) ≠ 0 := by
    simpa [μ, g] using
      G.generalRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero
        n σ S hS i b hW
  have hfair : generalRaoFairBool.probNNReal (fun y => y = b) ≠ 0 := by
    unfold generalRaoFairBool FDist.probNNReal
    simp [FDist.uniform_apply]
  simpa [μ, ν, f, g] using
    FDist.cond_map_pair_snd_event_map_fst_of_eq_prod_general
      μ ν generalRaoFairBool f g b hpair hbranch hfair

end

end

end Games.Rao
