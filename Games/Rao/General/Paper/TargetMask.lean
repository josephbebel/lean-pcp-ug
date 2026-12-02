import Games.Rao.General.Paper.ARMinus
import Games.Rao.General.Variables.TargetMask

/-!
# Independence of the mask bit `V_i` from the paper's `A R_{-i}`

`GeneralRaoR` stores the coordinate-`i` mask bit `V_i`; the paper's variable `A R_{-i}` (Anup Rao,
*Parallel Repetition in Projection Games and a Concentration Bound*, Section 6.2) does not. This
file shows that under the source conditioned on `W_S`, `V_i` is a fair bit independent of the
paper's `A R_{-i}`, and remains independent when the question pair `(X_i, Y_i)`, or any function of
it, is added.
-/

namespace Games.Rao

noncomputable section

section
open Games.Game Probability

universe uX uY uA uB uC

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB} {C : Type uC}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq C]

local instance _root_.Games.Game.generalRaoPaperTargetMaskSourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq C] in
/-- The paper's `A R_{-i}` of the auxiliary sample does not change when the mask bit `v i` is set to
`false`. -/
theorem _root_.Games.Game.generalRaoPaperARMinusOfSample_eq_erasedMask
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (q : Fin n → X × Y) (v : Fin n → Bool) :
    generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i q v) =
      generalRaoPaperARMinusOfSample i
        (G.generalRaoSample n σ S i q (Function.update v i false)) := by
  classical
  apply Prod.ext
  · simp [generalRaoPaperARMinusOfSample, generalRaoSample]
  · unfold generalRaoPaperARMinusOfSample generalRaoSample GeneralRaoR.dropTargetMask generalRaoR
    rw [GeneralRaoR.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · funext j
      by_cases hji : j = i <;>
        simp [Function.update, hji]
    · funext j
      simp
    · funext j
      by_cases hji : j = i <;>
        simp [Function.update, hji]

omit [DecidableEq A] [DecidableEq C] in
/-- Given `W_S`, the joint law of the paper's `(A, R_{-i})` and the mask bit `V_i` is the law of
`(A, R_{-i})` times a fair bit. -/
theorem _root_.Games.Game.generalRaoConditionedSource_paperARMinus_targetMask_marginal
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
        (fun rv =>
          (generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2),
            (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i)) =
      (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
          (fun rv =>
            generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2))).prod
        generalRaoFairBool := by
  classical
  let μQ : FDist (Fin n → X × Y) := G.conditionedQuestionsOnWins n σ S hS
  let masks : FDist (Fin n → Bool) := FDist.iid generalRaoFairBool n
  let drop : (Fin n → Bool) → Fin n → Bool :=
    fun ms => Function.update ms i false
  let paper : (Fin n → X × Y) → (Fin n → Bool) → SelectedAnswers A S × GeneralRaoR X Y n :=
    fun q ms => generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i q ms)
  have hpaper_update :
      (fun rv : (Fin n → X × Y) × (Fin n → Bool) =>
          generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)) =
        fun rv => paper rv.1 (drop rv.2) := by
    funext rv
    dsimp [paper, drop]
    exact G.generalRaoPaperARMinusOfSample_eq_erasedMask n σ S i rv.1 rv.2
  have hjoint_fun :
      (fun rv : (Fin n → X × Y) × (Fin n → Bool) =>
          (generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2),
            (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i)) =
        fun rv => (paper rv.1 (drop rv.2), rv.2 i) := by
    funext rv
    rw [congrFun hpaper_update rv]
    rw [G.generalRaoARMinusOfSample_targetMask n σ S i rv.1 rv.2]
  have hsplit :
      (μQ.prod masks).map (fun rv => (paper rv.1 (drop rv.2), rv.2 i)) =
        ((μQ.prod (masks.map drop)).map fun rv => paper rv.1 rv.2).prod
          generalRaoFairBool := by
    simpa [masks, drop] using
      FDist.prod_iid_map_update_right_prod μQ generalRaoFairBool n i false paper
  have hpaper :
      (μQ.prod masks).map
          (fun rv : (Fin n → X × Y) × (Fin n → Bool) =>
            generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)) =
        (μQ.prod (masks.map drop)).map fun rv => paper rv.1 rv.2 := by
    calc
      (μQ.prod masks).map
          (fun rv : (Fin n → X × Y) × (Fin n → Bool) =>
            generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)) =
        (μQ.prod masks).map (fun rv => paper rv.1 (drop rv.2)) := by
          rw [hpaper_update]
      _ =
        (μQ.prod (masks.map drop)).map fun rv => paper rv.1 rv.2 :=
          FDist.prod_map_fst_right_fn μQ masks drop paper
  rw [G.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask n σ S hS hW]
  rw [hjoint_fun, hsplit, hpaper]

omit [DecidableEq A] [DecidableEq C] in
/-- Given `W_S`, the joint law of `((X_i, Y_i), (A, R_{-i}))` (paper's variable) and the mask bit
`V_i` is the law of `((X_i, Y_i), (A, R_{-i}))` times a fair bit. -/
theorem _root_.Games.Game.generalRaoConditionedSource_targetQuestion_paperARMinus_targetMask_marginal
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
        (fun rv =>
          ((rv.1 i,
            generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)),
            (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i)) =
      (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
          (fun rv =>
            (rv.1 i,
              generalRaoPaperARMinusOfSample i
                (G.generalRaoSample n σ S i rv.1 rv.2)))).prod
        generalRaoFairBool := by
  classical
  let μQ : FDist (Fin n → X × Y) := G.conditionedQuestionsOnWins n σ S hS
  let masks : FDist (Fin n → Bool) := FDist.iid generalRaoFairBool n
  let drop : (Fin n → Bool) → Fin n → Bool :=
    fun ms => Function.update ms i false
  let paper : (Fin n → X × Y) → (Fin n → Bool) → SelectedAnswers A S × GeneralRaoR X Y n :=
    fun q ms => generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i q ms)
  let base :
      (Fin n → X × Y) → (Fin n → Bool) → (X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n) :=
    fun q ms => (q i, paper q ms)
  have hpaper_update :
      (fun rv : (Fin n → X × Y) × (Fin n → Bool) =>
          generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)) =
        fun rv => paper rv.1 (drop rv.2) := by
    funext rv
    dsimp [paper, drop]
    exact G.generalRaoPaperARMinusOfSample_eq_erasedMask n σ S i rv.1 rv.2
  have hbase_update :
      (fun rv : (Fin n → X × Y) × (Fin n → Bool) =>
          (rv.1 i,
            generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2))) =
        fun rv => base rv.1 (drop rv.2) := by
    funext rv
    apply Prod.ext
    · rfl
    · exact congrFun hpaper_update rv
  have hjoint_fun :
      (fun rv : (Fin n → X × Y) × (Fin n → Bool) =>
          ((rv.1 i,
            generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)),
            (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i)) =
        fun rv => (base rv.1 (drop rv.2), rv.2 i) := by
    funext rv
    rw [congrFun hbase_update rv]
    rw [G.generalRaoARMinusOfSample_targetMask n σ S i rv.1 rv.2]
  have hsplit :
      (μQ.prod masks).map (fun rv => (base rv.1 (drop rv.2), rv.2 i)) =
        ((μQ.prod (masks.map drop)).map fun rv => base rv.1 rv.2).prod
          generalRaoFairBool := by
    simpa [masks, drop] using
      FDist.prod_iid_map_update_right_prod μQ generalRaoFairBool n i false base
  have hbase :
      (μQ.prod masks).map
          (fun rv : (Fin n → X × Y) × (Fin n → Bool) =>
            (rv.1 i,
              generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2))) =
        (μQ.prod (masks.map drop)).map fun rv => base rv.1 rv.2 := by
    calc
      (μQ.prod masks).map
          (fun rv : (Fin n → X × Y) × (Fin n → Bool) =>
            (rv.1 i,
              generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2))) =
        (μQ.prod masks).map (fun rv => base rv.1 (drop rv.2)) := by
          rw [hbase_update]
      _ =
        (μQ.prod (masks.map drop)).map fun rv => base rv.1 rv.2 :=
          FDist.prod_map_fst_right_fn μQ masks drop base
  rw [G.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask n σ S hS hW]
  rw [hjoint_fun, hsplit, hbase]

/-- For any function `φ` of the question pair, given `W_S` the joint law of
`(φ(X_i, Y_i), (A, R_{-i}))` (paper's variable) and `V_i` is the law of
`(φ(X_i, Y_i), (A, R_{-i}))` times a fair bit. -/
theorem _root_.Games.Game.generalRaoConditionedSource_coarseTarget_paperARMinus_targetMask_marginal
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (φ : X × Y → C)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
        (fun rv =>
          ((φ (rv.1 i),
            generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)),
            (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i)) =
      (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
          (fun rv =>
            (φ (rv.1 i),
              generalRaoPaperARMinusOfSample i
                (G.generalRaoSample n σ S i rv.1 rv.2)))).prod
        generalRaoFairBool := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Paper : ((Fin n → X × Y) × (Fin n → Bool)) →
      SelectedAnswers A S × GeneralRaoR X Y n :=
    fun rv => generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)
  let Branch : ((Fin n → X × Y) × (Fin n → Bool)) → Bool :=
    fun rv => (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i
  let Base : ((Fin n → X × Y) × (Fin n → Bool)) →
      (X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n) :=
    fun rv => (rv.1 i, Paper rv)
  let Full : ((Fin n → X × Y) × (Fin n → Bool)) →
      ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n)) × Bool :=
    fun rv => (Base rv, Branch rv)
  let coarsen :
      (X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n) →
        C × (SelectedAnswers A S × GeneralRaoR X Y n) :=
    fun z => (φ z.1, z.2)
  let coarsenFull :
      ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n)) × Bool →
        (C × (SelectedAnswers A S × GeneralRaoR X Y n)) × Bool :=
    fun z => (coarsen z.1, z.2)
  have htarget :
      μ.map Full = (μ.map Base).prod generalRaoFairBool := by
    simpa [μ, Paper, Branch, Base, Full] using
      G.generalRaoConditionedSource_targetQuestion_paperARMinus_targetMask_marginal
        n σ S hS i hW
  calc
    μ.map
        (fun rv =>
          ((φ (rv.1 i),
            generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)),
            (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i)) =
      (μ.map Full).map coarsenFull := by
        rw [FDist.map_map]
    _ = ((μ.map Base).prod generalRaoFairBool).map coarsenFull := by
        rw [htarget]
    _ =
      ((μ.map Base).map coarsen).prod (generalRaoFairBool.map id) := by
        exact FDist.prod_map_pair (μ.map Base) generalRaoFairBool coarsen id
    _ =
      (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
          (fun rv =>
            (φ (rv.1 i),
              generalRaoPaperARMinusOfSample i
                (G.generalRaoSample n σ S i rv.1 rv.2)))).prod
        generalRaoFairBool := by
        rw [FDist.map_id]
        rw [FDist.map_map]

end

end

end Games.Rao
