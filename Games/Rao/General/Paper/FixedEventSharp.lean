import Games.Rao.General.Paper.FixedEventProductLaw
import Games.Rao.General.Paper.ARMinusMixedBridge

/-!
# The Claim 30 estimates for the paper's variable `A R_{-i}` (general games)

This file proves the conditional-fiber estimates of Claim 30 of Anup Rao, *Parallel Repetition in
Projection Games and a Concentration Bound*, for arbitrary games and the paper's variable
`A R_{-i}`: averaged over `i ∉ S`, the conditional-fiber TV distance of `A R_{-i}` given `W_S`,
between `(X_i, Y_i)` and Alice's question `X_i` (respectively Bob's question `Y_i`), is at most
`4β`. The proof fixes the mask bit `V_i` in the Corollary 27 estimate for
`(V_i, X_i, Y_i, A, R_{-i})`, which costs a factor `2` since `V_i` is a fair bit, identifies the
resulting law with the mixed law (`Games.Rao.General.Paper.FixedEventProductLaw`), and applies
`Games.Rao.General.Paper.ARMinusMixedBridge`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability

variable {Ω α β : Type*}
variable [Fintype Ω] [Fintype α] [Fintype β]

/-- Conditioning the law of `(g ω, f ω)` on its first coordinate being `b` gives the law of `f`
under `μ` conditioned on `g = b`. -/
theorem _root_.Probability.FDist.condFst_map_pair_left_eq_cond_map_general
    [DecidableEq α] [DecidableEq β] [Nonempty α]
    (μ : FDist Ω) (g : Ω → β) (f : Ω → α) (b : β)
    (hgb : μ.probNNReal (fun ω => g ω = b) ≠ 0) :
    ((μ.map fun ω => (g ω, f ω)).condFst b) =
      ((μ.cond (fun ω => g ω = b) hgb).map f) := by
  classical
  let J : FDist (β × α) := μ.map fun ω => (g ω, f ω)
  have hJmarg : (J.map Prod.fst).p b = μ.probNNReal (fun ω => g ω = b) := by
    dsimp [J]
    rw [FDist.map_map, FDist.map_apply]
  have hJne : (J.map Prod.fst).p b ≠ 0 := by
    rw [hJmarg]
    exact hgb
  apply FDist.ext
  intro a
  rw [FDist.condFst_apply_of_marginal_ne_zero J b hJne a]
  rw [FDist.map_apply (μ := μ.cond (fun ω => g ω = b) hgb) (f := f) (b := a)]
  rw [FDist.cond_probNNReal_eq, hJmarg]
  dsimp [J]
  rw [FDist.map_apply]
  congr 1
  exact FDist.probNNReal_congr (μ := μ) (by
    intro ω
    constructor
    · intro h
      exact ⟨(Prod.ext_iff.mp h).1, (Prod.ext_iff.mp h).2⟩
    · intro h
      exact Prod.ext h.1 h.2)

end

section
open Games.Game Probability

universe uX uY uA uB uC

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB} {C : Type uC}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]
variable [Nonempty X] [Nonempty Y] [Nonempty A]

local instance _root_.Games.Game.generalRaoPaperFixedEventSharpSourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [Nonempty X] [Nonempty Y] in
local instance _root_.Games.Game.generalRaoPaperFixedEventSharpSelectedAnswersNonempty
    {n : ℕ} (S : Finset (Fin n)) : Nonempty (SelectedAnswers A S) :=
  ⟨fun _ => Classical.choice inferInstance⟩

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [Nonempty X] [Nonempty Y]
  [Nonempty A] in
local instance _root_.Games.Game.generalRaoPaperFixedEventSharpRNonempty
    (n : ℕ) : Nonempty (GeneralRaoR X Y n) :=
  ⟨{ mask := fun _ => false
     question := fun _ => none
     side := fun _ => none }⟩

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [Nonempty X] [Nonempty Y] in
local instance _root_.Games.Game.generalRaoPaperFixedEventSharpTargetNonempty
    (n : ℕ) (S : Finset (Fin n)) :
    Nonempty ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n)) :=
  ⟨(Classical.choice inferInstance, Classical.choice inferInstance,
    { mask := fun _ => false
      question := fun _ => none
      side := fun _ => none })⟩

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Each value of the fair bit `generalRaoFairBool` has probability `1/2`. -/
theorem _root_.Games.Game.generalRaoFairBool_real_p (b : Bool) :
    ((generalRaoFairBool.p b : NNReal) : ℝ) = (1 : ℝ) / 2 := by
  cases b <;> norm_num [generalRaoFairBool, FDist.uniform_apply]

omit [DecidableEq A] in
/-- Given `W_S`, conditioning the law of `(V_i, (X_i, Y_i), A R_{-i})` on `V_i = b` gives the law of
`((X_i, Y_i), A R_{-i})` given `W_S` (`A R_{-i}` being the paper's variable, which is independent
of `V_i`). -/
theorem _root_.Games.Game.generalRaoConditionedSource_branchPaperARMinus_true_condFst_eq
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (b : Bool)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
      (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
    let P : FDist (Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n))) :=
      μ.map fun rv =>
        ((generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i,
          (rv.1 i,
            generalRaoPaperARMinusOfSample i
              (G.generalRaoSample n σ S i rv.1 rv.2)))
    P.condFst b =
      μ.map fun rv =>
        (rv.1 i,
          generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)) := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Branch : ((Fin n → X × Y) × (Fin n → Bool)) → Bool :=
    fun rv => (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i
  let Base : ((Fin n → X × Y) × (Fin n → Bool)) →
      (X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n) :=
    fun rv =>
      (rv.1 i,
        generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2))
  let P : FDist (Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n))) :=
    μ.map fun rv => (Branch rv, Base rv)
  have hbranch : μ.probNNReal (fun rv => Branch rv = b) ≠ 0 := by
    simpa [μ, Branch] using
      G.generalRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero
        n σ S hS i b hW
  have hpair : μ.map (fun rv => (Base rv, Branch rv)) =
      (μ.map Base).prod generalRaoFairBool := by
    simpa [μ, Base, Branch] using
      G.generalRaoConditionedSource_targetQuestion_paperARMinus_targetMask_marginal
        n σ S hS i hW
  have hfair : generalRaoFairBool.probNNReal (fun y => y = b) ≠ 0 := by
    unfold generalRaoFairBool FDist.probNNReal
    simp [FDist.uniform_apply]
  have hcond :
      ((μ.cond (fun rv => Branch rv = b) hbranch).map Base) = μ.map Base := by
    exact
      FDist.cond_map_pair_snd_event_map_fst_of_eq_prod_general
        μ (μ.map Base) generalRaoFairBool Base Branch b hpair hbranch hfair
  calc
    P.condFst b =
        ((μ.cond (fun rv => Branch rv = b) hbranch).map Base) := by
          simpa [P] using
            FDist.condFst_map_pair_left_eq_cond_map_general μ Branch Base b hbranch
    _ = μ.map Base := hcond

omit [DecidableEq A] in
/-- Corollary 27 with the mask bit fixed. Under the hypotheses of
`avgOutside_generalRaoConditionedSource_fullPublic_branchPaperARMinus_productTargetTv_le_of_density`,
for each `b`, the average over `i ∉ S` of the TV distance between the law of
`((X_i, Y_i), A R_{-i})` given `W_S` and the product law conditioned on `V_i = b` is at most `2β`.
The factor `2` is the inverse of the probability `1/2` of `V_i = b`. -/
theorem _root_.Games.Game.avgOutside_generalRaoConditionedSource_branchPaperARMinus_true_fixedBranchTv_le_two_of_density
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    {c d β : ℝ}
    (hA : AnswerAlphabetBound A c)
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense : pow2 (-d) ≤ G.rawWinsOnProb n σ S)
    (hbudget : c * (S.card : ℝ) + d ≤ β ^ 2 * (outsideCard S : ℝ))
    (b : Bool) :
    let hW :
        (G.generalRaoSource n).probNNReal
          (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
      rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
      exact hS
    let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
      (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
    let Xvar : ((Fin n → X × Y) × (Fin n → Bool)) →
        GeneralRaoFullR X Y n × SelectedAnswers A S :=
      fun rv => (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
        generalRaoSelectedAliceVar σ S rv)
    let Q : Fin n →
        FDist (Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n))) :=
      fun i =>
        (μ.map Xvar).bind fun x =>
          (((G.q.prod generalRaoFairBool).map fun qv =>
            (generalRaoFullCoordPublic S i qv, qv.1)).condFst
              (generalRaoFullCoordPublicOfPublic x.1 i)).map fun xy =>
                ((x.1.erase i).mask i,
                  (xy, generalRaoPaperARMinusOfFullPublic S i x))
    avgOutside S
      (fun i =>
        FDist.tv
          (μ.map fun rv =>
            (rv.1 i,
              generalRaoPaperARMinusOfSample i
                (G.generalRaoSample n σ S i rv.1 rv.2)))
          ((Q i).condFst b))
      ≤ 2 * β := by
  classical
  let hW :
      (G.generalRaoSource n).probNNReal
        (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
    rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
    exact hS
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Xvar : ((Fin n → X × Y) × (Fin n → Bool)) →
      GeneralRaoFullR X Y n × SelectedAnswers A S :=
    fun rv => (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
      generalRaoSelectedAliceVar σ S rv)
  let P : Fin n →
      FDist (Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n))) := fun i =>
    μ.map fun rv =>
      ((generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i,
        (rv.1 i,
          generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)))
  let Q : Fin n →
      FDist (Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n))) := fun i =>
    (μ.map Xvar).bind fun x =>
      (((G.q.prod generalRaoFairBool).map fun qv =>
        (generalRaoFullCoordPublic S i qv, qv.1)).condFst
          (generalRaoFullCoordPublicOfPublic x.1 i)).map fun xy =>
            ((x.1.erase i).mask i,
              (xy, generalRaoPaperARMinusOfFullPublic S i x))
  let trueTv : Fin n → ℝ := fun i =>
    FDist.tv
      (μ.map fun rv =>
        (rv.1 i,
          generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)))
      ((Q i).condFst b)
  let jointTv : Fin n → ℝ := fun i => FDist.tv (P i) (Q i)
  have hjoint :
      avgOutside S jointTv ≤ β := by
    simpa [μ, Xvar, P, Q, jointTv] using
      G.avgOutside_generalRaoConditionedSource_fullPublic_branchPaperARMinus_productTargetTv_le_of_density
        n σ S hout hA hβ hS hdense hbudget
  have hpoint : ∀ i : Fin n, i ∉ S → trueTv i ≤ 2 * jointTv i := by
    intro i _hi
    have htrue :
        (P i).condFst b =
          μ.map fun rv =>
            (rv.1 i,
              generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)) := by
      simpa [μ, P] using
        G.generalRaoConditionedSource_branchPaperARMinus_true_condFst_eq
          n σ S hS i b hW
    have hPbase : (P i).map Prod.fst = generalRaoFairBool := by
      calc
        (P i).map Prod.fst =
            μ.map fun rv =>
              (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i := by
          dsimp [P]
          rw [FDist.map_map]
        _ = generalRaoFairBool := by
          simpa [μ] using
            G.generalRaoConditionedSource_arMinusTargetMask_marginal
              n σ S hS i hW
    have hQbase : (Q i).map Prod.fst = generalRaoFairBool := by
      calc
        (Q i).map Prod.fst =
            (μ.map Xvar).bind fun x =>
              (((G.q.prod generalRaoFairBool).map fun qv =>
                (generalRaoFullCoordPublic S i qv, qv.1)).condFst
                  (generalRaoFullCoordPublicOfPublic x.1 i)).map fun xy =>
                    (x.1.erase i).mask i := by
          dsimp [Q]
          rw [FDist.map_bind]
          congr
          funext x
          rw [FDist.map_map]
        _ =
            (μ.map Xvar).bind fun x => FDist.pure ((x.1.erase i).mask i) := by
          congr
          funext x
          rw [FDist.map_const]
        _ = (μ.map Xvar).map fun x => (x.1.erase i).mask i := by
          rw [FDist.bind_pure_comp]
        _ =
            μ.map fun rv => ((generalRaoFullPublicVar (X := X) (Y := Y) S rv).erase i).mask i := by
          dsimp [Xvar]
          rw [FDist.map_map]
        _ =
            μ.map fun rv =>
              (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i := by
          congr
        _ = generalRaoFairBool := by
          simpa [μ] using
            G.generalRaoConditionedSource_arMinusTargetMask_marginal
              n σ S hS i hW
    have hPprob :
        ((((P i).map Prod.fst).p b : NNReal) : ℝ) = (1 : ℝ) / 2 := by
      rw [hPbase]
      exact generalRaoFairBool_real_p b
    have hQprob :
        ((((Q i).map Prod.fst).p b : NNReal) : ℝ) = (1 : ℝ) / 2 := by
      rw [hQbase]
      exact generalRaoFairBool_real_p b
    have hcond :=
      FDist.tv_condFst_eq_prob_le (P i) (Q i) b
        (by norm_num : (0 : ℝ) < (1 : ℝ) / 2) hPprob hQprob
    calc
      trueTv i = FDist.tv ((P i).condFst b) ((Q i).condFst b) := by
        simp [trueTv, htrue]
      _ ≤ ((1 : ℝ) / 2)⁻¹ * FDist.tv (P i) (Q i) := hcond
      _ = 2 * jointTv i := by
        norm_num [jointTv]
  calc
    avgOutside S trueTv ≤ avgOutside S (fun i => 2 * jointTv i) :=
      avgOutside_le_avgOutside_of_forall_le S trueTv (fun i => 2 * jointTv i) hpoint
    _ = 2 * avgOutside S jointTv := by
      rw [avgOutside_const_mul]
    _ ≤ 2 * β := by
      exact mul_le_mul_of_nonneg_left hjoint (by norm_num)

omit [DecidableEq A] in
/-- Let `Coarse` be a coarsening of the question pair and `b` a mask value, and assume the
hypotheses of the Corollary 27 estimate. If for every `i ∉ S` the product law conditioned on
`V_i = b` equals the mixed law for `Coarse` (the hypothesis `hproduct`), then the average over
`i ∉ S` of the conditional-fiber TV distance of the paper's `A R_{-i}` given `W_S`, between
`(X_i, Y_i)` and `Coarse(X_i, Y_i)`, is at most `4β`. -/
theorem _root_.Games.Game.avgOutside_generalRaoPaperARMinusCondFiberTv_le_four_of_fixedBranch_mixedProductTarget
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    (Coarse : X × Y → C)
    (b : Bool)
    {c d β : ℝ}
    (hA : AnswerAlphabetBound A c)
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense : pow2 (-d) ≤ G.rawWinsOnProb n σ S)
    (hbudget : c * (S.card : ℝ) + d ≤ β ^ 2 * (outsideCard S : ℝ))
    (hproduct :
      let hW :
          (G.generalRaoSource n).probNNReal
            (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
        rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
        exact hS
      let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
        (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
      let Xvar : ((Fin n → X × Y) × (Fin n → Bool)) →
          GeneralRaoFullR X Y n × SelectedAnswers A S :=
        fun rv => (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
          generalRaoSelectedAliceVar σ S rv)
      let Q : Fin n →
          FDist (Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n))) :=
        fun i =>
          (μ.map Xvar).bind fun x =>
            (((G.q.prod generalRaoFairBool).map fun qv =>
              (generalRaoFullCoordPublic S i qv, qv.1)).condFst
                (generalRaoFullCoordPublicOfPublic x.1 i)).map fun xy =>
                  ((x.1.erase i).mask i,
                    (xy, generalRaoPaperARMinusOfFullPublic S i x))
      ∀ i : Fin n, i ∉ S →
        (Q i).condFst b =
          (((μ.map fun rv => Coarse (rv.1 i)).bind fun z =>
            FDist.condLawGiven G.q Coarse id z).bind fun xy =>
              (FDist.condLawGivenCoarse μ (fun rv => rv.1 i) Coarse
                (fun rv =>
                  generalRaoPaperARMinusOfSample i
                    (G.generalRaoSample n σ S i rv.1 rv.2)) (Coarse xy)).map
                  fun ζ => (xy, ζ))) :
    let hW :
        (G.generalRaoSource n).probNNReal
          (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
      rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
      exact hS
    let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
      (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
    avgOutside S
      (fun i =>
        FDist.condFiberTv μ (fun rv => rv.1 i) Coarse
          (fun rv =>
            generalRaoPaperARMinusOfSample i
              (G.generalRaoSample n σ S i rv.1 rv.2)))
      ≤ 4 * β := by
  classical
  let hW :
      (G.generalRaoSource n).probNNReal
        (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
    rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
    exact hS
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Xvar : ((Fin n → X × Y) × (Fin n → Bool)) →
      GeneralRaoFullR X Y n × SelectedAnswers A S :=
    fun rv => (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
      generalRaoSelectedAliceVar σ S rv)
  let Q : Fin n →
      FDist (Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n))) := fun i =>
    (μ.map Xvar).bind fun x =>
      (((G.q.prod generalRaoFairBool).map fun qv =>
        (generalRaoFullCoordPublic S i qv, qv.1)).condFst
          (generalRaoFullCoordPublicOfPublic x.1 i)).map fun xy =>
            ((x.1.erase i).mask i,
              (xy, generalRaoPaperARMinusOfFullPublic S i x))
  let trueTv : Fin n → ℝ := fun i =>
    FDist.tv
      (μ.map fun rv =>
        (rv.1 i,
          generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)))
      ((Q i).condFst b)
  let mixedTv : Fin n → ℝ := fun i =>
    FDist.tv
      (μ.map fun rv =>
        (rv.1 i,
          generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)))
      ((((μ.map fun rv => Coarse (rv.1 i)).bind fun z =>
        FDist.condLawGiven G.q Coarse id z).bind fun xy =>
          (FDist.condLawGivenCoarse μ (fun rv => rv.1 i) Coarse
            (fun rv =>
              generalRaoPaperARMinusOfSample i
                (G.generalRaoSample n σ S i rv.1 rv.2)) (Coarse xy)).map fun ζ =>
              (xy, ζ)))
  have hfixed :
      avgOutside S trueTv ≤ 2 * β := by
    simpa [μ, Xvar, Q, trueTv] using
      G.avgOutside_generalRaoConditionedSource_branchPaperARMinus_true_fixedBranchTv_le_two_of_density
        n σ S hout hA hβ hS hdense hbudget b
  have hmixed :
      avgOutside S mixedTv ≤ 2 * β := by
    calc
      avgOutside S mixedTv ≤ avgOutside S trueTv := by
        apply avgOutside_le_avgOutside_of_forall_le
        intro i hi
        have hprod : (Q i).condFst b =
            (((μ.map fun rv => Coarse (rv.1 i)).bind fun z =>
              FDist.condLawGiven G.q Coarse id z).bind fun xy =>
                (FDist.condLawGivenCoarse μ (fun rv => rv.1 i) Coarse
                  (fun rv =>
                    generalRaoPaperARMinusOfSample i
                      (G.generalRaoSample n σ S i rv.1 rv.2)) (Coarse xy)).map
                    fun ζ => (xy, ζ)) := by
          simpa [μ, Xvar, Q] using hproduct i hi
        simp [mixedTv, trueTv, hprod]
      _ ≤ 2 * β := hfixed
  have hc_nonneg : 0 ≤ c := by
    classical
    have hcard_pos_nat : 0 < Fintype.card A :=
      Fintype.card_pos_iff.mpr ⟨Classical.choice inferInstance⟩
    have hcard_one_nat : 1 ≤ Fintype.card A :=
      Nat.succ_le_of_lt hcard_pos_nat
    have hcard_one : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by
      exact_mod_cast hcard_one_nat
    have hone_pow : (1 : ℝ) ≤ pow2 c := le_trans hcard_one hA
    have hlog := log2_le_log2 (by norm_num : (0 : ℝ) < 1) hone_pow
    simpa using hlog
  have hdense_claim29 :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S := by
    have hsupport_nonneg : 0 ≤ c * (S.card : ℝ) :=
      mul_nonneg hc_nonneg (Nat.cast_nonneg _)
    have hle_exp : -(β ^ 2) * (outsideCard S : ℝ) ≤ -d := by
      nlinarith
    exact le_trans (pow2_le_pow2 hle_exp) hdense
  have hbridge :
      avgOutside S
        (fun i =>
          FDist.condFiberTv μ (fun rv => rv.1 i) Coarse
            (fun rv =>
              generalRaoPaperARMinusOfSample i
                (G.generalRaoSample n σ S i rv.1 rv.2))) ≤
        2 * β + 2 * β := by
    simpa [μ, mixedTv] using
      G.avgOutside_generalRaoPaperARMinusCondFiberTv_le_of_mixedProductTarget
        n σ S Coarse (β := β) (δ := 2 * β) hβ hS hdense_claim29 hmixed
  calc
    avgOutside S
        (fun i =>
          FDist.condFiberTv μ (fun rv => rv.1 i) Coarse
            (fun rv =>
              generalRaoPaperARMinusOfSample i
                (G.generalRaoSample n σ S i rv.1 rv.2))) ≤
      2 * β + 2 * β := hbridge
    _ = 4 * β := by
      ring

omit [DecidableEq A] in
/-- Claim 30 for Alice's question. Assume `S` is not everything, Alice's answer alphabet has at
most `2^c` elements, `0 ≤ β`, `2^{-d} ≤ Pr[W_S]` and `c·|S| + d ≤ β²(n - |S|)`. Then the average
over `i ∉ S` of the conditional-fiber TV distance of the paper's `A R_{-i}` given `W_S`, between
`(X_i, Y_i)` and `X_i`, is at most `4β`. -/
theorem _root_.Games.Game.avgOutside_generalRaoPaperARMinusCondFiberTv_left_le_four_of_density
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    {c d β : ℝ}
    (hA : AnswerAlphabetBound A c)
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense : pow2 (-d) ≤ G.rawWinsOnProb n σ S)
    (hbudget : c * (S.card : ℝ) + d ≤ β ^ 2 * (outsideCard S : ℝ)) :
    let hW :
        (G.generalRaoSource n).probNNReal
          (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
      rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
      exact hS
    let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
      (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
    avgOutside S
      (fun i =>
        FDist.condFiberTv μ (fun rv => rv.1 i) Prod.fst
          (fun rv =>
            generalRaoPaperARMinusOfSample i
              (G.generalRaoSample n σ S i rv.1 rv.2)))
      ≤ 4 * β := by
  classical
  let hW :
      (G.generalRaoSource n).probNNReal
        (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
    rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
    exact hS
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Xvar : ((Fin n → X × Y) × (Fin n → Bool)) →
      GeneralRaoFullR X Y n × SelectedAnswers A S :=
    fun rv => (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
      generalRaoSelectedAliceVar σ S rv)
  let Q : Fin n →
      FDist (Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n))) := fun i =>
    (μ.map Xvar).bind fun x =>
      (((G.q.prod generalRaoFairBool).map fun qv =>
        (generalRaoFullCoordPublic S i qv, qv.1)).condFst
          (generalRaoFullCoordPublicOfPublic x.1 i)).map fun xy =>
            ((x.1.erase i).mask i,
              (xy, generalRaoPaperARMinusOfFullPublic S i x))
  have hproduct :
      ∀ i : Fin n, i ∉ S →
        (Q i).condFst true =
          (((μ.map fun rv => (rv.1 i).1).bind fun x =>
            FDist.condLawGiven G.q Prod.fst id x).bind fun xy =>
              (FDist.condLawGivenCoarse μ (fun rv => rv.1 i) Prod.fst
                (fun rv =>
                  generalRaoPaperARMinusOfSample i
                    (G.generalRaoSample n σ S i rv.1 rv.2)) xy.1).map fun ζ =>
                  (xy, ζ)) := by
    intro i hi
    simpa [μ, Xvar, Q] using
      G.generalRaoConditionedSource_branchPaperARMinus_productTarget_condFst_eq_mixedProductTarget_left
        n σ S hS i hi hW
  simpa [μ] using
    G.avgOutside_generalRaoPaperARMinusCondFiberTv_le_four_of_fixedBranch_mixedProductTarget
      n σ S hout Prod.fst true hA hβ hS hdense hbudget hproduct

omit [DecidableEq A] in
/-- Claim 30 for Bob's question: under the hypotheses of
`avgOutside_generalRaoPaperARMinusCondFiberTv_left_le_four_of_density`, the average over `i ∉ S`
of the conditional-fiber TV distance of the paper's `A R_{-i}` given `W_S`, between `(X_i, Y_i)` and
`Y_i`, is at most `4β`. -/
theorem _root_.Games.Game.avgOutside_generalRaoPaperARMinusCondFiberTv_right_le_four_of_density
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    {c d β : ℝ}
    (hA : AnswerAlphabetBound A c)
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense : pow2 (-d) ≤ G.rawWinsOnProb n σ S)
    (hbudget : c * (S.card : ℝ) + d ≤ β ^ 2 * (outsideCard S : ℝ)) :
    let hW :
        (G.generalRaoSource n).probNNReal
          (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
      rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
      exact hS
    let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
      (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
    avgOutside S
      (fun i =>
        FDist.condFiberTv μ (fun rv => rv.1 i) Prod.snd
          (fun rv =>
            generalRaoPaperARMinusOfSample i
              (G.generalRaoSample n σ S i rv.1 rv.2)))
      ≤ 4 * β := by
  classical
  let hW :
      (G.generalRaoSource n).probNNReal
        (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
    rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
    exact hS
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Xvar : ((Fin n → X × Y) × (Fin n → Bool)) →
      GeneralRaoFullR X Y n × SelectedAnswers A S :=
    fun rv => (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
      generalRaoSelectedAliceVar σ S rv)
  let Q : Fin n →
      FDist (Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n))) := fun i =>
    (μ.map Xvar).bind fun x =>
      (((G.q.prod generalRaoFairBool).map fun qv =>
        (generalRaoFullCoordPublic S i qv, qv.1)).condFst
          (generalRaoFullCoordPublicOfPublic x.1 i)).map fun xy =>
            ((x.1.erase i).mask i,
              (xy, generalRaoPaperARMinusOfFullPublic S i x))
  have hproduct :
      ∀ i : Fin n, i ∉ S →
        (Q i).condFst false =
          (((μ.map fun rv => (rv.1 i).2).bind fun y =>
            FDist.condLawGiven G.q Prod.snd id y).bind fun xy =>
              (FDist.condLawGivenCoarse μ (fun rv => rv.1 i) Prod.snd
                (fun rv =>
                  generalRaoPaperARMinusOfSample i
                    (G.generalRaoSample n σ S i rv.1 rv.2)) xy.2).map fun ζ =>
                  (xy, ζ)) := by
    intro i hi
    simpa [μ, Xvar, Q] using
      G.generalRaoConditionedSource_branchPaperARMinus_productTarget_condFst_eq_mixedProductTarget_right
        n σ S hS i hi hW
  simpa [μ] using
    G.avgOutside_generalRaoPaperARMinusCondFiberTv_le_four_of_fixedBranch_mixedProductTarget
      n σ S hout Prod.snd false hA hβ hS hdense hbudget hproduct

end

end

end Games.Rao
