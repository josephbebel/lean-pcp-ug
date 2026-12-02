import Probability.FDist.TotalVariation.DataProcessingFiber
import Games.Rao.General.Paper.FixedEventSharp
import Games.Rao.General.Paper.Density

/-!
# Lemma 15 for general games, via the paper's variable `A R_{-i}`

Claim 30 of Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*, is
stated for the paper's variable `(A, R_{-i})`, which does not contain the coordinate-`i` mask bit
`V_i`. The general-game completion theorems use the encoding built from `GeneralRaoR`, which keeps
that bit. Given `W_S` and the coordinate-`i` question data, `V_i` is a fair bit independent of the
paper's `(A, R_{-i})`, so adding it back does not increase the conditional-fiber TV distance
(`generalRaoARMinusCondFiberTv_le_paperARMinusCondFiberTv`). With the Claim 30 estimates for the
paper's variable this proves Lemma 15 for arbitrary games
(`avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_paperFixedEvent_density`).
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability

variable {Ω C B V : Type*}
variable [Fintype Ω] [Fintype C] [Fintype B] [Fintype V]

omit [Fintype Ω] [Fintype C] [Fintype B] [Fintype V] in
/-- If the law of `((C, B), V)` is the law of `(C, B)` times an independent `ξ`, then for every `c`
of positive probability the conditional law of `(B, V)` given `C = c` is the conditional law of `B`
given `C = c` times `ξ`. -/
theorem _root_.Probability.FDist.condLawGiven_pair_prod_of_joint_prod_general
    [Fintype Ω] [Fintype C] [Fintype B] [Fintype V]
    [DecidableEq C] [DecidableEq B] [DecidableEq V]
    [Nonempty B] [Nonempty V]
    (μ : FDist Ω) (Cvar : Ω → C) (Bvar : Ω → B) (Vvar : Ω → V)
    (ξ : FDist V)
    (hjoint :
      μ.map (fun ω => ((Cvar ω, Bvar ω), Vvar ω)) =
        (μ.map fun ω => (Cvar ω, Bvar ω)).prod ξ)
    (c : C)
    (hc : (μ.map Cvar).p c ≠ 0) :
    FDist.condLawGiven μ Cvar (fun ω => (Bvar ω, Vvar ω)) c =
      (FDist.condLawGiven μ Cvar Bvar c).prod ξ := by
  classical
  let Jfull : FDist (C × (B × V)) :=
    μ.map fun ω => (Cvar ω, (Bvar ω, Vvar ω))
  let Jassoc : FDist ((C × B) × V) :=
    μ.map fun ω => ((Cvar ω, Bvar ω), Vvar ω)
  let Jbase : FDist (C × B) :=
    μ.map fun ω => (Cvar ω, Bvar ω)
  have hfull_marg : Jfull.map Prod.fst = μ.map Cvar := by
    dsimp [Jfull]
    rw [FDist.map_map]
  have hbase_marg : Jbase.map Prod.fst = μ.map Cvar := by
    dsimp [Jbase]
    rw [FDist.map_map]
  apply FDist.ext
  intro z
  rcases z with ⟨b, v⟩
  unfold FDist.condLawGiven
  change (Jfull.condFst c).p (b, v) = ((Jbase.condFst c).prod ξ).p (b, v)
  rw [FDist.condFst_apply_of_marginal_ne_zero Jfull c (by
    rw [hfull_marg]
    exact hc) (b, v)]
  rw [FDist.prod_apply]
  rw [FDist.condFst_apply_of_marginal_ne_zero Jbase c (by
    rw [hbase_marg]
    exact hc) b]
  rw [hfull_marg, hbase_marg]
  have hassoc_point : Jfull.p (c, (b, v)) = Jassoc.p ((c, b), v) := by
    dsimp [Jfull, Jassoc]
    rw [FDist.map_apply, FDist.map_apply]
    apply FDist.probNNReal_congr
    intro ω
    simp [Prod.ext_iff, and_assoc]
  have hprod_point : Jassoc.p ((c, b), v) = Jbase.p (c, b) * ξ.p v := by
    have h := congrArg (fun ρ : FDist ((C × B) × V) => ρ.p ((c, b), v)) hjoint
    simpa [Jassoc, Jbase, FDist.prod_apply] using h
  rw [hassoc_point, hprod_point]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

end

section
open Games.Game Probability

universe uX uY uA uB uC

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB} {C : Type uC}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq C]
variable [Nonempty X] [Nonempty Y] [Nonempty A]

local instance _root_.Games.Game.generalRaoBranchPaperSourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq C]
  [Nonempty X] [Nonempty Y] in
local instance _root_.Games.Game.generalRaoBranchPaperSelectedAnswersNonempty
    {n : ℕ} (S : Finset (Fin n)) : Nonempty (SelectedAnswers A S) :=
  ⟨fun _ => Classical.choice inferInstance⟩

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq C]
  [Nonempty X] [Nonempty Y] [Nonempty A] in
local instance _root_.Games.Game.generalRaoBranchPaperRNonempty
    (n : ℕ) : Nonempty (GeneralRaoR X Y n) :=
  ⟨{ mask := fun _ => false
     question := fun _ => none
     side := fun _ => none }⟩

section

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq C]
  [Nonempty X] [Nonempty Y] [Nonempty A] in
/-- `r` with its coordinate-`i` mask bit set to `b`. -/
def _root_.Games.Game.GeneralRaoR.restoreTargetMask
    {n : ℕ} (r : GeneralRaoR X Y n) (i : Fin n) (b : Bool) :
    GeneralRaoR X Y n where
  mask := fun j => if j = i then b else r.mask j
  question := r.question
  side := r.side

end

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq C]
  [Nonempty X] [Nonempty Y] [Nonempty A] in
/-- The mask-retaining `A R_{-i}` recovered from the paper's `(A, R_{-i})` and the mask bit `V_i`. -/
def _root_.Games.Game.generalRaoARMinusOfBranchPaper
    {n : ℕ} {S : Finset (Fin n)} (i : Fin n)
    (z : (SelectedAnswers A S × GeneralRaoR X Y n) × Bool) :
    SelectedAnswers A S × GeneralRaoR X Y n :=
  (z.1.1, z.1.2.restoreTargetMask i z.2)

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq C]
  [Nonempty X] [Nonempty Y] [Nonempty A] in
/-- The paper's `(A, R_{-i})` of an auxiliary sample, paired with its mask bit `V_i`. -/
def _root_.Games.Game.generalRaoBranchPaperARMinusOfSample
    {n : ℕ} {S : Finset (Fin n)} (i : Fin n)
    (ω : GeneralRaoSample X Y A n S) :
    (SelectedAnswers A S × GeneralRaoR X Y n) × Bool :=
  (generalRaoPaperARMinusOfSample i ω, (generalRaoARMinusOfSample ω).2.mask i)

omit [Fintype X] [Fintype Y] [Fintype A] [DecidableEq X] [DecidableEq Y]
  [DecidableEq A] [DecidableEq C] [Nonempty X] [Nonempty Y] [Nonempty A] in
/-- `generalRaoARMinusOfBranchPaper` inverts `generalRaoBranchPaperARMinusOfSample`: it recovers
the mask-retaining `A R_{-i}` of the sample. -/
theorem _root_.Games.Game.generalRaoARMinusOfBranchPaper_branchPaperARMinusOfSample
    {n : ℕ} {S : Finset (Fin n)} (i : Fin n)
    (ω : GeneralRaoSample X Y A n S) :
    generalRaoARMinusOfBranchPaper (X := X) (Y := Y) (A := A) i
        (generalRaoBranchPaperARMinusOfSample i ω) =
      generalRaoARMinusOfSample ω := by
  classical
  apply Prod.ext
  · simp [generalRaoARMinusOfBranchPaper, generalRaoBranchPaperARMinusOfSample,
      generalRaoPaperARMinusOfSample, generalRaoARMinusOfSample]
  · apply generalRaoR_ext_apply
    · intro j
      by_cases hji : j = i
      · subst j
        simp [generalRaoARMinusOfBranchPaper, generalRaoBranchPaperARMinusOfSample,
          generalRaoPaperARMinusOfSample, generalRaoARMinusOfSample,
          GeneralRaoR.restoreTargetMask]
      · simp [generalRaoARMinusOfBranchPaper, generalRaoBranchPaperARMinusOfSample,
          generalRaoPaperARMinusOfSample, generalRaoARMinusOfSample,
          GeneralRaoR.restoreTargetMask, GeneralRaoR.dropTargetMask, hji]
    · intro j
      simp [generalRaoARMinusOfBranchPaper, generalRaoBranchPaperARMinusOfSample,
        generalRaoPaperARMinusOfSample, generalRaoARMinusOfSample,
        GeneralRaoR.restoreTargetMask, GeneralRaoR.dropTargetMask]
    · intro j
      simp [generalRaoARMinusOfBranchPaper, generalRaoBranchPaperARMinusOfSample,
        generalRaoPaperARMinusOfSample, generalRaoARMinusOfSample,
        GeneralRaoR.restoreTargetMask, GeneralRaoR.dropTargetMask]

omit [DecidableEq A] [Nonempty X] [Nonempty Y] in
/-- Given `W_S` and a coarsening `Coarse(X_i, Y_i) = c` of positive probability, the conditional law
of the pair (paper's `(A, R_{-i})`, `V_i`) is the conditional law of the paper's `(A, R_{-i})` times
a fair bit. -/
theorem _root_.Games.Game.generalRaoBranchPaperARMinus_condLawGiven_coarseTarget_eq_paper_prod
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (Coarse : X × Y → C) (c : C)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0)
    (hc : (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
        (fun rv => Coarse (rv.1 i))).p c ≠ 0) :
    FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW)
        (fun rv => Coarse (rv.1 i))
        (fun rv =>
          generalRaoBranchPaperARMinusOfSample i
            (G.generalRaoSample n σ S i rv.1 rv.2))
        c =
      (FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW)
        (fun rv => Coarse (rv.1 i))
        (fun rv =>
          generalRaoPaperARMinusOfSample i
            (G.generalRaoSample n σ S i rv.1 rv.2))
        c).prod generalRaoFairBool := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Cvar : ((Fin n → X × Y) × (Fin n → Bool)) → C :=
    fun rv => Coarse (rv.1 i)
  let Bvar : ((Fin n → X × Y) × (Fin n → Bool)) →
      SelectedAnswers A S × GeneralRaoR X Y n :=
    fun rv => generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)
  let Vvar : ((Fin n → X × Y) × (Fin n → Bool)) → Bool :=
    fun rv => (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i
  have hbranch :
      (fun rv =>
        generalRaoBranchPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)) =
        fun rv => (Bvar rv, Vvar rv) := by
    rfl
  have hjoint :
      μ.map (fun rv => ((Cvar rv, Bvar rv), Vvar rv)) =
        (μ.map fun rv => (Cvar rv, Bvar rv)).prod generalRaoFairBool := by
    simpa [μ, Cvar, Bvar, Vvar] using
      G.generalRaoConditionedSource_coarseTarget_paperARMinus_targetMask_marginal
        n σ S hS i Coarse hW
  have hc' : (μ.map Cvar).p c ≠ 0 := by
    simpa [μ, Cvar] using hc
  rw [hbranch]
  exact
    FDist.condLawGiven_pair_prod_of_joint_prod_general
      μ Cvar Bvar Vvar generalRaoFairBool hjoint c hc'

omit [DecidableEq A] [Nonempty X] [Nonempty Y] in
/-- Given `W_S`, the conditional-fiber TV distance (between `(X_i, Y_i)` and a coarsening of it) of
the mask-retaining `A R_{-i}` is at most that of the paper's `(A, R_{-i})`. -/
theorem _root_.Games.Game.generalRaoARMinusCondFiberTv_le_paperARMinusCondFiberTv
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (Coarse : X × Y → C)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
      (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
    FDist.condFiberTv μ (fun rv => rv.1 i) Coarse
        (fun rv => generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)) ≤
      FDist.condFiberTv μ (fun rv => rv.1 i) Coarse
        (fun rv =>
          generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)) := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Fine : ((Fin n → X × Y) × (Fin n → Bool)) → X × Y := fun rv => rv.1 i
  let Paper : ((Fin n → X × Y) × (Fin n → Bool)) →
      SelectedAnswers A S × GeneralRaoR X Y n :=
    fun rv => generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)
  let Branch : ((Fin n → X × Y) × (Fin n → Bool)) →
      (SelectedAnswers A S × GeneralRaoR X Y n) × Bool :=
    fun rv => generalRaoBranchPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)
  let Restore :
      (SelectedAnswers A S × GeneralRaoR X Y n) × Bool →
        SelectedAnswers A S × GeneralRaoR X Y n :=
    generalRaoARMinusOfBranchPaper (X := X) (Y := Y) (A := A) i
  let K : SelectedAnswers A S × GeneralRaoR X Y n → FDist Bool :=
    fun _ => generalRaoFairBool
  have hbranch_le :
      FDist.condFiberTv μ Fine Coarse Branch ≤
        FDist.condFiberTv μ Fine Coarse Paper := by
    have hFine :
        ∀ xy, (μ.map Fine).p xy ≠ 0 →
          FDist.condLawGiven μ Fine Branch xy =
            (FDist.condLawGiven μ Fine Paper xy).bind fun z =>
              (K z).map fun v => (z, v) := by
      intro xy hxy
      have hprod :=
        G.generalRaoBranchPaperARMinus_condLawGiven_coarseTarget_eq_paper_prod
          n σ S hS i id xy hW (by simpa [μ, Fine] using hxy)
      simpa [μ, Fine, Paper, Branch, K, FDist.prod] using hprod
    have hCoarse :
        ∀ xy, (μ.map Fine).p xy ≠ 0 →
          FDist.condLawGivenCoarse μ Fine Coarse Branch (Coarse xy) =
            (FDist.condLawGivenCoarse μ Fine Coarse Paper (Coarse xy)).bind fun z =>
              (K z).map fun v => (z, v) := by
      intro xy hxy
      have hcoarse : ((μ.map Fine).map Coarse).p (Coarse xy) ≠ 0 :=
        FDist.map_point_ne_zero_of_point_ne_zero (μ.map Fine) Coarse hxy
      have hprod :=
        G.generalRaoBranchPaperARMinus_condLawGiven_coarseTarget_eq_paper_prod
          n σ S hS i Coarse (Coarse xy) hW (by
            simpa [μ, Fine, FDist.map_map] using hcoarse)
      rw [FDist.condLawGivenCoarse_eq_condLawGiven_coarseVar]
      rw [FDist.condLawGivenCoarse_eq_condLawGiven_coarseVar]
      simpa [μ, Fine, Paper, Branch, K, FDist.prod] using hprod
    exact FDist.condFiberTv_bind_right_le μ Fine Coarse Paper Branch K hFine hCoarse
  have hrestore :
      FDist.condFiberTv μ Fine Coarse
          (fun rv => Restore (Branch rv)) ≤
        FDist.condFiberTv μ Fine Coarse Branch :=
    FDist.condFiberTv_map_le μ Fine Coarse Branch Restore
  have hmap :
      (fun rv => Restore (Branch rv)) =
        fun rv => generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2) := by
    funext rv
    exact
      generalRaoARMinusOfBranchPaper_branchPaperARMinusOfSample
        (X := X) (Y := Y) (A := A) i (G.generalRaoSample n σ S i rv.1 rv.2)
  exact le_trans (by simpa [μ, Fine, Restore, Branch, hmap] using hrestore) hbranch_le

omit [DecidableEq A] in
/-- Assume `S` is not everything, Alice's answer alphabet has at most `2^c` elements, `0 ≤ β`,
`2^{-d} ≤ Pr[W_S]` and `c·|S| + d ≤ β²(n - |S|)`. Then the average over `i ∉ S` of the
conditional-fiber TV distance of the mask-retaining `A R_{-i}`, between `(X_i, Y_i)` and Alice's
question `X_i`, is at most `4β`. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusCondFiberTv_left_le_four_of_density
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
            generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)))
      ≤ 4 * β := by
  classical
  let hW :
      (G.generalRaoSource n).probNNReal
        (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
    rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
    exact hS
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let fullTv : Fin n → ℝ := fun i =>
    FDist.condFiberTv μ (fun rv => rv.1 i) Prod.fst
      (fun rv => generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))
  let paperTv : Fin n → ℝ := fun i =>
    FDist.condFiberTv μ (fun rv => rv.1 i) Prod.fst
      (fun rv =>
        generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2))
  have hmono : avgOutside S fullTv ≤ avgOutside S paperTv :=
    avgOutside_le_avgOutside_of_forall_le S fullTv paperTv (by
      intro i _hi
      exact
        G.generalRaoARMinusCondFiberTv_le_paperARMinusCondFiberTv
          n σ S hS i Prod.fst hW)
  have hpaper : avgOutside S paperTv ≤ 4 * β := by
    simpa [μ, paperTv] using
      G.avgOutside_generalRaoPaperARMinusCondFiberTv_left_le_four_of_density
        n σ S hout hA hβ hS hdense hbudget
  exact le_trans hmono hpaper

omit [DecidableEq A] in
/-- Bob's version of `avgOutside_generalRaoARMinusCondFiberTv_left_le_four_of_density`: under the
same hypotheses, the average over `i ∉ S` of the conditional-fiber TV distance of the
mask-retaining `A R_{-i}`, between `(X_i, Y_i)` and Bob's question `Y_i`, is at most `4β`. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusCondFiberTv_right_le_four_of_density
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
            generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)))
      ≤ 4 * β := by
  classical
  let hW :
      (G.generalRaoSource n).probNNReal
        (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
    rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
    exact hS
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let fullTv : Fin n → ℝ := fun i =>
    FDist.condFiberTv μ (fun rv => rv.1 i) Prod.snd
      (fun rv => generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))
  let paperTv : Fin n → ℝ := fun i =>
    FDist.condFiberTv μ (fun rv => rv.1 i) Prod.snd
      (fun rv =>
        generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2))
  have hmono : avgOutside S fullTv ≤ avgOutside S paperTv :=
    avgOutside_le_avgOutside_of_forall_le S fullTv paperTv (by
      intro i _hi
      exact
        G.generalRaoARMinusCondFiberTv_le_paperARMinusCondFiberTv
          n σ S hS i Prod.snd hW)
  have hpaper : avgOutside S paperTv ≤ 4 * β := by
    simpa [μ, paperTv] using
      G.avgOutside_generalRaoPaperARMinusCondFiberTv_right_le_four_of_density
        n σ S hout hA hβ hS hdense hbudget
  exact le_trans hmono hpaper

omit [DecidableEq A] in
/-- Lemma 15 of the paper (main lemma for general games). Let `G.value ≤ 1 - ε`, `γ > 0`, let Alice's
answer alphabet have at most `2^c` elements, let `S` be a set of coordinates that is not everything,
and assume `2^{-γ²(n - |S|) + c·|S|} ≤ Pr[W_S]`. Then the average over `i ∉ S` of the probability
of winning coordinate `i` given winning on `S` is at most `1 - ε + 25γ`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_paperFixedEvent_density
    (G : Game X Y A B) [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    {ε γ c : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hγ : 0 < γ)
    (hA : AnswerAlphabetBound A c)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ) + c * (S.card : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun j => G.conditionedCoordinateWinProb n σ S hS j)
      ≤ 1 - ε + 25 * γ := by
  classical
  let hW :
      (G.generalRaoSource n).probNNReal
        (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
    rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
    exact hS
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let d : ℝ := γ ^ 2 * (outsideCard S : ℝ) - c * (S.card : ℝ)
  have hdense_d : pow2 (-d) ≤ G.rawWinsOnProb n σ S := by
    dsimp [d]
    convert hdense using 2
    ring
  have hbudget_d : c * (S.card : ℝ) + d ≤ γ ^ 2 * (outsideCard S : ℝ) := by
    dsimp [d]
    ring_nf
    exact le_rfl
  have hleft_mu :
      avgOutside S
        (fun j =>
          FDist.condFiberTv μ (fun rv => rv.1 j) Prod.fst
            (fun rv =>
              generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2)))
        ≤ 4 * γ := by
    simpa [μ, d] using
      G.avgOutside_generalRaoARMinusCondFiberTv_left_le_four_of_density
        n σ S hout hA (le_of_lt hγ) hS hdense_d hbudget_d
  have hright_mu :
      avgOutside S
        (fun j =>
          FDist.condFiberTv μ (fun rv => rv.1 j) Prod.snd
            (fun rv =>
              generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2)))
        ≤ 4 * γ := by
    simpa [μ, d] using
      G.avgOutside_generalRaoARMinusCondFiberTv_right_le_four_of_density
        n σ S hout hA (le_of_lt hγ) hS hdense_d hbudget_d
  have hsource :
      μ = (G.conditionedQuestionsOnWins n σ S hS).prod (FDist.iid generalRaoFairBool n) := by
    simpa [μ] using
      G.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask n σ S hS hW
  have hleftCond :
      avgOutside S
        (fun j =>
          FDist.condFiberTv
            ((G.conditionedQuestionsOnWins n σ S hS).prod
              (FDist.iid generalRaoFairBool n))
            (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 j)
            Prod.fst
            (fun rv =>
              generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2)))
        ≤ 4 * γ := by
    simpa [hsource] using hleft_mu
  have hrightCond :
      avgOutside S
        (fun j =>
          FDist.condFiberTv
            ((G.conditionedQuestionsOnWins n σ S hS).prod
              (FDist.iid generalRaoFairBool n))
            (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 j)
            Prod.snd
            (fun rv =>
              generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2)))
        ≤ 4 * γ := by
    simpa [hsource] using hright_mu
  have hbudget_endpoint : 2 * (4 * γ) + 2 * (4 * γ) + 2 * γ ≤ 24 * γ := by
    nlinarith [le_of_lt hγ]
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusCondFiber_paperDensity
      n σ S hval (le_of_lt hγ) hA hγ hS hdense hleftCond hrightCond hbudget_endpoint

end

end

end Games.Rao
