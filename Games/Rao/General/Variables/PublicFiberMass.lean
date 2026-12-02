import Games.Rao.General.SelectedAnswerFiberFull
import Games.Rao.General.Variables.SourceProduct

/-!
# Fiber masses of Rao's variable for arbitrary games

In the proof of Lemma 15 of Rao, *Parallel Repetition in Projection Games and a Concentration
Bound*, Corollary 27 is applied with the event `E = W_S` (winning the selected coordinates) and
`H = supp(R) × supp(A)`. This file defines the corresponding fiber mass
`generalRaoARMinusPublicFiberMass`: for a value `r` of `R_{-i}` and an answer tuple `a`, the
conditional probability, given `R_{-i} = r`, that Alice's selected answers are `a` and `W_S`
holds. It proves that the total mass is `Pr[W_S]`, that each fiber has at most `2^{c|S|}` answer
tuples of positive mass when Alice's answer alphabet has at most `2^c` elements, identifies the
posterior of `(R_{-i}, A)` with the law of `(R_{-i}, A)` given `W_S`, and specializes the averaged
total variation bound `avgOutside_publicFiber_kernel_tv_le_of_selectedAnswers` to this setting.
-/

namespace Games.Rao

noncomputable section

section
open Games.Game Probability

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

local instance _root_.Games.Game.generalRaoPublicFiberSourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y]
  [DecidableEq A] in
local instance _root_.Games.Game.generalRaoPublicFiberSelectedAnswersNonempty
    [Nonempty A] {n : ℕ} (S : Finset (Fin n)) : Nonempty (SelectedAnswers A S) :=
  ⟨fun _ => Classical.choice inferInstance⟩

/-- Rao's variable `R_{-i}` as a function of the question/mask source. -/
def _root_.Games.Game.generalRaoARMinusPublicVar
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → X × Y) × (Fin n → Bool)) : GeneralRaoR X Y n :=
  generalRaoR n S i rv.1 rv.2

/-- Alice's selected answer string as a source variable. -/
def _root_.Games.Game.generalRaoSelectedAliceVar
    {n : ℕ}
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (rv : (Fin n → X × Y) × (Fin n → Bool)) : SelectedAnswers A S :=
  selectedAliceAnswers σ S rv.1

/-- The fiber mass of `W_S` with respect to `(R_{-i}, A)`: for `r` and `a`, the conditional
probability, given `R_{-i} = r`, that Alice's selected answers are `a` and the selected
coordinates are won. -/
def _root_.Games.Game.generalRaoARMinusPublicFiberMass
    (G : Game X Y A B) [Nonempty A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n) :
    GeneralRaoR X Y n → SelectedAnswers A S → NNReal :=
  FDist.publicEventFiberMass
    (G.generalRaoSource n)
    (generalRaoARMinusPublicVar (X := X) (Y := Y) S i)
    (generalRaoSelectedAliceVar σ S)
    (G.generalRaoSourceWinEvent σ S)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- `(R_{-i}, A)` with its components swapped is the variable `(A, R_{-i})` of the Rao sample built
from the same source point. -/
theorem _root_.Games.Game.generalRao_public_selected_swap_eq_arMinusOfSample
    (G : Game X Y A B)
    {n : ℕ}
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → X × Y) × (Fin n → Bool)) :
    (generalRaoSelectedAliceVar σ S rv,
        generalRaoARMinusPublicVar (X := X) (Y := Y) S i rv) =
      generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2) := by
  rfl

/-- The total fiber mass, averaged over `R_{-i}`, is exactly the probability `Pr[W_S]` of winning
the selected coordinates. -/
theorem _root_.Games.Game.generalRaoARMinusPublicFiberMass_eventMassNNReal_eq_rawWinsOnProbNNReal
    (G : Game X Y A B) [Nonempty A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n) :
    FDist.publicFiberEventMassNNReal
        ((G.generalRaoSource n).map (generalRaoARMinusPublicVar (X := X) (Y := Y) S i))
        (G.generalRaoARMinusPublicFiberMass n σ S i) =
      G.rawWinsOnProbNNReal n σ S := by
  classical
  calc
    FDist.publicFiberEventMassNNReal
        ((G.generalRaoSource n).map (generalRaoARMinusPublicVar (X := X) (Y := Y) S i))
        (G.generalRaoARMinusPublicFiberMass n σ S i)
        =
      (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) := by
        simpa [generalRaoARMinusPublicFiberMass] using
          FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal
            (G.generalRaoSource n)
            (generalRaoARMinusPublicVar (X := X) (Y := Y) S i)
            (generalRaoSelectedAliceVar σ S)
            (G.generalRaoSourceWinEvent σ S)
    _ = G.rawWinsOnProbNNReal n σ S := by
        exact G.generalRaoSourceWinEvent_probNNReal n σ S

/-- Real-valued version of
`generalRaoARMinusPublicFiberMass_eventMassNNReal_eq_rawWinsOnProbNNReal`. -/
theorem _root_.Games.Game.generalRaoARMinusPublicFiberMass_eventMass_eq_rawWinsOnProb
    (G : Game X Y A B) [Nonempty A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n) :
    FDist.publicFiberEventMass
        ((G.generalRaoSource n).map (generalRaoARMinusPublicVar (X := X) (Y := Y) S i))
        (G.generalRaoARMinusPublicFiberMass n σ S i) =
      G.rawWinsOnProb n σ S := by
  unfold rawWinsOnProb
  rw [← FDist.publicFiberEventMassNNReal_coe]
  rw [G.generalRaoARMinusPublicFiberMass_eventMassNNReal_eq_rawWinsOnProbNNReal n σ S i]

/-- If Alice's answer alphabet has at most `2^c` elements, then for every value of
`R_{-i}` at most `2^{c|S|}` answer tuples have positive fiber mass. -/
theorem _root_.Games.Game.generalRaoARMinusPublicFiberMass_support_card_le_pow2_card_mul
    (G : Game X Y A B) [Nonempty A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    {c : ℝ}
    (hA : AnswerAlphabetBound A c)
    (r : GeneralRaoR X Y n) :
    (Fintype.card
      {a : SelectedAnswers A S //
        G.generalRaoARMinusPublicFiberMass n σ S i r a ≠ 0} : ℝ) ≤
      pow2 (c * (S.card : ℝ)) := by
  exact selectedAnswers_subtype_card_le_pow2_card_mul S hA _

/-- If `Pr[W_S] ≠ 0`, the total fiber mass is nonzero. -/
theorem _root_.Games.Game.generalRaoARMinusPublicFiberMass_eventMassNNReal_ne_zero
    (G : Game X Y A B) [Nonempty A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    FDist.publicFiberEventMassNNReal
        ((G.generalRaoSource n).map (generalRaoARMinusPublicVar (X := X) (Y := Y) S i))
        (G.generalRaoARMinusPublicFiberMass n σ S i) ≠ 0 := by
  rw [G.generalRaoARMinusPublicFiberMass_eventMassNNReal_eq_rawWinsOnProbNNReal n σ S i]
  exact hS

/-- The posterior of `(R_{-i}, A)` defined by the fiber masses is the law of `(R_{-i}, A)` under
the Rao source conditioned on `W_S`. -/
theorem _root_.Games.Game.generalRaoARMinusPublicFiberPosteriorFull_eq_conditionedSource_map
    (G : Game X Y A B) [Nonempty A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0)
    (hE :
      FDist.publicFiberEventMassNNReal
          ((G.generalRaoSource n).map
            (generalRaoARMinusPublicVar (X := X) (Y := Y) S i))
          (G.generalRaoARMinusPublicFiberMass n σ S i) ≠ 0) :
    FDist.publicFiberPosteriorFull
        ((G.generalRaoSource n).map (generalRaoARMinusPublicVar (X := X) (Y := Y) S i))
        (G.generalRaoARMinusPublicFiberMass n σ S i)
        hE =
      ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
        fun rv =>
          (generalRaoARMinusPublicVar (X := X) (Y := Y) S i rv,
            generalRaoSelectedAliceVar σ S rv) := by
  classical
  simpa [generalRaoARMinusPublicFiberMass] using
    FDist.publicFiberPosteriorFull_eq_cond_map_publicEventFiberMass
      (G.generalRaoSource n)
      (generalRaoARMinusPublicVar (X := X) (Y := Y) S i)
      (generalRaoSelectedAliceVar σ S)
      (G.generalRaoSourceWinEvent σ S)
      hW hE

/-- With its components swapped, the posterior of `(R_{-i}, A)` is the law of Rao's variable
`(A, R_{-i})` under the Rao source conditioned on `W_S`. -/
theorem _root_.Games.Game.generalRaoARMinusPublicFiberPosteriorFull_swap_eq_conditionedARMinusLaw
    (G : Game X Y A B) [Nonempty A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hE :
      FDist.publicFiberEventMassNNReal
          ((G.generalRaoSource n).map
            (generalRaoARMinusPublicVar (X := X) (Y := Y) S i))
          (G.generalRaoARMinusPublicFiberMass n σ S i) ≠ 0) :
    (FDist.publicFiberPosteriorFull
        ((G.generalRaoSource n).map (generalRaoARMinusPublicVar (X := X) (Y := Y) S i))
        (G.generalRaoARMinusPublicFiberMass n σ S i)
        hE).map (fun x => (x.2, x.1)) =
      (((G.conditionedQuestionsOnWins n σ S hS).prod
          (FDist.iid generalRaoFairBool n)).map fun rv =>
        generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)) := by
  classical
  have hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
    rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
    exact hS
  calc
    (FDist.publicFiberPosteriorFull
        ((G.generalRaoSource n).map (generalRaoARMinusPublicVar (X := X) (Y := Y) S i))
        (G.generalRaoARMinusPublicFiberMass n σ S i)
        hE).map (fun x => (x.2, x.1)) =
      (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
        fun rv =>
          (generalRaoARMinusPublicVar (X := X) (Y := Y) S i rv,
            generalRaoSelectedAliceVar σ S rv)).map (fun x => (x.2, x.1)) := by
        exact congrArg (fun ν => ν.map (fun x => (x.2, x.1)))
          (G.generalRaoARMinusPublicFiberPosteriorFull_eq_conditionedSource_map
            n σ S i hW hE)
    _ =
      ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
        (fun rv =>
          generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)) := by
        rw [FDist.map_map]
        rfl
    _ =
      (((G.conditionedQuestionsOnWins n σ S hS).prod
          (FDist.iid generalRaoFairBool n)).map fun rv =>
        generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)) := by
        rw [G.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask n σ S hS hW]

/-- Averaged total variation bound for the fibers of `(R_{-i}, A)`, the case `E = W_S`,
`H = supp(R) × supp(A)` of Corollary 27 used in the proof of Lemma 15.

Assume Alice's answer alphabet has at most `2^c` elements, `2^{-d} ≤ Pr[W_S]`,
`c|S| + d ≤ β² · m` where `m` is the number of coordinates outside `S`, and on every fiber `x` of
positive mass `∑_{i ∉ S} TV(K x i, L x i) ≤ √(m · log₂ (1 / mass x))`. Then the average over
`i ∉ S` of the total variation distance between the mixtures `x ↦ (x, Kfull x i)` and
`x ↦ (x, Lfull x i)` over the posterior of `x = (R_{-i}, A)` is at most `β`. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusPublic_kernel_tv_le_of_density
    (G : Game X Y A B) [Nonempty A]
    {α : Type*} [Fintype α]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (target : Fin n)
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    (K L :
      {x : GeneralRaoR X Y n × SelectedAnswers A S //
        G.generalRaoARMinusPublicFiberMass n σ S target x.1 x.2 ≠ 0} →
        {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} → FDist α)
    (Kfull Lfull : GeneralRaoR X Y n × SelectedAnswers A S → Fin n → FDist α)
    {c d β : ℝ}
    (hA : AnswerAlphabetBound A c)
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense : pow2 (-d) ≤ G.rawWinsOnProb n σ S)
    (hbudget : c * (S.card : ℝ) + d ≤ β ^ 2 * (outsideCard S : ℝ))
    (hfiber :
      ∀ x : {x : GeneralRaoR X Y n × SelectedAnswers A S //
          G.generalRaoARMinusPublicFiberMass n σ S target x.1 x.2 ≠ 0},
        (∑ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
            FDist.tv (K x i) (L x i)) ≤
          Real.sqrt ((outsideCard S : ℝ) *
            log2 ((((G.generalRaoARMinusPublicFiberMass n σ S target
              x.1.1 x.1.2 : NNReal) : ℝ))⁻¹)))
    (hK : ∀ x : {x : GeneralRaoR X Y n × SelectedAnswers A S //
        G.generalRaoARMinusPublicFiberMass n σ S target x.1 x.2 ≠ 0},
      ∀ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
        Kfull x.1 i.1 = K x i)
    (hL : ∀ x : {x : GeneralRaoR X Y n × SelectedAnswers A S //
        G.generalRaoARMinusPublicFiberMass n σ S target x.1 x.2 ≠ 0},
      ∀ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
        Lfull x.1 i.1 = L x i) :
    avgOutside S
      (fun i =>
        FDist.tv
          ((FDist.publicFiberPosteriorFull
              ((G.generalRaoSource n).map
                (generalRaoARMinusPublicVar (X := X) (Y := Y) S target))
              (G.generalRaoARMinusPublicFiberMass n σ S target)
              (G.generalRaoARMinusPublicFiberMass_eventMassNNReal_ne_zero
                n σ S target hS)).bind fun x =>
            (Kfull x i).map fun a => (x, a))
          ((FDist.publicFiberPosteriorFull
              ((G.generalRaoSource n).map
                (generalRaoARMinusPublicVar (X := X) (Y := Y) S target))
              (G.generalRaoARMinusPublicFiberMass n σ S target)
              (G.generalRaoARMinusPublicFiberMass_eventMassNNReal_ne_zero
                n σ S target hS)).bind fun x =>
            (Lfull x i).map fun a => (x, a)))
      ≤ β := by
  classical
  let η : FDist (GeneralRaoR X Y n) :=
    (G.generalRaoSource n).map
      (generalRaoARMinusPublicVar (X := X) (Y := Y) S target)
  let m : GeneralRaoR X Y n → SelectedAnswers A S → NNReal :=
    G.generalRaoARMinusPublicFiberMass n σ S target
  have hE : FDist.publicFiberEventMassNNReal η m ≠ 0 := by
    exact G.generalRaoARMinusPublicFiberMass_eventMassNNReal_ne_zero n σ S target hS
  have hm : ∀ r a, (m r a : ℝ) ≤ 1 := by
    intro r a
    simpa [m, generalRaoARMinusPublicFiberMass, η] using
      FDist.publicEventFiberMass_le_one
        (G.generalRaoSource n)
        (generalRaoARMinusPublicVar (X := X) (Y := Y) S target)
        (generalRaoSelectedAliceVar σ S)
        (G.generalRaoSourceWinEvent σ S) r a
  have hprob : pow2 (-d) ≤ FDist.publicFiberEventMass η m := by
    dsimp [η, m]
    rw [G.generalRaoARMinusPublicFiberMass_eventMass_eq_rawWinsOnProb n σ S target]
    exact hdense
  simpa [η, m] using
    avgOutside_publicFiber_kernel_tv_le_of_selectedAnswers
      (α := α) (ρ := GeneralRaoR X Y n) (A := A)
      S hout η hE hm K L Kfull Lfull hA hβ hprob hbudget hfiber hK hL

end

end

end Games.Rao
