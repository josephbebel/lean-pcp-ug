import Probability.FDist.Uniform
import Games.General.CoordinateKernel
import Games.Rao.General.AnswerSupport

/-!
# Rao's auxiliary variable `R` for arbitrary games

This file defines, for an arbitrary two-prover game, the random variable `R` of Section 6 of
Rao, *Parallel Repetition in Projection Games and a Concentration Bound* (the variable that
Lemma 28 conditions on). For a selected set `S` and target coordinate `i`, `GeneralRaoR` stores a
fair coin mask, both questions on every selected coordinate, and the question of one side, chosen
by the mask, on every other coordinate except `i`. A `GeneralRaoSample` combines this variable
with Alice's answers on `S` and the pair of repeated question vectors, whose target coordinate is
filled with a fixed default question; `generalRaoPhi` and `generalRaoPsi` overwrite that coordinate
with the one-shot questions.
-/

namespace Games.Rao

noncomputable section

section
open Games.Game Probability

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]

/-- Rao's auxiliary variable `R` for a fixed selected set and target coordinate in an arbitrary
two-prover game. `mask j` is the fair coin at coordinate `j`; `question j` stores both questions
on selected coordinates; `side j` stores the question of the side chosen by `mask j` on outside
coordinates other than the target coordinate. -/
structure _root_.Games.Game.GeneralRaoR (X : Type uX) (Y : Type uY) (n : ℕ) where
  mask : Fin n → Bool
  question : Fin n → Option (X × Y)
  side : Fin n → Option (X ⊕ Y)
deriving Fintype, DecidableEq

/-- Rao's variable `R`, computed from a repeated question vector and an independent side mask. -/
def _root_.Games.Game.generalRaoR
    (n : ℕ) (S : Finset (Fin n)) (i : Fin n)
    (q : Fin n → X × Y) (v : Fin n → Bool) :
    GeneralRaoR X Y n where
  mask := v
  question := fun j => if j ∈ S then some (q j) else none
  side := fun j =>
    if j ∈ S then none
    else if j = i then none
    else if v j then some (Sum.inl (qx q j))
    else some (Sum.inr (qy q j))

/-- The finite fair coin distribution used for Rao's side-revealing mask. -/
def _root_.Games.Game.generalRaoFairBool : FDist Bool :=
  FDist.uniform Bool

/-- The unconditioned random source for Rao's variable `R`: a raw repeated question vector
together with an independent side-revealing mask. -/
def _root_.Games.Game.generalRaoSource
    (G : Game X Y A B) (n : ℕ) :
    FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
  (FDist.iid G.q n).prod (FDist.iid generalRaoFairBool n)

omit [DecidableEq X] [DecidableEq Y] in
/-- Pointwise mass formula for Rao's independent repeated-question/mask source. -/
theorem _root_.Games.Game.generalRaoSource_apply_pointwise
    (G : Game X Y A B) (n : ℕ)
    (rv : (Fin n → X × Y) × (Fin n → Bool)) :
    (G.generalRaoSource n).p rv =
      (∏ i, G.q.p (rv.1 i)) * (∏ i, generalRaoFairBool.p (rv.2 i)) := by
  classical
  unfold generalRaoSource
  rw [FDist.prod_apply]
  rw [FDist.iid_apply_pointwise]
  rw [FDist.iid_apply_pointwise]

omit [DecidableEq X] [DecidableEq Y] in
/-- The raw question type is nonempty because the verifier distribution has total mass one. -/
theorem _root_.Games.Game.generalRaoQuestionNonempty
    (G : Game X Y A B) : Nonempty (X × Y) :=
  FDist.nonempty_of_fdist G.q

/-- A fixed question pair used only to fill the target coordinate of stored auxiliary views.
The target coordinate is overwritten by `generalRaoPhi` and `generalRaoPsi`, so this value carries
no information about the sampled target question. -/
def _root_.Games.Game.generalRaoDefaultQuestion
    (G : Game X Y A B) : X × Y :=
  Classical.choice G.generalRaoQuestionNonempty

/-- A sample of the general-game Rao construction: the auxiliary variable `r`, Alice's answers
`a` on the selected coordinates, and the pair of repeated question vectors `views`, whose target
coordinate holds a default question. -/
structure _root_.Games.Game.GeneralRaoSample (X : Type uX) (Y : Type uY) (A : Type uA)
    (n : ℕ) (S : Finset (Fin n)) where
  r : GeneralRaoR X Y n
  a : SelectedAnswers A S
  views : (Fin n → X) × (Fin n → Y)
deriving Fintype

/-- Build the Rao auxiliary sample from a raw repeated question vector and side mask. -/
def _root_.Games.Game.generalRaoSample
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (q : Fin n → X × Y) (v : Fin n → Bool) :
    GeneralRaoSample X Y A n S where
  r := generalRaoR n S i q v
  a := selectedAliceAnswers σ S q
  views :=
    (Function.update (qx q) i G.generalRaoDefaultQuestion.1,
      Function.update (qy q) i G.generalRaoDefaultQuestion.2)

/-- The unconditioned law of Rao auxiliary samples. -/
def _root_.Games.Game.generalRaoSampleLaw
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n) :
    FDist (GeneralRaoSample X Y A n S) :=
  (G.generalRaoSource n).map fun rv => G.generalRaoSample n σ S i rv.1 rv.2

/-- The paper's `A R_{-i}` variable extracted from a Rao auxiliary sample. -/
def _root_.Games.Game.generalRaoARMinusOfSample
    {n : ℕ} {S : Finset (Fin n)}
    (ω : GeneralRaoSample X Y A n S) :
    SelectedAnswers A S × GeneralRaoR X Y n :=
  (ω.a, ω.r)

/-- The unconditioned law of the paper's `A R_{-i}` variable. -/
def _root_.Games.Game.generalRaoARMinusLaw
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n) :
    FDist (SelectedAnswers A S × GeneralRaoR X Y n) :=
  (G.generalRaoSampleLaw n σ S i).map generalRaoARMinusOfSample

/-- Alice's local postprocessor for a Rao auxiliary sample.  The base question supplies the target
coordinate, so the stored view is overwritten at `i`. -/
def _root_.Games.Game.generalRaoPhi
    (_G : Game X Y A B) (n : ℕ) {S : Finset (Fin n)}
    (i : Fin n) (x : X) (ω : GeneralRaoSample X Y A n S) : Fin n → X :=
  Function.update ω.views.1 i x

/-- Bob's local postprocessor for a Rao auxiliary sample.  The base question supplies the target
coordinate, so the stored view is overwritten at `i`. -/
def _root_.Games.Game.generalRaoPsi
    (_G : Game X Y A B) (n : ℕ) {S : Finset (Fin n)}
    (i : Fin n) (y : Y) (ω : GeneralRaoSample X Y A n S) : Fin n → Y :=
  Function.update ω.views.2 i y

omit [DecidableEq X] [DecidableEq Y] in
@[simp]
theorem _root_.Games.Game.generalRaoPhi_apply_self
    (G : Game X Y A B) (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n) (x : X)
    (ω : GeneralRaoSample X Y A n S) :
    G.generalRaoPhi n i x ω i = x := by
  simp [generalRaoPhi]

omit [DecidableEq X] [DecidableEq Y] in
@[simp]
theorem _root_.Games.Game.generalRaoPsi_apply_self
    (G : Game X Y A B) (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n) (y : Y)
    (ω : GeneralRaoSample X Y A n S) :
    G.generalRaoPsi n i y ω i = y := by
  simp [generalRaoPsi]

omit [DecidableEq X] [DecidableEq Y] in
theorem _root_.Games.Game.generalRaoPhi_apply_ne
    (G : Game X Y A B) (n : ℕ)
    (S : Finset (Fin n)) {i j : Fin n} (hji : j ≠ i) (x : X)
    (ω : GeneralRaoSample X Y A n S) :
    G.generalRaoPhi n i x ω j = ω.views.1 j := by
  simp [generalRaoPhi, hji]

omit [DecidableEq X] [DecidableEq Y] in
theorem _root_.Games.Game.generalRaoPsi_apply_ne
    (G : Game X Y A B) (n : ℕ)
    (S : Finset (Fin n)) {i j : Fin n} (hji : j ≠ i) (y : Y)
    (ω : GeneralRaoSample X Y A n S) :
    G.generalRaoPsi n i y ω j = ω.views.2 j := by
  simp [generalRaoPsi, hji]

omit [DecidableEq X] [DecidableEq Y] in
/-- If the overwritten coordinate comes from the same raw question vector that produced the
sample, Alice's postprocessed view is exactly the repeated Alice view. -/
theorem _root_.Games.Game.generalRaoPhi_sample_left
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (q : Fin n → X × Y) (v : Fin n → Bool) :
    G.generalRaoPhi n i (qx q i) (G.generalRaoSample n σ S i q v) =
      qx q := by
  funext j
  by_cases hji : j = i
  · subst j
    rw [G.generalRaoPhi_apply_self n S]
  · rw [G.generalRaoPhi_apply_ne n S hji]
    simp only [generalRaoSample]
    rw [Function.update_of_ne hji]

omit [DecidableEq X] [DecidableEq Y] in
/-- If the overwritten coordinate comes from the same raw question vector that produced the
sample, Bob's postprocessed view is exactly the repeated Bob view. -/
theorem _root_.Games.Game.generalRaoPsi_sample_right
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (q : Fin n → X × Y) (v : Fin n → Bool) :
    G.generalRaoPsi n i (qy q i) (G.generalRaoSample n σ S i q v) =
      qy q := by
  funext j
  by_cases hji : j = i
  · subst j
    rw [G.generalRaoPsi_apply_self n S]
  · rw [G.generalRaoPsi_apply_ne n S hji]
    simp only [generalRaoSample]
    rw [Function.update_of_ne hji]

end

end

end Games.Rao
