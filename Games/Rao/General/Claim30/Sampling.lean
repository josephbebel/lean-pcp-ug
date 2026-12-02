import Probability.FDist.CorrelatedSampling.Three
import Games.Rao.Averages
import Games.Rao.General.ARMinus.Sampling

/-!
# Three-way correlated sampling of `A R_{-i}` in general games

In the general-game form of Claim 30 of Anup Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*, Alice samples `(A, R_{-i})` from its law conditioned on `X_i`, Bob from its
law conditioned on `Y_i`, and a third sampler from its law conditioned on both `X_i` and `Y_i`.
This file defines the family of these three kinds of laws, the endpoint-versus-true TV errors,
and the probability that Alice's and Bob's samples disagree, and bounds that probability
(Lemma 19 of the paper) by `2γ₁ + 2γ₂ + 2η`, where `γ₁`, `γ₂` bound the averaged Alice and Bob
endpoint-versus-true errors and `η` is the protocol error.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Games.Game

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

omit [DecidableEq X] [DecidableEq Y] in
/-- The three families of `A R_{-i}` laws used after Claim 30: Alice endpoint laws, Bob endpoint
laws, and the full question-pair law for the third sampler. -/
def _root_.Games.Game.generalRaoARMinusTripleReferenceDistributions
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) : Finset (FDist (SelectedAnswers A S × GeneralRaoR X Y n)) := by
  classical
  exact
    G.generalRaoARMinusReferenceDistributions n σ S hS j ∪
      (Finset.univ.image fun xy : X × Y => G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy)

omit [DecidableEq X] [DecidableEq Y] in
/-- Alice's endpoint `A R_{-i}` law as a member of the three-family set
`generalRaoARMinusTripleReferenceDistributions`. -/
def _root_.Games.Game.generalRaoARMinusTripleReferenceDA
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) (x : X) :
    {D : FDist (SelectedAnswers A S × GeneralRaoR X Y n) //
      D ∈ G.generalRaoARMinusTripleReferenceDistributions n σ S hS j} := by
  classical
  refine ⟨G.generalRaoARMinusGivenAliceCoord n σ S hS j x, ?_⟩
  simp [generalRaoARMinusTripleReferenceDistributions,
    generalRaoARMinusReferenceDistributions]

omit [DecidableEq X] [DecidableEq Y] in
/-- Bob's endpoint `A R_{-i}` law as a member of the three-family set
`generalRaoARMinusTripleReferenceDistributions`. -/
def _root_.Games.Game.generalRaoARMinusTripleReferenceDB
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) (y : Y) :
    {D : FDist (SelectedAnswers A S × GeneralRaoR X Y n) //
      D ∈ G.generalRaoARMinusTripleReferenceDistributions n σ S hS j} := by
  classical
  refine ⟨G.generalRaoARMinusGivenBobCoord n σ S hS j y, ?_⟩
  simp [generalRaoARMinusTripleReferenceDistributions,
    generalRaoARMinusReferenceDistributions]

omit [DecidableEq X] [DecidableEq Y] in
/-- The true `A R_{-i}` law given the full question pair, as the third sampler's member of
`generalRaoARMinusTripleReferenceDistributions`. -/
def _root_.Games.Game.generalRaoARMinusTripleReferenceDTrue
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) (xy : X × Y) :
    {D : FDist (SelectedAnswers A S × GeneralRaoR X Y n) //
      D ∈ G.generalRaoARMinusTripleReferenceDistributions n σ S hS j} := by
  classical
  refine ⟨G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy, ?_⟩
  simp [generalRaoARMinusTripleReferenceDistributions]

omit [DecidableEq X] [DecidableEq Y] in
/-- Alice's endpoint-versus-true error at coordinate `j`: the TV distance between Alice's endpoint
`A R_{-i}` law and the true law given the question pair, averaged over the conditioned pair. -/
def _root_.Games.Game.generalRaoARMinusLeftTrueReferenceTvError
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) : ℝ :=
  ∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
    FDist.tv
      (G.generalRaoARMinusTripleReferenceDA n σ S hS j xy.1).val
      (G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy).val

omit [DecidableEq X] [DecidableEq Y] in
/-- Bob's endpoint-versus-true error at coordinate `j`: the TV distance between the true
`A R_{-i}` law given the question pair and Bob's endpoint law, averaged over the conditioned
pair. -/
def _root_.Games.Game.generalRaoARMinusRightTrueReferenceTvError
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) : ℝ :=
  ∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
    FDist.tv
      (G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy).val
      (G.generalRaoARMinusTripleReferenceDB n σ S hS j xy.2).val

/-- Coordinate-wise probability that Alice's and Bob's sampled `A R_{-i}` values disagree when
the target question pair is drawn from the conditioned coordinate marginal. -/
def _root_.Games.Game.generalRaoARMinusTripleMismatch
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
        (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η) : ℝ :=
  ∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
    P.ρ.prob
      (fun r =>
        P.sample (G.generalRaoARMinusTripleReferenceDA n σ S hS j xy.1) r ≠
          P.sample (G.generalRaoARMinusTripleReferenceDB n σ S hS j xy.2) r)

/-- Lemma 19 of Rao's paper at one coordinate, for the general-game `A R_{-i}` laws: the probability
that Alice's and Bob's samples disagree is at most twice the Alice and twice the Bob
endpoint-versus-true error, plus `2η`. -/
theorem _root_.Games.Game.generalRaoARMinusTripleMismatch_le
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
        (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    G.generalRaoARMinusTripleMismatch n σ S hS j P
      ≤ 2 * G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j +
        2 * G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j + 2 * η := by
  classical
  let Pxy := (G.conditionedQuestionsOnWins n σ S hS).map fun q => q j
  let DA : X × Y → {D : FDist (SelectedAnswers A S × GeneralRaoR X Y n) //
      D ∈ G.generalRaoARMinusTripleReferenceDistributions n σ S hS j} :=
    fun xy => G.generalRaoARMinusTripleReferenceDA n σ S hS j xy.1
  let DB : X × Y → {D : FDist (SelectedAnswers A S × GeneralRaoR X Y n) //
      D ∈ G.generalRaoARMinusTripleReferenceDistributions n σ S hS j} :=
    fun xy => G.generalRaoARMinusTripleReferenceDB n σ S hS j xy.2
  let DT : X × Y → {D : FDist (SelectedAnswers A S × GeneralRaoR X Y n) //
      D ∈ G.generalRaoARMinusTripleReferenceDistributions n σ S hS j} :=
    fun xy => G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy
  let mismatch : X × Y → ℝ := fun xy =>
    P.ρ.prob (fun r => P.sample (DA xy) r ≠ P.sample (DB xy) r)
  let leftTv : X × Y → ℝ := fun xy => FDist.tv (DA xy).val (DT xy).val
  let rightTv : X × Y → ℝ := fun xy => FDist.tv (DT xy).val (DB xy).val
  have hpoint :
      ∀ xy : X × Y, mismatch xy ≤ 2 * leftTv xy + 2 * rightTv xy + 2 * η := by
    intro xy
    have h := P.three_sample_disagree_prob_le (DA xy) (DB xy) (DT xy)
    dsimp [mismatch, leftTv, rightTv, DA, DB, DT] at h
    rw [FDist.tv_comm
      (G.generalRaoARMinusTripleReferenceDB n σ S hS j xy.2).val
      (G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy).val] at h
    exact h
  have hsum :
      (∑ xy, (Pxy.p xy : ℝ) * mismatch xy) ≤
        ∑ xy, (Pxy.p xy : ℝ) * (2 * leftTv xy + 2 * rightTv xy + 2 * η) := by
    exact Finset.sum_le_sum (by
      intro xy _hxy
      exact mul_le_mul_of_nonneg_left (hpoint xy) (NNReal.coe_nonneg _))
  have hmass : (∑ xy, (Pxy.p xy : ℝ)) = 1 := by
    exact_mod_cast Pxy.mass_one
  calc
    G.generalRaoARMinusTripleMismatch n σ S hS j P =
        ∑ xy, (Pxy.p xy : ℝ) * mismatch xy := by
          rfl
    _ ≤ ∑ xy, (Pxy.p xy : ℝ) * (2 * leftTv xy + 2 * rightTv xy + 2 * η) := hsum
    _ = 2 * (∑ xy, (Pxy.p xy : ℝ) * leftTv xy) +
          2 * (∑ xy, (Pxy.p xy : ℝ) * rightTv xy) + 2 * η := by
          calc
            (∑ xy, (Pxy.p xy : ℝ) * (2 * leftTv xy + 2 * rightTv xy + 2 * η))
                =
              ∑ xy,
                (2 * ((Pxy.p xy : ℝ) * leftTv xy) +
                  2 * ((Pxy.p xy : ℝ) * rightTv xy) +
                  (2 * η) * (Pxy.p xy : ℝ)) := by
                refine Finset.sum_congr rfl ?_
                intro xy _hxy
                ring
            _ =
              (∑ xy, 2 * ((Pxy.p xy : ℝ) * leftTv xy)) +
                (∑ xy, 2 * ((Pxy.p xy : ℝ) * rightTv xy)) +
                ∑ xy, (2 * η) * (Pxy.p xy : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            _ =
              2 * (∑ xy, (Pxy.p xy : ℝ) * leftTv xy) +
                2 * (∑ xy, (Pxy.p xy : ℝ) * rightTv xy) +
                (2 * η) * (∑ xy, (Pxy.p xy : ℝ)) := by
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            _ = 2 * (∑ xy, (Pxy.p xy : ℝ) * leftTv xy) +
                  2 * (∑ xy, (Pxy.p xy : ℝ) * rightTv xy) + 2 * η := by
                rw [hmass]
                ring
    _ = 2 * G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j +
          2 * G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j + 2 * η := by
          rfl

/-- The disagreement probability averaged over the coordinates outside `S` is at most twice the
averaged Alice error, plus twice the averaged Bob error, plus `2η`. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusTripleMismatch_le
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {η : ℝ} (hη : 0 ≤ η)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
          (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    avgOutside S (fun j => G.generalRaoARMinusTripleMismatch n σ S hS j (P j))
      ≤ 2 * avgOutside S (fun j =>
          G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j) +
        2 * avgOutside S (fun j =>
          G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j) + 2 * η := by
  let mismatch : Fin n → ℝ := fun j =>
    G.generalRaoARMinusTripleMismatch n σ S hS j (P j)
  let leftErr : Fin n → ℝ := fun j =>
    G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j
  let rightErr : Fin n → ℝ := fun j =>
    G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j
  have hpoint :
      ∀ j : Fin n, j ∉ S → mismatch j ≤ 2 * η + (2 * leftErr j + 2 * rightErr j) := by
    intro j _hj
    have h := G.generalRaoARMinusTripleMismatch_le n σ S hS j (P j)
    linarith
  have hη2 : 0 ≤ 2 * η := by nlinarith
  have havg :
      avgOutside S mismatch ≤
        2 * η + avgOutside S (fun j => 2 * leftErr j + 2 * rightErr j) :=
    avgOutside_le_const_add_avgOutside_of_forall_le S mismatch
      (fun j => 2 * leftErr j + 2 * rightErr j) hη2 hpoint
  calc
    avgOutside S (fun j => G.generalRaoARMinusTripleMismatch n σ S hS j (P j)) =
        avgOutside S mismatch := by
          rfl
    _ ≤ 2 * η + avgOutside S (fun j => 2 * leftErr j + 2 * rightErr j) := havg
    _ =
        2 * avgOutside S leftErr + 2 * avgOutside S rightErr + 2 * η := by
          rw [avgOutside_add, avgOutside_const_mul, avgOutside_const_mul]
          ring

/-- If the averaged Alice and Bob endpoint-versus-true errors are at most `γ₁` and `γ₂`, the
averaged disagreement probability is at most `2γ₁ + 2γ₂ + 2η`. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusTripleMismatch_le_of_trueReference_bounds
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {η γ₁ γ₂ : ℝ} (hη : 0 ≤ η)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
          (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η)
    (hleft :
      avgOutside S (fun j =>
        G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j) ≤ γ₁)
    (hright :
      avgOutside S (fun j =>
        G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j) ≤ γ₂) :
    avgOutside S (fun j => G.generalRaoARMinusTripleMismatch n σ S hS j (P j))
      ≤ 2 * γ₁ + 2 * γ₂ + 2 * η := by
  have h :=
    G.avgOutside_generalRaoARMinusTripleMismatch_le n σ S hS hη P
  nlinarith

end

end

end Games.Rao
