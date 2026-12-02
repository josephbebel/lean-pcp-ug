import Probability.FDist.CorrelatedSampling.AllSame
import Games.Rao.General.Claim30.Sampling

/-!
# Third-player sampling after Claim 30 (general games)

In the proof of Lemma 28 of Anup Rao, *Parallel Repetition in Projection Games and a
Concentration Bound* (page 19), Alice and Bob each sample a value of `(A, R_{-i})` from their own
conditional law using a shared correlated-sampling protocol `P`, and their pair of samples is
compared with the diagonal pair `(Z_T, Z_T)` sampled by a third player who knows both questions.
The relevant bad event is `(Z_A, Z_B) ≠ (Z_T, Z_T)`, not merely `Z_A ≠ Z_B`.

This file bounds the probability of that event at a coordinate `j` by twice the two
total-variation distances of Claim 30 plus `2η` (`generalRaoARMinusTriplePairMismatch_le`): the
expected distance between the law of `(A_S, R_{-i})` given `W_S` and Alice's question `x_j` and its
law given `W_S` and the full pair `(x_j, y_j)`, and the same for Bob. It then deduces that the
law of Alice's and Bob's pair is within that probability of the third player's diagonal law, and
averages both bounds over the coordinates outside `S`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Games.Game Probability

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

/-- A pair of samples of `(A_S, R_{-i})` (in the mask-retaining encoding `GeneralRaoR`), one for
Alice and one for Bob, in the sampling step after Claim 30. -/
abbrev _root_.Games.Game.GeneralRaoARMinusSamplePair
    (X : Type uX) (Y : Type uY) (A : Type uA) (n : ℕ) (S : Finset (Fin n)) :=
  (SelectedAnswers A S × GeneralRaoR X Y n) ×
    (SelectedAnswers A S × GeneralRaoR X Y n)

/-- At coordinate `j`, the probability (over the question pair `(x_j, y_j)` conditioned on winning
on `S`, and the protocol's shared randomness) that Alice's and Bob's sampled pair differs from the
third player's diagonal pair. -/
def _root_.Games.Game.generalRaoARMinusTriplePairMismatch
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
        (P.sample (G.generalRaoARMinusTripleReferenceDA n σ S hS j xy.1) r,
          P.sample (G.generalRaoARMinusTripleReferenceDB n σ S hS j xy.2) r) ≠
        (P.sample (G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy) r,
          P.sample (G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy) r))

/-- The joint law at coordinate `j` of the question pair `(x_j, y_j)` (conditioned on winning on
`S`) and Alice's and Bob's sampled pair. -/
def _root_.Games.Game.generalRaoARMinusTriplePairOutput
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
        (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    FDist ((X × Y) × GeneralRaoARMinusSamplePair X Y A n S) :=
  ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).bind fun xy =>
    P.ρ.map fun r =>
      (xy,
        (P.sample (G.generalRaoARMinusTripleReferenceDA n σ S hS j xy.1) r,
          P.sample (G.generalRaoARMinusTripleReferenceDB n σ S hS j xy.2) r))

/-- The joint law at coordinate `j` of the question pair `(x_j, y_j)` (conditioned on winning on
`S`) and the third player's diagonal pair `(ζ, ζ)`. -/
def _root_.Games.Game.generalRaoARMinusTripleTrueDiagonalOutput
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
        (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    FDist ((X × Y) × GeneralRaoARMinusSamplePair X Y A n S) :=
  ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).bind fun xy =>
    P.ρ.map fun r =>
      let ζ := P.sample (G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy) r
      (xy, (ζ, ζ))

/-- The probability that Alice's and Bob's pair differs from the third player's diagonal pair is at
most `2 · (Alice's TV error) + 2 · (Bob's TV error) + 2η`, the TV errors being the two
endpoint-to-full-question-pair distances of Claim 30. -/
theorem _root_.Games.Game.generalRaoARMinusTriplePairMismatch_le
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
        (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    G.generalRaoARMinusTriplePairMismatch n σ S hS j P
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
  let pairBad : X × Y → ℝ := fun xy =>
    P.ρ.prob
      (fun r =>
        (P.sample (DA xy) r, P.sample (DB xy) r) ≠
          (P.sample (DT xy) r, P.sample (DT xy) r))
  let leftTv : X × Y → ℝ := fun xy => FDist.tv (DA xy).val (DT xy).val
  let rightTv : X × Y → ℝ := fun xy => FDist.tv (DT xy).val (DB xy).val
  have hpoint :
      ∀ xy : X × Y, pairBad xy ≤ 2 * leftTv xy + 2 * rightTv xy + 2 * η := by
    intro xy
    have h := P.pair_to_third_sample_disagree_prob_le (DA xy) (DB xy) (DT xy)
    dsimp [pairBad, leftTv, rightTv, DA, DB, DT] at h
    rw [FDist.tv_comm
      (G.generalRaoARMinusTripleReferenceDB n σ S hS j xy.2).val
      (G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy).val] at h
    exact h
  have hsum :
      (∑ xy, (Pxy.p xy : ℝ) * pairBad xy) ≤
        ∑ xy, (Pxy.p xy : ℝ) * (2 * leftTv xy + 2 * rightTv xy + 2 * η) := by
    exact Finset.sum_le_sum (by
      intro xy _hxy
      exact mul_le_mul_of_nonneg_left (hpoint xy) (NNReal.coe_nonneg _))
  have hmass : (∑ xy, (Pxy.p xy : ℝ)) = 1 := by
    exact_mod_cast Pxy.mass_one
  calc
    G.generalRaoARMinusTriplePairMismatch n σ S hS j P =
        ∑ xy, (Pxy.p xy : ℝ) * pairBad xy := by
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

/-- The law of Alice's and Bob's sampled pair is within total-variation distance
`generalRaoARMinusTriplePairMismatch` of the third player's diagonal law. -/
theorem _root_.Games.Game.generalRaoARMinusTriplePairOutput_trueDiagonal_tv_le_pairMismatch
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
        (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    FDist.tv
        (G.generalRaoARMinusTriplePairOutput n σ S hS j P)
        (G.generalRaoARMinusTripleTrueDiagonalOutput n σ S hS j P)
      ≤ G.generalRaoARMinusTriplePairMismatch n σ S hS j P := by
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
  let Kpair : X × Y → FDist ((X × Y) × GeneralRaoARMinusSamplePair X Y A n S) := fun xy =>
    P.ρ.map fun r => (xy, (P.sample (DA xy) r, P.sample (DB xy) r))
  let Ktrue : X × Y → FDist ((X × Y) × GeneralRaoARMinusSamplePair X Y A n S) := fun xy =>
    P.ρ.map fun r =>
      let ζ := P.sample (DT xy) r
      (xy, (ζ, ζ))
  let pairBad : X × Y → ℝ := fun xy =>
    P.ρ.prob
      (fun r =>
        (P.sample (DA xy) r, P.sample (DB xy) r) ≠
          (P.sample (DT xy) r, P.sample (DT xy) r))
  have hbind :
      FDist.tv (Pxy.bind Kpair) (Pxy.bind Ktrue) ≤
        ∑ xy, (Pxy.p xy : ℝ) * FDist.tv (Kpair xy) (Ktrue xy) :=
    FDist.tv_bind_kernels_le_sum_tv Pxy Kpair Ktrue
  have hpoint :
      ∀ xy : X × Y, FDist.tv (Kpair xy) (Ktrue xy) ≤ pairBad xy := by
    intro xy
    let joint : FDist (((X × Y) × GeneralRaoARMinusSamplePair X Y A n S) ×
        ((X × Y) × GeneralRaoARMinusSamplePair X Y A n S)) :=
      P.ρ.map fun r =>
        ((xy, (P.sample (DA xy) r, P.sample (DB xy) r)),
          (xy,
            let ζ := P.sample (DT xy) r
            (ζ, ζ)))
    have hleft : joint.map Prod.fst = Kpair xy := by
      unfold joint Kpair
      rw [FDist.map_map]
    have hright : joint.map Prod.snd = Ktrue xy := by
      unfold joint Ktrue
      rw [FDist.map_map]
    calc
      FDist.tv (Kpair xy) (Ktrue xy)
          ≤ joint.prob (fun z => z.1 ≠ z.2) :=
            FDist.tv_of_coupling_mismatch joint hleft hright
      _ = pairBad xy := by
          unfold joint pairBad
          rw [FDist.prob_map_preimage]
          apply FDist.prob_congr
          intro r
          simp
  have hsum :
      (∑ xy, (Pxy.p xy : ℝ) * FDist.tv (Kpair xy) (Ktrue xy)) ≤
        ∑ xy, (Pxy.p xy : ℝ) * pairBad xy := by
    exact Finset.sum_le_sum (by
      intro xy _hxy
      exact mul_le_mul_of_nonneg_left (hpoint xy) (NNReal.coe_nonneg _))
  calc
    FDist.tv
        (G.generalRaoARMinusTriplePairOutput n σ S hS j P)
        (G.generalRaoARMinusTripleTrueDiagonalOutput n σ S hS j P)
        = FDist.tv (Pxy.bind Kpair) (Pxy.bind Ktrue) := by
          rfl
    _ ≤ ∑ xy, (Pxy.p xy : ℝ) * FDist.tv (Kpair xy) (Ktrue xy) := hbind
    _ ≤ ∑ xy, (Pxy.p xy : ℝ) * pairBad xy := hsum
    _ = G.generalRaoARMinusTriplePairMismatch n σ S hS j P := by
          rfl

/-- Averaged over the coordinates outside `S`: if the averaged Alice and Bob TV errors are at most
`γ₁` and `γ₂` and `0 ≤ η`, the averaged mismatch probability is at most `2γ₁ + 2γ₂ + 2η`. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusTriplePairMismatch_le_of_trueReference_bounds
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
    avgOutside S (fun j => G.generalRaoARMinusTriplePairMismatch n σ S hS j (P j))
      ≤ 2 * γ₁ + 2 * γ₂ + 2 * η := by
  let pairBad : Fin n → ℝ := fun j =>
    G.generalRaoARMinusTriplePairMismatch n σ S hS j (P j)
  let leftErr : Fin n → ℝ := fun j =>
    G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j
  let rightErr : Fin n → ℝ := fun j =>
    G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j
  have hpoint :
      ∀ j : Fin n, j ∉ S → pairBad j ≤ 2 * η + (2 * leftErr j + 2 * rightErr j) := by
    intro j _hj
    have h := G.generalRaoARMinusTriplePairMismatch_le n σ S hS j (P j)
    linarith
  have hη2 : 0 ≤ 2 * η := by nlinarith
  have havg :
      avgOutside S pairBad ≤
        2 * η + avgOutside S (fun j => 2 * leftErr j + 2 * rightErr j) :=
    avgOutside_le_const_add_avgOutside_of_forall_le S pairBad
      (fun j => 2 * leftErr j + 2 * rightErr j) hη2 hpoint
  have hcombine :
      2 * η + avgOutside S (fun j => 2 * leftErr j + 2 * rightErr j)
        ≤ 2 * γ₁ + 2 * γ₂ + 2 * η := by
    rw [avgOutside_add, avgOutside_const_mul, avgOutside_const_mul]
    nlinarith
  calc
    avgOutside S (fun j => G.generalRaoARMinusTriplePairMismatch n σ S hS j (P j)) =
        avgOutside S pairBad := by
          rfl
    _ ≤ 2 * η + avgOutside S (fun j => 2 * leftErr j + 2 * rightErr j) := havg
    _ ≤ 2 * γ₁ + 2 * γ₂ + 2 * η := hcombine

/-- Averaged over the coordinates outside `S`: if the averaged Alice and Bob TV errors are at most
`γ₁` and `γ₂` and `0 ≤ η`, the averaged total-variation distance between Alice's and Bob's pair
law and the third player's diagonal law is at most `2γ₁ + 2γ₂ + 2η`. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusTriplePairOutput_trueDiagonal_tv_le_of_trueReference_bounds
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
    avgOutside S
        (fun j =>
          FDist.tv
            (G.generalRaoARMinusTriplePairOutput n σ S hS j (P j))
            (G.generalRaoARMinusTripleTrueDiagonalOutput n σ S hS j (P j)))
      ≤ 2 * γ₁ + 2 * γ₂ + 2 * η := by
  have hdom :
      avgOutside S
          (fun j =>
            FDist.tv
              (G.generalRaoARMinusTriplePairOutput n σ S hS j (P j))
              (G.generalRaoARMinusTripleTrueDiagonalOutput n σ S hS j (P j)))
        ≤ avgOutside S
            (fun j => G.generalRaoARMinusTriplePairMismatch n σ S hS j (P j)) :=
    avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro j _hj
      exact G.generalRaoARMinusTriplePairOutput_trueDiagonal_tv_le_pairMismatch
        n σ S hS j (P j))
  exact le_trans hdom
    (G.avgOutside_generalRaoARMinusTriplePairMismatch_le_of_trueReference_bounds
      n σ S hS hη P hleft hright)

end

end

end Games.Rao
