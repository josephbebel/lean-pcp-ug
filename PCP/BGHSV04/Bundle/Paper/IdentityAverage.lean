import PCP.BGHSV04.Bundle.Paper.IdentityAggregate
import PCP.BGHSV04.Common.Identity.Average
import PCP.BGHSV04.Common.WeightedBinaryDistance

/-!
# Averaged identity-test distance for the Equation-(5) bundled verifier

This file averages the identity-test bound over the random string and passes to the infimum over
accepted candidates. If the last constraint component `(i, last, b)` of a valid proof is close to
a nonzero low-degree polynomial, it is far from the zero function that the identity test requires,
and the averaged proof distance to acceptance is close to `1`. The full bundle is the proof symbol
throughout.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- Let `π` be a proof whose every symbol is the bundled encoding of the field oracle
`(assignment, constraint)`, and suppose every random string has an accepted compatible base
candidate. If the last constraint component `(i, last, b)` is within relative distance `8 ε` of a
nonzero polynomial of total degree at most `constraintDegree`, and `constraintDegree / |F| ≤ ε`,
then the average over random strings of `exactWeightedProofDistanceToAccept` of the local view of
`π` is at least `1 - 9 ε`. -/
theorem commonTwoIndexPaperBundled_terminal_identityField_to_exactWeightedProofDistanceToAccept_avg_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {ε : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (hProof : 0 < proofRepeat)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (y : Fin n → Bool)
    (π : Fin (paperBundledProofLength F 1) → Fin answerBits → Bool)
    (hdir : ∀ line : canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignment : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (P : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hdegreeP : ∀ i j b, (P i j b).totalDegree ≤ constraintDegree)
    (i : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)))
    (b : Fin 2)
    (hclose : relativeDistance (constraint i (Fin.last 1) b)
      (fun x => MvPolynomial.eval x (P i (Fin.last 1) b)) ≤ 8 * ε)
    (x₀ : Fin 1 → F)
    (hnonzero : MvPolynomial.eval x₀ (P i (Fin.last 1) b) ≠ 0)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hbundle : Fintype.card (paperBundleAlphabet F
        (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) ≤
      2 ^ answerBits)
    (hencode : ∀ p : paperBundledOneDimensionalSlot (F := F),
      paperBundleEncode hbundle
          (paperBundledFieldOracle assignment constraint
            (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2))
            (commonTwoIndexLayerPos X)
            ((Fintype.equivFin (Fin 1 → F)).symm p.1)) =
        Fin.ofBits (π p.1))
    (hC : ∀ R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot,
      (exactWeightedAcceptingBaseCandidates
        (symbolQueryLift
          (commonTwoIndexPaperBundledQueryVerifier
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
          hbits) X R).Nonempty) :
    let QV := commonTwoIndexPaperBundledQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    let MV := symbolQueryLift QV hbits
    (1 - 9 * ε) ≤
      Probability.avg (fun R =>
        exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) MV X R (MV.localView X y π R)) := by
  classical
  dsimp
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot →
      AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot := fun R =>
    projectAlgebraicTestRandom pivot hlX R
  let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F :=
    structuredHNodes basis hXf
  let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
    fun j => wrappedDeBruijnLayerSuccessor hlX j
  let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun _ x => x
  let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
  let QV := commonTwoIndexPaperBundledQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let MV := symbolQueryLift QV hbits
  let identityDistance :
      AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      ({fun _ : F => 0} : Set (F → F))
      (fun t : F =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inr (Sum.inr (i, b, t)))))
  have hXpos : 0 < hX := by
    exact inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2
  have hBpos : 0 < B := lt_of_lt_of_le hXpos hXle
  have hPne : P i (Fin.last 1) b ≠ 0 := by
    intro hP
    apply hnonzero
    rw [hP]
    simp
  have hcloseEvent : Probability.eventProb (fun y : Fin 1 → F =>
      constraint i (Fin.last 1) b y ≠ MvPolynomial.eval y (P i (Fin.last 1) b)) ≤ 8 * ε := by
    have hrel : relativeDistance (constraint i (Fin.last 1) b)
        (fun y : Fin 1 → F => MvPolynomial.eval y (P i (Fin.last 1) b)) =
        Probability.eventProb (fun y : Fin 1 → F =>
          constraint i (Fin.last 1) b y ≠ MvPolynomial.eval y (P i (Fin.last 1) b)) := by
      unfold relativeDistance hammingDistance
      rw [Probability.eventProb_eq_filter_card_div]
      simp
    rw [← hrel]
    exact hclose
  have hselected : 1 - 9 * ε ≤ Probability.avg (fun x : Fin 1 → F =>
      identityTestDistance (fun y : Fin 1 → F => constraint i (Fin.last 1) b y) x) :=
    identityTest_expectedDistance_ge_claim82
      (P i (Fin.last 1) b)
      (fun y : Fin 1 → F => constraint i (Fin.last 1) b y)
      hPne (hdegreeP i (Fin.last 1) b) hcloseEvent hroot
  have hfield' :
      (1 - 9 * ε) ≤
        Probability.avg identityDistance := by
    calc
      1 - 9 * ε ≤ Probability.avg (fun x : Fin 1 → F =>
          identityTestDistance (fun y : Fin 1 → F => constraint i (Fin.last 1) b y) x) := hselected
      _ = Probability.avg (fun r : AlgebraicTestRandom F Y (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2)) pivot =>
          distanceToCode
            ({fun _ : F => 0} : Set (F → F))
            (fun t : F =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr (i, b, t)))))) := by
        exact
          (algebraicTestFieldView_identityComponentDistance_avg_eq assignment constraint
            direction pivot nodes nextLayer gamma₀ gamma₁ i b).symm
      _ = Probability.avg identityDistance := by
        simpa only [identityDistance, rX, nodes, nextLayer, gamma₀, gamma₁, D, hX, hXle,
          hXf, hlX] using
          (algebraicTestFieldView_identityComponentDistance_projected_avg_eq
            hlX (Nat.mul_pos (show 0 < 5 by decide) hBpos) assignment constraint direction pivot nodes
            nextLayer gamma₀ gamma₁ i b).symm
  have hC' : ∀ R, (exactWeightedAcceptingBaseCandidates MV X R).Nonempty := by
    intro R
    simpa [MV, QV] using hC R
  have hbase : ∀ R, ∀ c ∈ exactWeightedAcceptingBaseCandidates MV X R,
      identityDistance R ≤ weightedProofRelativeDistance
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) MV X R
          (MV.localView X y π R) c := by
    intro R c hc
    have hfixed := commonTwoIndexPaperBundled_valid_identityComponent_weightedProofRelativeDistance_ge
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      hProof basis hh4 hBf hB hGateCardCommon hbits direction pivot X y π hbundle hdir
      assignment constraint i b hencode R c hc
    simpa only [identityDistance, MV, QV, rX, nodes, nextLayer, gamma₀, gamma₁, D, hX, hXle,
      hXf, hlX] using hfixed
  have hfold : ∀ R, identityDistance R ≤
      exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) MV X R (MV.localView X y π R) := by
    intro R
    exact exactWeightedProofDistanceToAccept_ge_of_candidate_lower_bound
      MV X R (MV.localView X y π R) (hC' R) (hbase R)
  have havg : Probability.avg identityDistance ≤ Probability.avg (fun R =>
      exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) MV X R (MV.localView X y π R)) := by
    apply Probability.avg_le_avg
    intro R
    exact hfold R
  exact hfield'.trans havg

end

end
end PCP.BGHSV04
