import PCP.BGHSV04.Common.Binary.Claim85Aggregate
import PCP.BGHSV04.Common.MixedCompleteness

/-!
# The binary two-index query verifier: completeness and Claim 8.5

This file treats the binary query verifier of §8.3 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan,
*Robust PCPs of Proximity*, built from the common two-index algebraic verifier: the algebraic
verifier is lifted to field symbols by `symbolQueryLift` and then encoded in binary by
`binaryProofQueryVerifier` (Lemma 2.13). It proves completeness for satisfying inputs
(`commonTwoIndex_binaryQueryVerifier_completeness`, and `..._completeness_fin` for inputs given
as `Fin 2` words), the Claim 8.5 lower bound on the expected local distance to acceptance for far
inputs (`commonTwoIndex_binaryQueryVerifier_robustness_of_claim85`), and the resulting bound on
the acceptance probability (`commonTwoIndex_binaryQueryVerifier_soundness_of_claim85`).

The results are stated for `QueryPCPVerifier` rather than `MixedPCPPVerifier`: Claim 8.5 bounds
the binary distance directly, whereas `MixedPCPPVerifier.binary_robustSoundness` starts from a
bound on the mixed distance.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- Completeness of the binary two-index verifier: for every satisfying Boolean input `y` of the
circuit `X` there is a binary proof `π` such that the verifier accepts `y ++ π` on every random
string. -/
theorem commonTwoIndex_binaryQueryVerifier_completeness
    {n B f a assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ a)
    (hA : 0 < a)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ a)
    (hassignment : ∀ X : CircuitValueInput n,
      1 * Fintype.card (Fin (RouteDimension
        (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        assignmentDegree)
    (hdegree : ∀ X : CircuitValueInput n,
      1 * Fintype.card (Fin (RouteDimension
        (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        degreeBound)
    (hconstraint : ∀ X : CircuitValueInput n,
      commonTwoIndexConstraintBound (constraintDegree := constraintDegree) X)
    (X : CircuitValueInput n)
    (y : Fin n → Bool)
    (hy : circuitValueLanguage n X (fun i => eccBoolToFinTwo (y i))) :
    ∃ π : Fin (binaryProofLength a (proofOracleLength F (5 * B) 1)) → Fin 2,
      ∀ R, (binaryProofQueryVerifier
        (symbolQueryLift
          (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
            (constraintDegree := constraintDegree) (degreeBound := degreeBound)
            basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) hA).accepts X
        (Fin.append (fun i => eccBoolToFinTwo (y i)) π) R := by
  let V := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let MV := symbolQueryLift V hbits
  obtain ⟨π, hπ⟩ := commonTwoIndex_mixed_completeness
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    hcard hassignment hdegree hconstraint X y hy
  refine ⟨augmentedBinaryProof a (proofOracleLength F (5 * B) 1) π, ?_⟩
  intro R
  change (binaryProofQueryVerifier MV hA).accepts X
    (binaryAugmentedOracle y π) R
  exact (binaryProofQueryVerifier_accepts_augmented_iff MV hA X y π R).2 (hπ R)

/-- `commonTwoIndex_binaryQueryVerifier_completeness` for a satisfying input `y` given as a word
over `Fin 2`: some binary proof `π` makes the verifier accept `combineProof y π` on every random
string. -/
theorem commonTwoIndex_binaryQueryVerifier_completeness_fin
    {n B f a assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ a)
    (hA : 0 < a)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ a)
    (hassignment : ∀ X : CircuitValueInput n,
      1 * Fintype.card (Fin (RouteDimension
        (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        assignmentDegree)
    (hdegree : ∀ X : CircuitValueInput n,
      1 * Fintype.card (Fin (RouteDimension
        (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        degreeBound)
    (hconstraint : ∀ X : CircuitValueInput n,
      commonTwoIndexConstraintBound (constraintDegree := constraintDegree) X)
    (X : CircuitValueInput n)
    (y : ImplicitInput n 1)
    (hy : circuitValueLanguage n X y) :
    ∃ π : Fin (binaryProofLength a (proofOracleLength F (5 * B) 1)) → Fin 2,
      ∀ R, (binaryProofQueryVerifier
        (symbolQueryLift
          (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
            (constraintDegree := constraintDegree) (degreeBound := degreeBound)
            basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) hA).accepts X
        (combineProof y π) R := by
  let yBool : Fin n → Bool := fun i => eccFinTwoToBool (y i)
  have hyBool : circuitValueLanguage n X
      (fun i => eccBoolToFinTwo (yBool i)) := by
    simpa [yBool] using hy
  obtain ⟨π, hπ⟩ := commonTwoIndex_binaryQueryVerifier_completeness
    basis hh4 hBf hB hGateCardCommon hbits hA direction pivot hcard hassignment hdegree
    hconstraint X yBool hyBool
  refine ⟨π, ?_⟩
  intro R
  simpa [combineProof, yBool] using hπ R

/-- If the expected binary local distance to acceptance on `z` is at least `ρ`, then the binary
verifier accepts `z` with probability at most `1 - ρ`. -/
theorem binaryProofQueryVerifier_acceptanceProb_le_one_sub_of_avg_localDist
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand] [Nonempty Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X)
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) {rho : ℝ}
    (hρ : rho ≤ Probability.avg (fun R => binaryLocalDistToAccept V hA x z R)) :
    (binaryProofQueryVerifier V hA).acceptanceProb x z ≤ 1 - rho := by
  classical
  let A : Rand → Prop := fun R => (binaryProofQueryVerifier V hA).accepts x z R
  let d : Rand → ℝ := fun R => binaryLocalDistToAccept V hA x z R
  have hpoint : ∀ R, d R ≤ if A R then (0 : ℝ) else 1 := by
    intro R
    by_cases hR : A R
    · have hR' : binaryAcceptLocal V hA x R
          ((binaryProofQueryVerifier V hA).localView x z R) := by
        change binaryAcceptLocal V hA x R
          ((binaryProofQueryVerifier V hA).localView x z R) at hR
        exact hR
      have hle : d R ≤ 0 := by
        unfold d binaryLocalDistToAccept
        calc
          _ ≤ RobustLTC.relativeDistance
              ((binaryProofQueryVerifier V hA).localView x z R)
              ((binaryProofQueryVerifier V hA).localView x z R) :=
            RobustLTC.distanceToCode_le hR'
          _ = 0 := by simp [RobustLTC.relativeDistance]
      have hnonneg : 0 ≤ d R := by
        exact RobustLTC.distanceToCode_nonneg _ _
      have hzero : d R = 0 := le_antisymm hle hnonneg
      simp [A, hR, hzero]
    · have hle : d R ≤ 1 := by
        unfold d binaryLocalDistToAccept RobustLTC.distanceToCode
        dsimp
        split
        · next h =>
            obtain ⟨c, hc⟩ := h
            exact (Finset.inf'_le _ hc).trans (relativeDistance_le_one _ _)
        · norm_num
      simp [A, hR]
      exact hle
  have havg : Probability.avg d ≤ Probability.eventProb (fun R => ¬ A R) := by
    calc
      Probability.avg d ≤ Probability.avg (fun R => if A R then (0 : ℝ) else 1) :=
        Probability.avg_le_avg hpoint
      _ = Probability.eventProb (fun R => ¬ A R) := by
        unfold Probability.eventProb
        apply congrArg Probability.avg
        funext R
        by_cases hR : A R <;> simp [hR]
  have hcomp : Probability.eventProb (fun R => ¬ A R) = 1 - Probability.eventProb A :=
    Probability.eventProb_not_eq_one_sub A
  have hρ' : rho ≤ 1 - Probability.eventProb A := by
    calc
      rho ≤ Probability.avg d := by simpa [d] using hρ
      _ ≤ Probability.eventProb (fun R => ¬ A R) := havg
      _ = 1 - Probability.eventProb A := hcomp
  have hρ'' : rho ≤ 1 -
      (binaryProofQueryVerifier V hA).acceptanceProb x z := by
    simpa [A, PCP.QueryPCPVerifier.acceptanceProb] using hρ'
  linarith

/-- Claim 8.5 for the binary two-index verifier: under the field-size, degree, small-bias and
sampling hypotheses, for an input `(X, W)` that is `inputFarDelta`-far from the circuit-value
language and any binary word `z` whose input part is `W`, the expected local distance of the
binary verifier's view to acceptance is at least `commonTwoIndex_binaryRobustThreshold`. -/
theorem commonTwoIndex_binaryQueryVerifier_robustness_of_claim85
    {n B f answerBits assignmentDegree constraintDegree degreeBound repairDegree : ℕ}
    {ε samplingDelta inputFarDelta lambda : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hA : 0 < answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (hn : 0 < n)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W inputFarDelta)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (hinputZ : ∀ i, eccBoolToFinTwo (binaryExtractInput z i) = W i)
    (R₀ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤ degreeBound)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max (Fintype.card
                  (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤ degreeBound)
    (hrootConstraint : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hrootDegreeBound : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hdegree : degreeBound ≤ repairDegree)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hε : 8 * ε ≤ (1 / 4 : ℝ))
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hdegree_param : ((repairDegree + 1 : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ≤ 1 / 6)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 *
          Probability.eventProb (inputLocationEvent
            (commonTwoIndexInputPoint basis hBf hB X))) ≤ samplingDelta / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12) :
    commonTwoIndex_binaryRobustThreshold (n := n) (B := B) (F := F)
        (answerBits := answerBits)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        X ≤
      Probability.avg (fun R =>
        PCP.RobustLTC.distanceToCode
          {w | (binaryProofQueryVerifier
            (symbolQueryLift
              (commonTwoIndexQueryVerifier
                (assignmentDegree := assignmentDegree)
                (constraintDegree := constraintDegree) (degreeBound := degreeBound)
                basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) hA).acceptLocal
              X R w}
          ((binaryProofQueryVerifier
            (symbolQueryLift
              (commonTwoIndexQueryVerifier
                (assignmentDegree := assignmentDegree)
                (constraintDegree := constraintDegree) (degreeBound := degreeBound)
                basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) hA).localView
              X z R)) := by
  change commonTwoIndex_binaryRobustThreshold (n := n) (B := B) (F := F)
      (answerBits := answerBits)
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      X ≤
    Probability.avg (fun R => binaryLocalDistToAccept
      (symbolQueryLift
        (commonTwoIndexQueryVerifier
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
        hbits) hA X z R)
  exact commonTwoIndex_binaryOracle_robust_compact_of_claim85
    basis hh4 hBf hB hGateCardCommon hbits hA direction pivot hcard hcardRepair X W hn hfar z
    hinputZ R₀ hdir hresDegree₀ hresDegree₁ hrootConstraint hrootDegreeBound hdegree hsmall
    hlambda hsamplingDelta hε hinput_lt hinput_le_one hdegree_param hparam hproof_param

/-- Soundness of the binary two-index verifier from Claim 8.5: under the hypotheses of
`commonTwoIndex_binaryQueryVerifier_robustness_of_claim85`, the acceptance probability on `z` is
at most `1 - commonTwoIndex_binaryRobustThreshold`. -/
theorem commonTwoIndex_binaryQueryVerifier_soundness_of_claim85
    {n B f answerBits assignmentDegree constraintDegree degreeBound repairDegree : ℕ}
    {ε samplingDelta inputFarDelta lambda : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hA : 0 < answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (hn : 0 < n)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W inputFarDelta)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (hinputZ : ∀ i, eccBoolToFinTwo (binaryExtractInput z i) = W i)
    (R₀ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤ degreeBound)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max (Fintype.card
                  (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤ degreeBound)
    (hrootConstraint : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hrootDegreeBound : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hdegree : degreeBound ≤ repairDegree)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hε : 8 * ε ≤ (1 / 4 : ℝ))
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hdegree_param : ((repairDegree + 1 : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ≤ 1 / 6)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 *
          Probability.eventProb (inputLocationEvent
            (commonTwoIndexInputPoint basis hBf hB X))) ≤ samplingDelta / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12) :
    commonTwoIndex_binaryRobustThreshold (n := n) (B := B) (F := F)
        (answerBits := answerBits)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        X ≤
      1 - (binaryProofQueryVerifier
        (symbolQueryLift
          (commonTwoIndexQueryVerifier
            (assignmentDegree := assignmentDegree)
            (constraintDegree := constraintDegree) (degreeBound := degreeBound)
            basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) hA).acceptanceProb X z := by
  have hdist := commonTwoIndex_binaryQueryVerifier_robustness_of_claim85
    (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
    (lambda := lambda) (assignmentDegree := assignmentDegree)
    (constraintDegree := constraintDegree) (degreeBound := degreeBound)
    (repairDegree := repairDegree) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot
    hcard hcardRepair X W hn hfar z hinputZ R₀ hdir hresDegree₀ hresDegree₁
    hrootConstraint hrootDegreeBound hdegree hsmall hlambda hsamplingDelta hε hinput_lt
    hinput_le_one hdegree_param hparam hproof_param
  let : Nonempty (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) := ⟨R₀⟩
  have hacc := binaryProofQueryVerifier_acceptanceProb_le_one_sub_of_avg_localDist
    (V := symbolQueryLift
      (commonTwoIndexQueryVerifier
        (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits)
    hA X z
    (rho := commonTwoIndex_binaryRobustThreshold (n := n) (B := B) (F := F)
      (answerBits := answerBits)
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      X) (by
        simpa [binaryLocalDistToAccept, binaryProofQueryVerifier] using hdist)
  linarith

end

end
end PCP.BGHSV04
