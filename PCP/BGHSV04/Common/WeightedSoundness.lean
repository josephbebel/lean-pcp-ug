import PCP.BGHSV04.Claim85.LineSection
import Probability.Average.Basic
import Probability.Events.Basic
import PCP.BGHSV04.Common.QuantitativeCaseSplit
import PCP.BGHSV04.Common.WeightedBinaryDistance
import PCP.BGHSV04.Common.ValidSymbolEndpoint

/-!
# Weighted malformed branch of the Common/TwoIndex quantitative split

This leaf consumes the raw five-way split at the first exact weighted boundary.  The malformed
proof-symbol branch is transported to the exact weighted binary verifier; the valid alternatives
remain at the explicit field-distance expression for their subsequent proof/input transports.
-/

namespace PCP.BGHSV04

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-! The §8.3 threshold after the category-preserving weighted split.  The four entries are kept
separate until the outer minimum: malformed symbols contribute through the proof carrier, the
low-distance alternative must first be divided by the field carrier, valid symbols use the
three-way proof aggregate, and the input-far alternative uses the Claim 8.5 good-line constant.
This is an exact-weighted threshold; it is intentionally not the older unweighted
`commonTwoIndex_binaryRobustThreshold`. -/
noncomputable def commonTwoIndexWeightedBinaryQuantitativeThreshold
    {n B f answerBits inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta : ℝ}
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (X : CircuitValueInput n) : ℝ :=
  let hX := RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)
  let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2)))
  let carrier : ℝ := ((Aalg + 2 * Fintype.card F : ℕ) : ℝ)
  let proofWeight : ℝ := (proofRepeat : ℝ) / carrier /
    (inputRepeat + proofRepeat : ℝ)
  let κ : ℝ := min (inputRepeat : ℝ) (proofRepeat : ℝ) /
    (inputRepeat + proofRepeat : ℝ)
  let proofLower : ℝ := commonTwoIndexValidSymbolProofLower (F := F) ε B hX Aalg
  let inputPoint : Fin n → (Fin 1 → F) := commonTwoIndexInputPoint basis hBf hB X
  let inputLower : ℝ := inputFarDelta - samplingDelta / 324
  let m : ℝ := (inputFarDelta - samplingDelta / 648) *
    Probability.eventProb (inputLocationEvent inputPoint)
  let uniform : ℝ := (Fintype.card F : ℝ) / carrier /
    (inputRepeat + proofRepeat : ℝ) *
      min ((proofRepeat : ℝ) / 2)
        ((inputRepeat : ℝ) * m * inputLower)
  let malformedThreshold : ℝ := spielmanRobustFactor answerBits * proofWeight
  let lowThreshold : ℝ := spielmanRobustFactor answerBits * κ *
    ((Fintype.card F : ℝ) * (8 * ε)) / carrier
  let proofThreshold : ℝ := spielmanRobustFactor answerBits *
    (proofWeight * proofLower)
  let inputThreshold : ℝ := spielmanRobustFactor answerBits *
    (uniform * (1 - samplingDelta / 3))
  min malformedThreshold (min lowThreshold (min proofThreshold inputThreshold))

theorem commonTwoIndex_weightedBinary_invalid_or_quantitative
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {ε : ℝ}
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
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1) (δ : ℝ)
    (hn : 0 < n)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W δ)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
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
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat) :
    let proofDecoded : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits) :=
      Fin.append (fun i => boolSymbol hbits (binaryExtractInput z i))
        (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let carrier : ℝ :=
      ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ)
    let fieldDistance :
        AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      commonTwoIndexExplicitWeightedDistance
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        X proofDecoded R
    ((∃ p : Fin (proofOracleLength F (5 * hX) 1),
        fieldSymbolDecode (F := F)
          (proofDecoded (Fin.castLE
            (inputPadded_proofOracleLength_le_common X hXle)
            (Fin.natAdd n p))) = none ∧
        spielmanRobustFactor answerBits *
            ((proofRepeat : ℝ) /
              ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
                (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) /
              (inputRepeat + proofRepeat : ℝ)) ≤
          commonTwoIndexWeightedBinaryDistance
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hA
            direction pivot hn hInput hProof X z) ∨
      ∃ assignment : Fin (5 * hX) → (Fin 1 → F) → F,
        ∃ constraint : Fin (5 * hX) → Fin 2 → Fin 2 → (Fin 1 → F) → F,
          (∀ x s,
            fieldSymbolDecode (F := F)
              (proofDecoded (Fin.castLE
                (inputPadded_proofOracleLength_le_common X hXle)
                (Fin.natAdd n (proofOraclePosition x s)))) =
              some (bundledFieldOracle assignment constraint x s)) ∧
          (∀ x s,
            fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
              proofDecoded (Fin.castLE
                (inputPadded_proofOracleLength_le_common X hXle)
                (Fin.natAdd n (proofOraclePosition x s)))) ∧
          ((Fintype.card F : ℝ) * (8 * ε) ≤
              carrier * Probability.avg fieldDistance ∨
            ∃ A : Fin (5 * hX) → MvPolynomial (Fin 1) F,
              ∃ P : Fin (5 * hX) → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F,
                (∀ i, (A i).totalDegree ≤ assignmentDegree) ∧
                (∀ i, relativeDistance (assignment i)
                  (fun x => MvPolynomial.eval x (A i)) < 8 * ε) ∧
                (∀ i j b, (P i j b).totalDegree ≤ constraintDegree ∧
                  relativeDistance (constraint i j b)
                    (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε) ∧
                ((Fintype.card F : ℝ) * (1 - 9 * ε) ≤
                    carrier * Probability.avg fieldDistance ∨
                  (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) /
                      (5 * B : ℝ)) *
                      (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
                      (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2) ≤
                    carrier * Probability.avg fieldDistance ∨
                    (Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) *
                        (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) *
                        ((1 - 41 * ε) / 5) ≤
                          carrier * Probability.avg fieldDistance ∨
                    commonTwoIndexInputFar basis hh4 X hXf W δ hlX A))) := by
  classical
  dsimp
  let proofDecoded : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits) :=
    Fin.append (fun i => boolSymbol hbits (binaryExtractInput z i))
      (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let carrier : ℝ :=
    ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ)
  let fieldDistance :
      AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      commonTwoIndexExplicitWeightedDistance
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        X proofDecoded R
  have hsplit := commonTwoIndex_binaryProof_invalid_or_quantitative
    (ε := ε) (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard
    X W δ hn hfar proofDecoded R₀ hdir hresDegree₀ hresDegree₁ hrootConstraint
    hrootDegreeBound
  rcases hsplit with hbad | hvalid
  · left
    rcases hbad with ⟨p, hp, _⟩
    refine ⟨p, hp, ?_⟩
    have hbad' : fieldSymbolDecode (F := F)
        (commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
            (Fin.natAdd n p))) = none := by
      simpa [commonTwoIndexDecodedFieldProof, proofDecoded] using hp
    simpa [commonTwoIndexWeightedBinaryDistance, commonTwoIndexWeightedBinaryQueryVerifier,
      commonTwoIndexSymbolQueryVerifier, D, hX, hXle] using
      (commonTwoIndex_invalid_exactWeightedBinaryDistance_avg_ge_of_carrier_lower
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hA hcard
        direction pivot hn hInput hProof X z hdir p hbad')
  · right
    rcases hvalid with ⟨assignment, constraint, hdecode, hencode, hlow | htables⟩
    · refine ⟨assignment, constraint, hdecode, hencode, ?_⟩
      left
      simpa only [fieldDistance, commonTwoIndexExplicitWeightedDistance, proofDecoded, D, hX,
        hXle, hXf, hlX, carrier] using hlow
    · rcases htables with ⟨A, P, hdegreeA, hcloseA, hcloseP, halternative⟩
      refine ⟨assignment, constraint, hdecode, hencode, ?_⟩
      right
      refine ⟨A, P, hdegreeA, hcloseA, hcloseP, ?_⟩
      rcases halternative with hterminal | hzero | hedge | hinput
      · left
        simpa only [fieldDistance, commonTwoIndexExplicitWeightedDistance, proofDecoded, D, hX,
          hXle, hXf, hlX, carrier] using hterminal
      · right
        left
        simpa only [fieldDistance, commonTwoIndexExplicitWeightedDistance, proofDecoded, D, hX,
          hXle, hXf, hlX, carrier] using hzero
      · right
        right
        left
        simpa only [fieldDistance, commonTwoIndexExplicitWeightedDistance, proofDecoded, D, hX,
          hXle, hXf, hlX, carrier] using hedge
      · right
        right
        right
        exact hinput

/-!
# Valid quantitative proof-category transport

This leaf consumes the terminal/zero/edge alternatives before the input alternative is handled.
The quantitative split exposes the same proof-category data with a raw `Fin.append` decoder and
bundled constraint degree/close facts; this theorem performs those two normalizations and applies
the separate proof-category endpoint.
-/

theorem commonTwoIndex_validQuantitativeProofCategory_avg_ge_of_binary
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {ε : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hA : 0 < answerBits)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hn : 0 < n)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (assignment : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (A : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      MvPolynomial (Fin 1) F)
    (P : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hdegreeA : ∀ i, (A i).totalDegree ≤ assignmentDegree)
    (hcloseP : ∀ i j b, (P i j b).totalDegree ≤ constraintDegree ∧
      relativeDistance (constraint i j b)
        (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε)
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤ degreeBound)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max
                (Fintype.card (Fin (RouteDimension
                    (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤ degreeBound)
    (hrootConstraint : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hroot : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hvalid : commonTwoIndexTerminalAlternative ε constraint P ∨
      commonTwoIndexZeroAlternative basis
          ((commonTwoIndexRouteDimension_le X hB).trans hBf) ε constraint P ∨
      commonTwoIndexEdgeAlternative ε (commonTwoIndexLayerPos X) assignment constraint A P
        (commonTwoIndexEdgeTarget basis hh4 X
          ((commonTwoIndexRouteDimension_le X hB).trans hBf)
          hGateCardCommon (commonTwoIndexLayerPos X) A))
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        Fin.append (fun i => boolSymbol hbits (binaryExtractInput z i))
          (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s)))) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)))
    let QV := commonTwoIndexQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    let V := symbolQueryLift QV hbits
    let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
      rw [proofOracleLength_eq]
      have hBpos : 0 < B := by
        exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
      positivity
    let proofLower := commonTwoIndexValidSymbolProofLower (F := F) ε B hX Aalg
    spielmanRobustFactor answerBits *
        ((proofRepeat : ℝ) /
          ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) * proofLower ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R) := by
  have hdegreeP : ∀ i j b, (P i j b).totalDegree ≤ constraintDegree := by
    intro i j b
    exact (hcloseP i j b).1
  have hencode' : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s))) := by
    intro x s
    simpa [commonTwoIndexDecodedFieldProof] using hencode x s
  exact commonTwoIndex_validSymbolProofDistance_avg_ge_of_binary
    basis hh4 hBf hB hGateCardCommon hbits hA hcard direction pivot hn hInput hProof
    X z assignment constraint A P hdegreeA hdegreeP hresDegree₀ hresDegree₁
    hrootConstraint hroot hvalid hencode'

/-!
# Quantitative split with the proof-category branch consumed

The raw quantitative split is retained as the source boundary.  Its terminal/zero/edge
alternatives and its input-far alternative are discharged here; the malformed and low-distance
alternatives retain their branch-local weighted endpoints.
-/

theorem commonTwoIndex_weightedBinary_invalid_or_proof_or_quantitative
    {n B f answerBits assignmentDegree constraintDegree degreeBound repairDegree inputRepeat
      proofRepeat : ℕ}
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
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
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
    let proofDecoded : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits) :=
      Fin.append (fun i => boolSymbol hbits (binaryExtractInput z i))
        (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let carrier : ℝ :=
      ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ)
    let proofEndpoint : Prop :=
      let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)))
      let QV := commonTwoIndexQueryVerifier
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      let V := symbolQueryLift QV hbits
      let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
        rw [proofOracleLength_eq]
        have hBpos : 0 < B := by
          exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
        positivity
      let proofLower := commonTwoIndexValidSymbolProofLower (F := F) ε B hX Aalg
      spielmanRobustFactor answerBits *
          ((proofRepeat : ℝ) /
            ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
            (inputRepeat + proofRepeat : ℝ)) * proofLower ≤
        Probability.avg (fun R => binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R)
    let lowEndpoint : Prop :=
      let QV := commonTwoIndexQueryVerifier
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      let V := symbolQueryLift QV hbits
      let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
        rw [proofOracleLength_eq]
        have hBpos : 0 < B := by
          exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
        positivity
      let κ : ℝ := min (inputRepeat : ℝ) (proofRepeat : ℝ) /
        (inputRepeat + proofRepeat : ℝ)
      spielmanRobustFactor answerBits * κ * ((Fintype.card F : ℝ) * (8 * ε)) ≤
        carrier * Probability.avg (fun R => binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R)
    let inputEndpoint := fun
        (assignment : (Fin (5 * hX) → (Fin 1 → F) → F))
        (A : Fin (5 * hX) → MvPolynomial (Fin 1) F) =>
      commonTwoIndexGoodLineExactWeightedBinaryEndpoint
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (repairDegree := repairDegree)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        basis hh4 hBf hB hGateCardCommon hbits hA direction pivot hn hInput hProof
        X W z assignment A
    ((∃ p : Fin (proofOracleLength F (5 * hX) 1),
        fieldSymbolDecode (F := F)
          (proofDecoded (Fin.castLE
            (inputPadded_proofOracleLength_le_common X hXle)
            (Fin.natAdd n p))) = none ∧
        spielmanRobustFactor answerBits *
            ((proofRepeat : ℝ) /
              ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
                (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) /
              (inputRepeat + proofRepeat : ℝ)) ≤
          commonTwoIndexWeightedBinaryDistance
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hA
            direction pivot hn hInput hProof X z) ∨
      ∃ assignment : Fin (5 * hX) → (Fin 1 → F) → F,
        ∃ constraint : Fin (5 * hX) → Fin 2 → Fin 2 → (Fin 1 → F) → F,
          (∀ x s,
            fieldSymbolDecode (F := F)
              (proofDecoded (Fin.castLE
                (inputPadded_proofOracleLength_le_common X hXle)
                (Fin.natAdd n (proofOraclePosition x s)))) =
              some (bundledFieldOracle assignment constraint x s)) ∧
          (∀ x s,
            fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
              proofDecoded (Fin.castLE
                (inputPadded_proofOracleLength_le_common X hXle)
                (Fin.natAdd n (proofOraclePosition x s)))) ∧
          (lowEndpoint ∨
            ∃ A : Fin (5 * hX) → MvPolynomial (Fin 1) F,
              ∃ P : Fin (5 * hX) → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F,
                (∀ i, (A i).totalDegree ≤ assignmentDegree) ∧
                (∀ i, relativeDistance (assignment i)
                  (fun x => MvPolynomial.eval x (A i)) < 8 * ε) ∧
                (∀ i j b, (P i j b).totalDegree ≤ constraintDegree ∧
                  relativeDistance (constraint i j b)
                    (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε) ∧
                (proofEndpoint ∨ inputEndpoint assignment A))) := by
  classical
  dsimp
  let proofDecoded : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits) :=
    Fin.append (fun i => boolSymbol hbits (binaryExtractInput z i))
      (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let carrier : ℝ :=
    ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ)
  let fieldDistance :
      AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      commonTwoIndexExplicitWeightedDistance
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        X proofDecoded R
  have hsplit := commonTwoIndex_binaryProof_invalid_or_fiveWay
    (ε := ε) (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard
    X W inputFarDelta hn hfar proofDecoded R₀ hdir
  rcases hsplit with hbad | hvalid
  · left
    rcases hbad with ⟨p, hp, _⟩
    refine ⟨p, hp, ?_⟩
    have hbad' : fieldSymbolDecode (F := F)
        (commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
            (Fin.natAdd n p))) = none := by
      simpa [commonTwoIndexDecodedFieldProof, proofDecoded] using hp
    simpa [commonTwoIndexWeightedBinaryDistance, commonTwoIndexWeightedBinaryQueryVerifier,
      commonTwoIndexSymbolQueryVerifier, D, hX, hXle] using
      (commonTwoIndex_invalid_exactWeightedBinaryDistance_avg_ge_of_carrier_lower
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hA hcard
        direction pivot hn hInput hProof X z hdir p hbad')
  · right
    rcases hvalid with ⟨assignment, constraint, hdecode, hencode, hlow | htables⟩
    · refine ⟨assignment, constraint, hdecode, hencode, Or.inl ?_⟩
      let QV := commonTwoIndexQueryVerifier
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      let V := symbolQueryLift QV hbits
      let proofDecoded : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits) :=
        Fin.append (fun i => boolSymbol hbits (binaryExtractInput z i))
          (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
      have hfieldAvg :
          Probability.avg fieldDistance =
            Probability.avg (fun R => commonTwoIndexFieldDistance
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
              X proofDecoded R) := by
        dsimp [fieldDistance, proofDecoded]
        rw [commonTwoIndex_fieldDistance_avg_eq_explicitWeighted
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
          hcard X proofDecoded]
      have hlowField :
          (Fintype.card F : ℝ) * (8 * ε) ≤
            carrier * Probability.avg (fun R => commonTwoIndexFieldDistance
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
              X proofDecoded R) := by
        calc
          (Fintype.card F : ℝ) * (8 * ε) ≤
              carrier * Probability.avg fieldDistance := hlow
          _ = carrier * Probability.avg (fun R => commonTwoIndexFieldDistance
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
              X proofDecoded R) := by rw [hfieldAvg]
      have hQ : 0 < factorialQueryCount
          (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F) := by
        dsimp [factorialQueryCount]
        exact Nat.factorial_pos _
      have hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
        rw [proofOracleLength_eq]
        have hF : 0 < Fintype.card F := Fintype.card_pos
        have hBpos : 0 < B := by
          exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
        positivity
      have hbase : ∀ R, commonTwoIndexFieldDistance
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
          X proofDecoded R ≤
            RobustLTC.distanceToCode {w | V.acceptLocal X R w}
              (V.localView X (binaryExtractInput z)
                (binaryDecodedProofNearest z) R) := by
        intro R
        have hC : Set.Nonempty {w | V.acceptLocal X R w} := by
          rcases commonTwoIndex_mixedAcceptingCode_nonempty
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
              hcard X R with ⟨view, hview⟩
          exact ⟨view, by simpa [V, QV] using hview.1⟩
        simpa [commonTwoIndexFieldDistance, V, QV, proofDecoded] using
          (symbolQueryLift_localDistToAccept_ge QV hbits X
            (binaryExtractInput z) (binaryDecodedProofNearest z) R hC)
      have hC : ∀ R, Set.Nonempty {c | V.acceptLocal X R c ∧ V.queryCompatible X R c} := by
        intro R
        rcases commonTwoIndex_mixedAcceptingCode_nonempty
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
            hcard X R with ⟨view, hview⟩
        exact ⟨view, by simpa [V, QV] using hview⟩
      have hcarrier : 0 < carrier := by
        dsimp [carrier]
        positivity
      let κ : ℝ := min (inputRepeat : ℝ) (proofRepeat : ℝ) /
        (inputRepeat + proofRepeat : ℝ)
      have hρ : ((Fintype.card F : ℝ) * (8 * ε)) / carrier ≤
          Probability.avg (fun R => commonTwoIndexFieldDistance
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
            X proofDecoded R) := by
        apply (div_le_iff₀ hcarrier).2
        calc
          (Fintype.card F : ℝ) * (8 * ε) ≤ carrier *
              Probability.avg (fun R => commonTwoIndexFieldDistance
                (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
                (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
                X proofDecoded R) := hlowField
          _ = Probability.avg (fun R => commonTwoIndexFieldDistance
                (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
                (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
                X proofDecoded R) * carrier := by ring
      have hExact : spielmanRobustFactor answerBits * κ *
            (((Fintype.card F : ℝ) * (8 * ε)) / carrier) ≤
          Probability.avg (fun R => binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R) := by
        simpa only [κ] using
          (exactWeightedBinaryLocalDistToAccept_avg_ge_of_base_distance
            (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V hQ hn hProofLen
            hInput hProof hA X (fun _ => z)
            (rho := fun R => commonTwoIndexFieldDistance
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
              X proofDecoded R)
            (rhoLower := ((Fintype.card F : ℝ) * (8 * ε)) / carrier)
            hbase hC hρ)
      have hscaled : spielmanRobustFactor answerBits * κ *
            ((Fintype.card F : ℝ) * (8 * ε)) ≤
          carrier * Probability.avg (fun R => binaryLocalDistToAccept
            (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R) := by
        calc
          spielmanRobustFactor answerBits * κ * ((Fintype.card F : ℝ) * (8 * ε)) =
              (spielmanRobustFactor answerBits * κ *
                (((Fintype.card F : ℝ) * (8 * ε)) / carrier)) * carrier := by
            field_simp
          _ ≤ Probability.avg (fun R => binaryLocalDistToAccept
              (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R) * carrier :=
            mul_le_mul_of_nonneg_right hExact (le_of_lt hcarrier)
          _ = carrier * Probability.avg (fun R => binaryLocalDistToAccept
              (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R) := by
            ring
      simpa only [D, hX, hXle, hXf, hlX, carrier, κ, V, QV, proofDecoded] using hscaled
    · rcases htables with ⟨A, P, hdegreeA, hcloseA, hcloseP, halternative⟩
      refine ⟨assignment, constraint, hdecode, hencode, Or.inr ?_⟩
      refine ⟨A, P, hdegreeA, hcloseA, hcloseP, ?_⟩
      rcases halternative with hterminal | hzero | hedge | hinput
      · left
        simpa only [D, hX, hXle, hXf, hlX, carrier] using
          (commonTwoIndex_validQuantitativeProofCategory_avg_ge_of_binary
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits hA hcard
            direction pivot hn hInput hProof X z assignment constraint A P hdegreeA hcloseP
            hresDegree₀ hresDegree₁ hrootConstraint hrootDegreeBound
            (Or.inl hterminal) hencode)
      · left
        simpa only [D, hX, hXle, hXf, hlX, carrier] using
          (commonTwoIndex_validQuantitativeProofCategory_avg_ge_of_binary
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits hA hcard
            direction pivot hn hInput hProof X z assignment constraint A P hdegreeA hcloseP
            hresDegree₀ hresDegree₁ hrootConstraint hrootDegreeBound
            (Or.inr (Or.inl hzero)) hencode)
      · left
        simpa only [D, hX, hXle, hXf, hlX, carrier] using
          (commonTwoIndex_validQuantitativeProofCategory_avg_ge_of_binary
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits hA hcard
            direction pivot hn hInput hProof X z assignment constraint A P hdegreeA hcloseP
            hresDegree₀ hresDegree₁ hrootConstraint hrootDegreeBound
            (Or.inr (Or.inr hedge)) hencode)
      · right
        have hdegreeA' :
            (A ⟨0, commonTwoIndexLayerPos X⟩).totalDegree ≤ repairDegree := by
          apply le_trans (hdegreeA ⟨0, commonTwoIndexLayerPos X⟩)
          have hcard4 : 1 ≤ Fintype.card (Fin 4 → ZMod 2) := by
            have hcard4_pos : 0 < Fintype.card (Fin 4 → ZMod 2) := Fintype.card_pos
            omega
          exact (le_mul_of_one_le_left (Nat.zero_le _) hcard4).trans
            ((Nat.le_max_right _ _).trans (hresDegree₀.trans hdegree))
        have hinput' : commonTwoIndexInputFar basis hh4 X hXf W inputFarDelta hlX A := by
          exact hinput
        simpa [proofDecoded, D, hX, hXle, hXf, hlX] using
          (commonTwoIndex_goodLine_exactWeightedBinaryDistance_avg_ge_of_quantitativeInput
            (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
            (lambda := lambda) (assignmentDegree := assignmentDegree)
            (constraintDegree := constraintDegree) (degreeBound := degreeBound)
            (repairDegree := repairDegree) (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat)
            basis hh4 hBf hB hGateCardCommon hbits hA direction pivot hcard hcardRepair hn
            hInput hProof X W z assignment constraint A hdecode hinputZ hdegree hdir hinput'
            hsmall hlambda hsamplingDelta hε hinput_lt hinput_le_one hdegree_param hdegreeA'
            (hcloseA ⟨0, commonTwoIndexLayerPos X⟩) hparam hproof_param)

theorem commonTwoIndex_weightedBinaryRobustThreshold_le
    {n B f answerBits assignmentDegree constraintDegree degreeBound repairDegree inputRepeat
      proofRepeat : ℕ}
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
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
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
    commonTwoIndexWeightedBinaryQuantitativeThreshold
        (n := n) (B := B) (answerBits := answerBits)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (F := F) basis hBf hB X ≤
      commonTwoIndexWeightedBinaryDistance
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hA
        direction pivot hn hInput hProof X z := by
  classical
  let hX := RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)
  let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2)))
  let carrier : ℝ := ((Aalg + 2 * Fintype.card F : ℕ) : ℝ)
  let proofWeight : ℝ := (proofRepeat : ℝ) / carrier /
    (inputRepeat + proofRepeat : ℝ)
  let κ : ℝ := min (inputRepeat : ℝ) (proofRepeat : ℝ) /
    (inputRepeat + proofRepeat : ℝ)
  let proofLower : ℝ := commonTwoIndexValidSymbolProofLower (F := F) ε B hX Aalg
  let inputPoint : Fin n → (Fin 1 → F) := commonTwoIndexInputPoint basis hBf hB X
  let inputLower : ℝ := inputFarDelta - samplingDelta / 324
  let m : ℝ := (inputFarDelta - samplingDelta / 648) *
    Probability.eventProb (inputLocationEvent inputPoint)
  let uniform : ℝ := (Fintype.card F : ℝ) / carrier /
    (inputRepeat + proofRepeat : ℝ) *
      min ((proofRepeat : ℝ) / 2)
        ((inputRepeat : ℝ) * m * inputLower)
  let malformedThreshold : ℝ := spielmanRobustFactor answerBits * proofWeight
  let lowThreshold : ℝ := spielmanRobustFactor answerBits * κ *
    ((Fintype.card F : ℝ) * (8 * ε)) / carrier
  let proofThreshold : ℝ := spielmanRobustFactor answerBits *
    (proofWeight * proofLower)
  let inputThreshold : ℝ := spielmanRobustFactor answerBits *
    (uniform * (1 - samplingDelta / 3))
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  have hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
    rw [proofOracleLength_eq]
    have hF : 0 < Fintype.card F := Fintype.card_pos
    have hBpos : 0 < B := by
      exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
    positivity
  let weightedDistance := Probability.avg (fun R => binaryLocalDistToAccept
    (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R)
  let rho := commonTwoIndexWeightedBinaryQuantitativeThreshold
    (n := n) (B := B) (answerBits := answerBits)
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
    (F := F) basis hBf hB X
  change rho ≤ weightedDistance
  have hsplit := commonTwoIndex_weightedBinary_invalid_or_proof_or_quantitative
    (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
    (lambda := lambda) (assignmentDegree := assignmentDegree)
    (constraintDegree := constraintDegree) (degreeBound := degreeBound)
    (repairDegree := repairDegree) (inputRepeat := inputRepeat)
    (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot
    hcard X W hn hfar z hinputZ R₀ hdir hresDegree₀ hresDegree₁ hrootConstraint
    hrootDegreeBound hInput hProof hcardRepair hdegree hsmall hlambda hsamplingDelta hε
    hinput_lt hinput_le_one hdegree_param hparam hproof_param
  have hρbad : rho ≤ malformedThreshold := by
    dsimp [rho, commonTwoIndexWeightedBinaryQuantitativeThreshold]
    exact min_le_left _ _
  have hρlow : rho ≤ lowThreshold := by
    dsimp [rho, commonTwoIndexWeightedBinaryQuantitativeThreshold]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hρproof : rho ≤ proofThreshold := by
    dsimp [rho, commonTwoIndexWeightedBinaryQuantitativeThreshold]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρinput : rho ≤ inputThreshold := by
    dsimp [rho, commonTwoIndexWeightedBinaryQuantitativeThreshold]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  rcases hsplit with hbad | hvalid
  · rcases hbad with ⟨p, hp, hbadBound⟩
    have hbadBound' : malformedThreshold ≤ weightedDistance := by
      simpa [malformedThreshold, proofWeight, weightedDistance, carrier, Aalg, hX,
        commonTwoIndexWeightedBinaryDistance, commonTwoIndexWeightedBinaryQueryVerifier,
        commonTwoIndexSymbolQueryVerifier, V, QV] using hbadBound
    exact hρbad.trans hbadBound'
  · rcases hvalid with ⟨assignment, constraint, hdecode, hencode, hlow | htables⟩
    · have hcarrier : 0 < carrier := by
        dsimp [carrier]
        positivity
      have hlowBound : lowThreshold ≤ weightedDistance := by
        apply (div_le_iff₀ hcarrier).2
        calc
          spielmanRobustFactor answerBits * κ *
              ((Fintype.card F : ℝ) * (8 * ε)) ≤ carrier * weightedDistance := by
            simpa [weightedDistance, κ, carrier, Aalg, hX, V, QV] using hlow
          _ = weightedDistance * carrier := by ring
      exact hρlow.trans hlowBound
    · rcases htables with ⟨A, P, hdegreeA, hcloseA, hcloseP, hproof | hinput⟩
      · have hproofBound : proofThreshold ≤ weightedDistance := by
          have hproof' : spielmanRobustFactor answerBits *
                ((proofRepeat : ℝ) / carrier /
                  (inputRepeat + proofRepeat : ℝ)) * proofLower ≤
              Probability.avg (fun R => binaryLocalDistToAccept
                (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R) := by
            change spielmanRobustFactor answerBits *
                ((proofRepeat : ℝ) /
                  ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
                  (inputRepeat + proofRepeat : ℝ)) *
                commonTwoIndexValidSymbolProofLower (F := F) ε B hX Aalg ≤
              Probability.avg (fun R => binaryLocalDistToAccept
                (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R) at hproof
            simpa only [carrier, proofLower] using hproof
          change spielmanRobustFactor answerBits *
              (proofWeight * proofLower) ≤ weightedDistance
          calc
            proofThreshold = spielmanRobustFactor answerBits *
                ((proofRepeat : ℝ) / carrier /
                  (inputRepeat + proofRepeat : ℝ)) * proofLower := by ring
            _ ≤ _ := hproof'
            _ = weightedDistance := by rfl
        exact hρproof.trans hproofBound
      · have hinputBound : inputThreshold ≤ weightedDistance := by
          change inputThreshold ≤ weightedDistance at hinput
          exact hinput
        exact hρinput.trans hinputBound

end

end PCP.BGHSV04
