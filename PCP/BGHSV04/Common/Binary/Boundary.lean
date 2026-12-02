import PCP.BGHSV04.Common.WeightedFullWord
import PCP.BGHSV04.Common.RepeatedDistance

/-!
# Field and binary distances of the common two-index verifier

The common two-index verifier has a field-valued local distance (`commonTwoIndexFieldDistance`,
the distance of the local view from the accepted views) and an explicit weighted local distance
(`commonTwoIndexExplicitWeightedDistance`).  This file names these two expressions once, which
keeps the statements about the binary concatenation small enough for Lean to elaborate, and
proves that their averages agree.  It then transfers lower bounds to the binary verifier, whose
proof encodes each field symbol by the Spielman code: the average binary local distance is at
least `spielmanRobustFactor answerBits` times the average explicit weighted distance
(`commonTwoIndex_binaryDistance_avg_ge_explicitWeighted`).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-- The field-symbol proof decoded from a binary proof `z`: the input bits are read as symbols,
and each proof block is decoded to its nearest Spielman-code message. -/
noncomputable def commonTwoIndexDecodedFieldProof
    {F : Type} [Fintype F] {n B answerBits : ℕ} (hbits : 2 ≤ 2 ^ answerBits)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2) :
    Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits) :=
  Fin.append (fun i => boolSymbol hbits (binaryExtractInput z i))
    (fun i => Fin.ofBits (binaryDecodedProofNearest z i))

theorem commonTwoIndexDecodedFieldProof_input_eq_binarySymbolEncode
    {F : Type} [Fintype F] {n B answerBits : ℕ}
    (hbits : 2 ≤ 2 ^ answerBits)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (i : Fin n) :
    commonTwoIndexDecodedFieldProof hbits z
        (Fin.castAdd (proofOracleLength F (5 * B) 1) i) =
      binarySymbolEncode hbits (eccBoolToFinTwo (binaryExtractInput z i)) := by
  simp [commonTwoIndexDecodedFieldProof, binarySymbolEncode, boolSymbol,
    binaryExtractInput, eccBoolToFinTwo]

/-- The field-valued local distance of the common two-index verifier on random string `R`: the
distance of the local view of `proof` from the set of accepted local views. -/
noncomputable def commonTwoIndexFieldDistance
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F)) (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits))
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) : ℝ :=
  let V := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  PCP.RobustLTC.distanceToCode
    {view : Fin (factorialQueryCount
        (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
          2 * Fintype.card F)) → Fin (2 ^ answerBits) |
      V.acceptLocal X R view}
    (V.localView X proof R)

/-- The explicit weighted local distance of the common two-index verifier on random string `R`,
`explicitShortQueryWeightedDistance` at the verifier's parameters for the instance `X`. -/
noncomputable def commonTwoIndexExplicitWeightedDistance
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F)) (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits))
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) : ℝ :=
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
    fun p => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) p)
  explicitShortQueryWeightedDistance
    (H := Fintype.card (Fin hX → ZMod 2))
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 inputPoint hinj hbits direction pivot
    edgeRule₀ edgeRule₁ hlX (structuredHNodes basis hXf)
    (fun j => wrappedDeBruijnLayerSuccessor hlX j)
    (fun _ x => x)
    (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
      (by omega) j.1 x)
    (projectAlgebraicTestRandom pivot hlX R)
    (fun i => word (Fin.castAdd (proofOracleLength F (5 * hX) 1) i))
    (fun j => word (Fin.natAdd n j))

/-- The field local distance and the explicit weighted local distance have the same average. -/
theorem commonTwoIndex_fieldDistance_avg_eq_explicitWeighted
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F)) (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (X : CircuitValueInput n)
    (proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits)) :
    Probability.avg (commonTwoIndexFieldDistance
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot X proof) =
      Probability.avg (commonTwoIndexExplicitWeightedDistance
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot X
        proof) := by
  unfold commonTwoIndexFieldDistance commonTwoIndexExplicitWeightedDistance
  exact commonTwoIndex_distanceToAccept_avg_eq_explicitWeighted
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    hcard X proof

set_option maxHeartbeats 24000000 in
/-- The average binary local distance on `z` is at least `spielmanRobustFactor answerBits` times the
average explicit weighted distance of the decoded proof. -/
theorem commonTwoIndex_binaryDistance_avg_ge_explicitWeighted
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits) (hA : 0 < answerBits)
    (direction : Y → (Fin 1 → F)) (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2) :
    let proof := commonTwoIndexDecodedFieldProof hbits z
    let V := commonTwoIndexQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    let MV := symbolQueryLift V hbits
    spielmanRobustFactor answerBits *
        Probability.avg (commonTwoIndexExplicitWeightedDistance
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot X
          proof) ≤
      Probability.avg (fun R => binaryLocalDistToAccept MV hA X z R) := by
  classical
  dsimp
  let proof := commonTwoIndexDecodedFieldProof hbits z
  have hfield := commonTwoIndex_binaryLocalDistance_avg_ge_factor
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot
    hcard X z
  dsimp at hfield
  have hzero :
      Probability.avg (commonTwoIndexExplicitWeightedDistance
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        X proof) =
      Probability.avg (commonTwoIndexExplicitWeightedDistance
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        X proof) := by
    rfl
  have hfieldNamed :
      spielmanRobustFactor answerBits *
          Probability.avg (commonTwoIndexFieldDistance
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot X proof) ≤
        Probability.avg (fun R => binaryLocalDistToAccept
          (symbolQueryLift
            (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
              (constraintDegree := constraintDegree) (degreeBound := degreeBound)
              basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) hA X z R) := by
    unfold commonTwoIndexFieldDistance
    dsimp
    exact hfield
  calc
    spielmanRobustFactor answerBits *
          Probability.avg (commonTwoIndexExplicitWeightedDistance
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot X
            proof) =
        spielmanRobustFactor answerBits *
          Probability.avg (commonTwoIndexExplicitWeightedDistance
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot X
            proof) := by
      rw [hzero]
    _ =
        spielmanRobustFactor answerBits *
          Probability.avg (commonTwoIndexFieldDistance
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot X proof) := by
      have heqNamed := commonTwoIndex_fieldDistance_avg_eq_explicitWeighted
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        hcard X proof
      rw [heqNamed]
    _ ≤ Probability.avg (fun R => binaryLocalDistToAccept
        (symbolQueryLift
          (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
            (constraintDegree := constraintDegree) (degreeBound := degreeBound)
            basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) hA X z R) := hfieldNamed

set_option maxHeartbeats 24000000 in
/-- A lower bound `L` on `carrier` times the average explicit weighted distance of the decoded proof
gives `spielmanRobustFactor answerBits · L ≤ carrier ·` (average binary local distance), where
`carrier` is the size of the verifier's query set. -/
theorem commonTwoIndex_binaryWeightedLower_of_lowerBound
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits) (hA : 0 < answerBits)
    (direction : Y → (Fin 1 → F)) (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (L : ℝ)
    (hL :
      let hX := RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)
      L ≤
        ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
            (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
          Probability.avg (commonTwoIndexExplicitWeightedDistance
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
            X (commonTwoIndexDecodedFieldProof hbits z))) :
    let hX := RouteDimension
      (inputPaddedTranslatedCircuit X.2.1 X.1.2)
    let carrier : ℝ :=
      ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ)
    let V := commonTwoIndexQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    let MV := symbolQueryLift V hbits
    spielmanRobustFactor answerBits * L ≤
      carrier * Probability.avg (fun R => binaryLocalDistToAccept MV hA X z R) := by
  classical
  dsimp at hL ⊢
  have htransfer := commonTwoIndex_binaryDistance_avg_ge_explicitWeighted
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot
    hcard X z
  have hcarrier : 0 ≤
      ((Fintype.card (algebraicQuerySlot F
          (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 0
          (Fintype.card (Fin (RouteDimension
            (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))) +
        2 * Fintype.card F : ℕ) : ℝ) := by
    positivity
  calc
    spielmanRobustFactor answerBits * L ≤
        spielmanRobustFactor answerBits *
          (((Fintype.card (algebraicQuerySlot F
              (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 0
              (Fintype.card (Fin (RouteDimension
                (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))) +
            2 * Fintype.card F : ℕ) : ℝ) *
            Probability.avg (commonTwoIndexExplicitWeightedDistance
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
              X (commonTwoIndexDecodedFieldProof hbits z))) := by
      exact mul_le_mul_of_nonneg_left hL spielmanRobustFactor_nonneg
    _ =
        ((Fintype.card (algebraicQuerySlot F
            (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 0
            (Fintype.card (Fin (RouteDimension
              (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))) +
          2 * Fintype.card F : ℕ) : ℝ) *
          (spielmanRobustFactor answerBits *
            Probability.avg (commonTwoIndexExplicitWeightedDistance
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
              X (commonTwoIndexDecodedFieldProof hbits z))) := by
      ring
    _ ≤
        ((Fintype.card (algebraicQuerySlot F
            (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 0
            (Fintype.card (Fin (RouteDimension
              (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))) +
          2 * Fintype.card F : ℕ) : ℝ) *
          Probability.avg (fun R => binaryLocalDistToAccept
            (symbolQueryLift
              (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
                (constraintDegree := constraintDegree) (degreeBound := degreeBound)
                basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits)
            hA X z R) := by
      exact mul_le_mul_of_nonneg_left htransfer hcarrier

set_option maxHeartbeats 16000000 in
/-- If some proof symbol of the decoded proof is invalid (`fieldSymbolDecode` returns `none`), the
average binary local distance is at least `carrier⁻¹ · spielmanRobustFactor answerBits`. -/
theorem commonTwoIndex_binaryInvalid_avg_ge_inv_carrier_mul_factor
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits) (hA : 0 < answerBits)
    (direction : Y → (Fin 1 → F)) (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (R₀ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (p : Fin (proofOracleLength F
      (5 * RouteDimension
        (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1))
    (hbad : fieldSymbolDecode (F := F)
      (commonTwoIndexDecodedFieldProof hbits z
        (Fin.castLE
          (inputPadded_proofOracleLength_le_common X
            (commonTwoIndexRouteDimension_le X hB))
          (Fin.natAdd n p))) = none) :
    let hX := RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)
    let carrier : ℝ :=
      ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ)
    let V := commonTwoIndexQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    let MV := symbolQueryLift V hbits
    carrier⁻¹ * spielmanRobustFactor answerBits ≤
      Probability.avg (fun R => binaryLocalDistToAccept MV hA X z R) := by
  classical
  dsimp
  let proof := commonTwoIndexDecodedFieldProof hbits z
  let D := PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let carrier : ℝ :=
    ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ)
  let V := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let MV := symbolQueryLift V hbits
  have hweighted : carrier⁻¹ ≤
      Probability.avg (commonTwoIndexExplicitWeightedDistance
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        X proof) := by
    have h := commonTwoIndex_invalid_avg_ge_explicitWeighted
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      hcard X proof R₀ hdir p hbad
    unfold commonTwoIndexExplicitWeightedDistance
    simpa [proof, D, hX, hXle, hXf, hlX, inputPoint, hinj, edgeRule₀, edgeRule₁,
      carrier] using h
  have htransfer := commonTwoIndex_binaryDistance_avg_ge_explicitWeighted
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot
    hcard X z
  calc
    carrier⁻¹ * spielmanRobustFactor answerBits =
        spielmanRobustFactor answerBits * carrier⁻¹ := by ring
    _ ≤ spielmanRobustFactor answerBits *
        Probability.avg (commonTwoIndexExplicitWeightedDistance
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
          X proof) := by
      exact mul_le_mul_of_nonneg_left hweighted spielmanRobustFactor_nonneg
    _ ≤ Probability.avg (fun R => binaryLocalDistToAccept MV hA X z R) := by
      simpa [MV, V, proof, carrier] using htransfer

end

end
end PCP.BGHSV04
