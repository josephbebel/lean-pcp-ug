import PCP.BGHSV04.Common.FixedCategoryProjection
import PCP.BGHSV04.Common.RepeatedDistance

/-!
# Claim 8.5: averaging the exact weighted distance over good lines

This file averages the fixed-line lower bounds of the Claim 8.5 analysis of
Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*, over the randomness of the
exact weighted verifier (input queries repeated `inputRepeat` times, proof queries `proofRepeat`
times). On a good line (`commonTwoIndexClaim85Good`) the weighted distance is at least the minimum
of a proof term and an input term, each proportional to the size of the corresponding part of the
weighted query set; bad lines contribute `0`
(`commonTwoIndex_goodLine_exactWeightedDistance_avg_ge`). Counting the two parts
(`weightedCarrier_min_lower_of_card_bounds`) turns this into a bound uniform in the random string,
and with good lines of probability at least `1 - samplingDelta / 3` this gives
`uniform · (1 - samplingDelta / 3) ≤ E[weighted distance]`
(`commonTwoIndex_goodLine_exactWeightedDistance_avg_lower`).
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

/-- If the proof decodes to the field tables `assignment`, `constraint` and its input part is `W`,
then the expected exact weighted distance to acceptance is at least the expectation of `lower R`
on the good lines `commonTwoIndexClaim85Good` (and `0` elsewhere), where `lower R` is the minimum of
the proof-part term `|proof part| / total · |F| / (|algebraic slots| + |F|) · 1/2` and the
input-part term `|input part| / total · (inputFarDelta - samplingDelta / 324)`. -/
theorem commonTwoIndex_goodLine_exactWeightedDistance_avg_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound repairDegree
      inputRepeat proofRepeat : ℕ}
    {samplingDelta inputFarDelta : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hn : 0 < n)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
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
    (hdecode : ∀ x s,
      fieldSymbolDecode (F := F)
        (commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE (inputPadded_proofOracleLength_le_common X
            (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s)))) =
        some (bundledFieldOracle assignment constraint x s))
    (hinputZ : ∀ i, eccBoolToFinTwo (binaryExtractInput z i) = W i)
    (hdegree : degreeBound ≤ repairDegree)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0) :
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
      rw [proofOracleLength_eq]
      have hBpos : 0 < B := by
        exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
      positivity
    let good : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → Prop :=
      commonTwoIndexClaim85Good
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot
    letI : DecidablePred good := fun _ => Classical.propDecidable _
    let lower : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      min
        (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) /
          (weightedQueryCount
            (factorialQueryCount
              (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
                2 * Fintype.card F)) inputRepeat proofRepeat : ℝ) *
          ((Fintype.card F : ℝ) /
            (Fintype.card (algebraicQuerySlot F
              (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 0
              (Fintype.card
                (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
                  ZMod 2))) + Fintype.card F) * (1 / 2 : ℝ)))
        (((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) /
          (weightedQueryCount
            (factorialQueryCount
              (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
                2 * Fintype.card F)) inputRepeat proofRepeat : ℝ) *
          (inputFarDelta - samplingDelta / 324))
    Probability.avg (fun R => if good R then lower R else 0) ≤
      Probability.avg (fun R =>
        RobustLTC.distanceToCode
          {w | exactWeightedAcceptLocal V
            hn hProofLen hInput hProof X R w}
          (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R
            (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R))) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let V := symbolQueryLift
    (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
  let proofLower : ℝ :=
    ((Fintype.card F : ℝ) /
      (Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) + Fintype.card F) * (1 / 2 : ℝ))
  let inputLower : ℝ := inputFarDelta - samplingDelta / 324
  let lower : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    min
      (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total * proofLower)
      (((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total * inputLower)
  let good : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → Prop :=
    commonTwoIndexClaim85Good
      (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have htotal : (0 : ℝ) < total := by
    dsimp [total, weightedQueryCount]
    exact_mod_cast Nat.mul_pos hQ (by omega : 0 < inputRepeat + proofRepeat)
  have hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
    rw [proofOracleLength_eq]
    have hF : 0 < Fintype.card F := Fintype.card_pos
    have hBpos : 0 < B := by
      exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
    positivity
  have hpoint : ∀ R, (if good R then lower R else 0) ≤
      RobustLTC.distanceToCode
        {w | exactWeightedAcceptLocal V hn hProofLen hInput hProof X R w}
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R)) := by
    intro R
    by_cases hR : good R
    · rw [ite_eq_left hR]
      let rX : AlgebraicTestRandom F Y (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2)) pivot :=
        projectAlgebraicTestRandom pivot (commonTwoIndexLayerPos X) R
      let I := proximityInputSlot direction pivot rX.lowLine inputPoint
      let hIcard := commonTwoIndex_weightedInputCarrier_card
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot X R
      by_cases hI :
          0 < (weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V X R).card
      · have hIpos : 0 < Nat.card I := by
          by_contra hIzero
          have hIzero' : Nat.card I = 0 := Nat.eq_zero_of_not_pos hIzero
          have hcardzero :
              (weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
                V X R).card = 0 := by
            rw [hIcard]
            simp [I, rX, inputPoint, D, hX, hIzero']
          exact (Nat.not_lt_of_ge (Nat.zero_le _)) (hcardzero ▸ hI)
        have hC := commonTwoIndex_mixedAcceptingCode_nonempty
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
          hcard X R
        have hCandidates : (exactWeightedAcceptingBaseCandidates V X R).Nonempty := by
          rcases hC with ⟨view, hview⟩
          exact ⟨view, by
            simpa [V, exactWeightedAcceptingBaseCandidates] using hview⟩
        have hrepair : claim85LocalRepairEvent
            (fun _ t => bundledFieldOracle assignment constraint
              (canonicalLinePoint direction pivot R.lowLine t)
              (assignmentSlot ⟨0, commonTwoIndexLayerPos X⟩))
            (fun _ => canonicalLineRestriction R.lowLine.2.1
              (direction R.lowLine.1) (A ⟨0, commonTwoIndexLayerPos X⟩))
            (fun s => claim85InputRepairDistance
              (fun s => finiteFieldLineEventDensity
                (inputLocationEvent inputPoint) direction (s.1, s.2.1))
              (fun s => finiteFieldLineEventDensity
                (inputMismatchEvent inputPoint W
                  (commonTwoIndexCorrectedInputWord basis hh4 X hXf A))
                direction (s.1, s.2.1)) s)
            repairDegree (inputFarDelta - samplingDelta / 324) R.lowLine := by
          have hpoint' : ∀ (s : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) (t : F),
              canonicalLinePoint direction pivot s t =
                s.2.1 + subfieldLineMap (K := F) (F := F) 1 (direction s.1) t := by
            intro s t
            ext i
            simp [canonicalLinePoint, subfieldLineMap, Pi.smul_apply,
              Algebra.algebraMap_self]
          have hcommon :
              commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A =
                inputMismatchEvent inputPoint W
                  (commonTwoIndexCorrectedInputWord basis hh4 X hXf A) := by
            rfl
          have hR' := (show commonTwoIndexClaim85GoodLine
              (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
              (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot
              R.lowLine from hR).1
          change claim85LocalRepairEvent _ _ _ _ _ _ at hR'
          rw [hcommon] at hR'
          simpa [claim85LocalRepairEvent, commonTwoIndexClaim85RepairEvent,
            inputPoint, hinj, hpoint', hXf, commonTwoIndexInputMismatchEvent] using hR'
        have hfixed := commonTwoIndex_goodLine_exactWeightedDistance_ge
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) (repairDegree := repairDegree)
          basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard hn X W z R
          assignment constraint A hdecode hinputZ hdegree hdir
          (by simpa [I, rX, inputPoint] using hIpos) hrepair
          hInput hProof hCandidates
        simpa only [lower, proofLower, inputLower, total, V, M, D, hX, hXle, hXf, rX,
          I] using hfixed
      · have hIzero :
            (weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
              V X R).card = 0 := Nat.eq_zero_of_not_pos hI
        have hnonneg : 0 ≤
            (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
              V X R).card : ℝ) / total * proofLower) := by
          apply mul_nonneg
          · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt htotal)
          · dsimp [proofLower]
            positivity
        have hlower : lower R = 0 := by
          dsimp [lower]
          rw [hIzero]
          simp only [Nat.cast_zero, zero_div, zero_mul]
          exact min_eq_right hnonneg
        rw [hlower]
        exact RobustLTC.distanceToCode_nonneg _ _
    · rw [ite_eq_right hR]
      exact RobustLTC.distanceToCode_nonneg _ _
  exact Probability.avg_le_avg hpoint

/-- The proof-part bound of `weightedCarrier_min_lower_of_card_bounds`: if the proof part has
`proofRepeat · repeatCount · (algebraicCard + fieldCard)` elements and
`queryCard ≤ algebraicCard + 2 · fieldCard`, then
`fieldCard / (algebraicCard + 2 fieldCard) / (inputRepeat + proofRepeat) · proofRepeat / 2` is at
most the proof-part term. -/
theorem weightedCarrier_proofTerm_lower_of_card_bounds
    {fieldCard algebraicCard queryCard queryCount inputRepeat proofRepeat repeatCount
      proofCard : ℕ}
    (hfield : 0 < fieldCard)
    (hquery : 0 < queryCard)
    (hN : queryCard ≤ algebraicCard + 2 * fieldCard)
    (hsum : 0 < inputRepeat + proofRepeat)
    (hQ : 0 < queryCount)
    (hrepeat : queryCard * repeatCount = queryCount)
    (hproof : proofCard = proofRepeat * repeatCount *
      (algebraicCard + fieldCard)) :
    (fieldCard : ℝ) /
        ((algebraicCard + 2 * fieldCard : ℕ) : ℝ) /
        (inputRepeat + proofRepeat : ℝ) * ((proofRepeat : ℝ) / 2) ≤
      ((proofCard : ℝ) /
        (queryCount * (inputRepeat + proofRepeat) : ℕ) : ℝ) *
        ((fieldCard : ℝ) /
          (algebraicCard + fieldCard : ℕ) * (1 / 2 : ℝ)) := by
  have hfield' : 0 < (fieldCard : ℝ) := by exact_mod_cast hfield
  have hquery' : 0 < (queryCard : ℝ) := by exact_mod_cast hquery
  have hsum' : 0 < (inputRepeat + proofRepeat : ℝ) := by exact_mod_cast hsum
  have hrepeat' : (queryCard : ℝ) * (repeatCount : ℝ) = queryCount := by
    exact_mod_cast hrepeat
  have hrepeatPos : 0 < repeatCount := by
    apply Nat.pos_of_mul_pos_left
    rw [hrepeat]
    exact hQ
  have hcarrier : 0 <
      ((algebraicCard + 2 * fieldCard : ℕ) : ℝ) := by positivity
  have hAF : 0 < (algebraicCard + fieldCard : ℝ) := by positivity
  have hcoef :
      (fieldCard : ℝ) / ((algebraicCard + 2 * fieldCard : ℕ) : ℝ) /
          (inputRepeat + proofRepeat : ℝ) ≤
        (fieldCard : ℝ) / (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ) := by
    apply div_le_div_of_nonneg_right
    · exact div_le_div_of_nonneg_left (le_of_lt hfield') hquery'
        (by exact_mod_cast hN)
    · exact le_of_lt hsum'
  have hproofEq :
      ((proofCard : ℝ) /
          (queryCount * (inputRepeat + proofRepeat) : ℕ) : ℝ) *
          ((fieldCard : ℝ) /
            (algebraicCard + fieldCard : ℕ) * (1 / 2 : ℝ)) =
        ((fieldCard : ℝ) / (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) * ((proofRepeat : ℝ) / 2) := by
    rw [hproof]
    norm_num [Nat.cast_mul]
    rw [← hrepeat']
    field_simp [ne_of_gt hfield', ne_of_gt hquery', ne_of_gt hsum',
      ne_of_gt hrepeatPos, ne_of_gt hAF]
  rw [hproofEq]
  exact mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- The input-part bound of `weightedCarrier_min_lower_of_card_bounds`: if the input part has
`inputRepeat · repeatCount · inputSlotCard` elements, `fieldCard · m ≤ inputSlotCard` and
`queryCard ≤ algebraicCard + 2 · fieldCard`, then
`fieldCard / (algebraicCard + 2 fieldCard) / (inputRepeat + proofRepeat) · inputRepeat · m ·
inputLower` is at most the input-part term. -/
theorem weightedCarrier_inputTerm_lower_of_card_bounds
    {fieldCard algebraicCard queryCard queryCount inputRepeat proofRepeat repeatCount
      inputCard inputSlotCard : ℕ} {m inputLower : ℝ}
    (hfield : 0 < fieldCard)
    (hquery : 0 < queryCard)
    (hN : queryCard ≤ algebraicCard + 2 * fieldCard)
    (hsum : 0 < inputRepeat + proofRepeat)
    (hQ : 0 < queryCount)
    (hrepeat : queryCard * repeatCount = queryCount)
    (hinput : inputCard = inputRepeat * repeatCount * inputSlotCard)
    (hinputLower : 0 ≤ inputLower)
    (hm : 0 ≤ m)
    (hslot : (fieldCard : ℝ) * m ≤ inputSlotCard) :
    (fieldCard : ℝ) /
        ((algebraicCard + 2 * fieldCard : ℕ) : ℝ) /
        (inputRepeat + proofRepeat : ℝ) *
        ((inputRepeat : ℝ) * m * inputLower) ≤
      ((inputCard : ℝ) /
        (queryCount * (inputRepeat + proofRepeat) : ℕ) : ℝ) * inputLower := by
  have hfield' : 0 < (fieldCard : ℝ) := by exact_mod_cast hfield
  have hquery' : 0 < (queryCard : ℝ) := by exact_mod_cast hquery
  have hsum' : 0 < (inputRepeat + proofRepeat : ℝ) := by exact_mod_cast hsum
  have hrepeat' : (queryCard : ℝ) * (repeatCount : ℝ) = queryCount := by
    exact_mod_cast hrepeat
  have hrepeatPos : 0 < repeatCount := by
    apply Nat.pos_of_mul_pos_left
    rw [hrepeat]
    exact hQ
  have hcarrier : 0 <
      ((algebraicCard + 2 * fieldCard : ℕ) : ℝ) := by positivity
  have hcoef :
      (fieldCard : ℝ) / ((algebraicCard + 2 * fieldCard : ℕ) : ℝ) /
          (inputRepeat + proofRepeat : ℝ) ≤
        (fieldCard : ℝ) / (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ) := by
    apply div_le_div_of_nonneg_right
    · exact div_le_div_of_nonneg_left (le_of_lt hfield') hquery'
        (by exact_mod_cast hN)
    · exact le_of_lt hsum'
  have hinputEq :
      ((inputCard : ℝ) /
          (queryCount * (inputRepeat + proofRepeat) : ℕ) : ℝ) =
        ((inputRepeat : ℝ) * (inputSlotCard : ℝ) /
          (queryCard : ℝ) /
            (inputRepeat + proofRepeat : ℝ)) := by
    rw [hinput]
    norm_num [Nat.cast_mul]
    rw [← hrepeat']
    field_simp [ne_of_gt hquery', ne_of_gt hsum', ne_of_gt hrepeatPos]
  have hbase :
      ((fieldCard : ℝ) / (queryCard : ℝ) /
        (inputRepeat + proofRepeat : ℝ)) * (inputRepeat : ℝ) * m ≤
      (inputRepeat : ℝ) * (inputSlotCard : ℝ) /
        (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ) := by
    have hscaled := mul_le_mul_of_nonneg_left hslot
      (by positivity : 0 ≤ (inputRepeat : ℝ) / (queryCard : ℝ) /
        (inputRepeat + proofRepeat : ℝ))
    calc
      _ = ((inputRepeat : ℝ) / (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) *
            ((fieldCard : ℝ) * m) := by ring
      _ ≤ ((inputRepeat : ℝ) / (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) * inputSlotCard := hscaled
      _ = _ := by ring
  calc
    _ ≤ ((fieldCard : ℝ) / (queryCard : ℝ) /
        (inputRepeat + proofRepeat : ℝ)) *
          ((inputRepeat : ℝ) * m * inputLower) :=
      mul_le_mul_of_nonneg_right hcoef
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hm) hinputLower)
    _ ≤ _ := by
      rw [hinputEq]
      simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_right hbase hinputLower)

/-- `weightedCarrier_proofTerm_lower_of_card_bounds` with `algebraicCard + 2 · fieldCard` replaced
by any bound `carrierBound ≥ queryCard`; this is needed when the input slots are repeated and
the slot count is `algebraicCard + fieldCard + rep · fieldCard`. -/
theorem weightedCarrier_proofTerm_lower_of_carrierBound
    {fieldCard algebraicCard carrierBound queryCard queryCount inputRepeat proofRepeat
      repeatCount proofCard : ℕ}
    (hfield : 0 < fieldCard)
    (hquery : 0 < queryCard)
    (hN : queryCard ≤ carrierBound)
    (hsum : 0 < inputRepeat + proofRepeat)
    (hQ : 0 < queryCount)
    (hrepeat : queryCard * repeatCount = queryCount)
    (hproof : proofCard = proofRepeat * repeatCount *
      (algebraicCard + fieldCard)) :
    (fieldCard : ℝ) /
        (carrierBound : ℝ) /
        (inputRepeat + proofRepeat : ℝ) * ((proofRepeat : ℝ) / 2) ≤
      ((proofCard : ℝ) /
        (queryCount * (inputRepeat + proofRepeat) : ℕ) : ℝ) *
        ((fieldCard : ℝ) /
          (algebraicCard + fieldCard : ℕ) * (1 / 2 : ℝ)) := by
  have hfield' : 0 < (fieldCard : ℝ) := by exact_mod_cast hfield
  have hquery' : 0 < (queryCard : ℝ) := by exact_mod_cast hquery
  have hsum' : 0 < (inputRepeat + proofRepeat : ℝ) := by exact_mod_cast hsum
  have hrepeat' : (queryCard : ℝ) * (repeatCount : ℝ) = queryCount := by
    exact_mod_cast hrepeat
  have hrepeatPos : 0 < repeatCount := by
    apply Nat.pos_of_mul_pos_left
    rw [hrepeat]
    exact hQ
  have hAF : 0 < (algebraicCard + fieldCard : ℝ) := by positivity
  have hcoef :
      (fieldCard : ℝ) / (carrierBound : ℝ) /
          (inputRepeat + proofRepeat : ℝ) ≤
        (fieldCard : ℝ) / (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ) := by
    apply div_le_div_of_nonneg_right
    · exact div_le_div_of_nonneg_left (le_of_lt hfield') hquery'
        (by exact_mod_cast hN)
    · exact le_of_lt hsum'
  have hproofEq :
      ((proofCard : ℝ) /
          (queryCount * (inputRepeat + proofRepeat) : ℕ) : ℝ) *
          ((fieldCard : ℝ) /
            (algebraicCard + fieldCard : ℕ) * (1 / 2 : ℝ)) =
        ((fieldCard : ℝ) / (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) * ((proofRepeat : ℝ) / 2) := by
    rw [hproof]
    norm_num [Nat.cast_mul]
    rw [← hrepeat']
    field_simp [ne_of_gt hfield', ne_of_gt hquery', ne_of_gt hsum',
      ne_of_gt hrepeatPos, ne_of_gt hAF]
  rw [hproofEq]
  exact mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- `weightedCarrier_inputTerm_lower_of_card_bounds` with `algebraicCard + 2 · fieldCard` replaced
by any bound `carrierBound ≥ queryCard`; see `weightedCarrier_proofTerm_lower_of_carrierBound`.
-/
theorem weightedCarrier_inputTerm_lower_of_carrierBound
    {fieldCard carrierBound queryCard queryCount inputRepeat proofRepeat
      repeatCount inputCard inputSlotCard : ℕ} {m inputLower : ℝ}
    (hfield : 0 < fieldCard)
    (hquery : 0 < queryCard)
    (hN : queryCard ≤ carrierBound)
    (hsum : 0 < inputRepeat + proofRepeat)
    (hQ : 0 < queryCount)
    (hrepeat : queryCard * repeatCount = queryCount)
    (hinput : inputCard = inputRepeat * repeatCount * inputSlotCard)
    (hinputLower : 0 ≤ inputLower)
    (hm : 0 ≤ m)
    (hslot : (fieldCard : ℝ) * m ≤ inputSlotCard) :
    (fieldCard : ℝ) /
        (carrierBound : ℝ) /
        (inputRepeat + proofRepeat : ℝ) *
        ((inputRepeat : ℝ) * m * inputLower) ≤
      ((inputCard : ℝ) /
        (queryCount * (inputRepeat + proofRepeat) : ℕ) : ℝ) * inputLower := by
  have hfield' : 0 < (fieldCard : ℝ) := by exact_mod_cast hfield
  have hquery' : 0 < (queryCard : ℝ) := by exact_mod_cast hquery
  have hsum' : 0 < (inputRepeat + proofRepeat : ℝ) := by exact_mod_cast hsum
  have hrepeat' : (queryCard : ℝ) * (repeatCount : ℝ) = queryCount := by
    exact_mod_cast hrepeat
  have hrepeatPos : 0 < repeatCount := by
    apply Nat.pos_of_mul_pos_left
    rw [hrepeat]
    exact hQ
  have hcoef :
      (fieldCard : ℝ) / (carrierBound : ℝ) /
          (inputRepeat + proofRepeat : ℝ) ≤
        (fieldCard : ℝ) / (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ) := by
    apply div_le_div_of_nonneg_right
    · exact div_le_div_of_nonneg_left (le_of_lt hfield') hquery'
        (by exact_mod_cast hN)
    · exact le_of_lt hsum'
  have hinputEq :
      ((inputCard : ℝ) /
          (queryCount * (inputRepeat + proofRepeat) : ℕ) : ℝ) =
        ((inputRepeat : ℝ) * (inputSlotCard : ℝ) /
          (queryCard : ℝ) /
            (inputRepeat + proofRepeat : ℝ)) := by
    rw [hinput]
    norm_num [Nat.cast_mul]
    rw [← hrepeat']
    field_simp [ne_of_gt hquery', ne_of_gt hsum', ne_of_gt hrepeatPos]
  have hbase :
      ((fieldCard : ℝ) / (queryCard : ℝ) /
        (inputRepeat + proofRepeat : ℝ)) * (inputRepeat : ℝ) * m ≤
      (inputRepeat : ℝ) * (inputSlotCard : ℝ) /
        (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ) := by
    have hscaled := mul_le_mul_of_nonneg_left hslot
      (by positivity : 0 ≤ (inputRepeat : ℝ) / (queryCard : ℝ) /
        (inputRepeat + proofRepeat : ℝ))
    calc
      _ = ((inputRepeat : ℝ) / (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) *
            ((fieldCard : ℝ) * m) := by ring
      _ ≤ ((inputRepeat : ℝ) / (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) * inputSlotCard := hscaled
      _ = _ := by ring
  calc
    _ ≤ ((fieldCard : ℝ) / (queryCard : ℝ) /
        (inputRepeat + proofRepeat : ℝ)) *
          ((inputRepeat : ℝ) * m * inputLower) :=
      mul_le_mul_of_nonneg_right hcoef
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hm) hinputLower)
    _ ≤ _ := by
      rw [hinputEq]
      simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_right hbase hinputLower)

/-- Counting bound for the weighted query set: under the size hypotheses of
`weightedCarrier_proofTerm_lower_of_card_bounds` and
`weightedCarrier_inputTerm_lower_of_card_bounds`,
`fieldCard / (algebraicCard + 2 fieldCard) / (inputRepeat + proofRepeat)` times
`min (proofRepeat / 2) (inputRepeat · m · inputLower)` is at most the minimum of the proof-part and
input-part terms. -/
theorem weightedCarrier_min_lower_of_card_bounds
    {fieldCard algebraicCard queryCard queryCount inputRepeat proofRepeat repeatCount
      proofCard inputCard inputSlotCard : ℕ} {m inputLower : ℝ}
    (hfield : 0 < fieldCard)
    (hquery : 0 < queryCard)
    (hN : queryCard ≤ algebraicCard + 2 * fieldCard)
    (hsum : 0 < inputRepeat + proofRepeat)
    (hQ : 0 < queryCount)
    (hrepeat : queryCard * repeatCount = queryCount)
    (hproof : proofCard = proofRepeat * repeatCount *
      (algebraicCard + fieldCard))
    (hinput : inputCard = inputRepeat * repeatCount * inputSlotCard)
    (hinputLower : 0 ≤ inputLower)
    (hm : 0 ≤ m)
    (hslot : (fieldCard : ℝ) * m ≤ inputSlotCard) :
    (fieldCard : ℝ) /
        ((algebraicCard + 2 * fieldCard : ℕ) : ℝ) /
        (inputRepeat + proofRepeat : ℝ) *
        min ((proofRepeat : ℝ) / 2)
          ((inputRepeat : ℝ) * m * inputLower) ≤
      min
        (((proofCard : ℝ) /
          (queryCount * (inputRepeat + proofRepeat) : ℕ) : ℝ) *
          ((fieldCard : ℝ) /
            (algebraicCard + fieldCard : ℕ) * (1 / 2 : ℝ)))
        (((inputCard : ℝ) /
          (queryCount * (inputRepeat + proofRepeat) : ℕ) : ℝ) * inputLower) := by
  have hfield' : 0 < (fieldCard : ℝ) := by exact_mod_cast hfield
  have hquery' : 0 < (queryCard : ℝ) := by exact_mod_cast hquery
  have hsum' : 0 < (inputRepeat + proofRepeat : ℝ) := by exact_mod_cast hsum
  have htotal : 0 <
      (queryCount * (inputRepeat + proofRepeat) : ℕ) := by
    exact Nat.mul_pos hQ hsum
  have hrepeat' : (queryCard : ℝ) * (repeatCount : ℝ) = queryCount := by
    exact_mod_cast hrepeat
  have hrepeatPos : 0 < repeatCount := by
    apply Nat.pos_of_mul_pos_left
    rw [hrepeat]
    exact hQ
  have hcarrier : 0 <
      ((algebraicCard + 2 * fieldCard : ℕ) : ℝ) := by positivity
  have hAF : 0 < (algebraicCard + fieldCard : ℝ) := by positivity
  have hcoef :
      (fieldCard : ℝ) / ((algebraicCard + 2 * fieldCard : ℕ) : ℝ) /
          (inputRepeat + proofRepeat : ℝ) ≤
        (fieldCard : ℝ) / (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ) := by
    apply div_le_div_of_nonneg_right
    · exact div_le_div_of_nonneg_left (le_of_lt hfield') hquery'
        (by exact_mod_cast hN)
    · exact le_of_lt hsum'
  have hproofEq :
      ((proofCard : ℝ) /
          (queryCount * (inputRepeat + proofRepeat) : ℕ) : ℝ) *
          ((fieldCard : ℝ) /
            (algebraicCard + fieldCard : ℕ) * (1 / 2 : ℝ)) =
        ((fieldCard : ℝ) / (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) * ((proofRepeat : ℝ) / 2) := by
    rw [hproof]
    norm_num [Nat.cast_mul]
    rw [← hrepeat']
    field_simp [ne_of_gt hfield', ne_of_gt hquery', ne_of_gt hsum',
      ne_of_gt hrepeatPos, ne_of_gt hAF]
  have hinputEq :
      ((inputCard : ℝ) /
          (queryCount * (inputRepeat + proofRepeat) : ℕ) : ℝ) =
        ((inputRepeat : ℝ) * (inputSlotCard : ℝ) /
          (queryCard : ℝ) /
            (inputRepeat + proofRepeat : ℝ)) := by
    rw [hinput]
    norm_num [Nat.cast_mul]
    rw [← hrepeat']
    field_simp [ne_of_gt hquery', ne_of_gt hsum', ne_of_gt hrepeatPos]
  have hbase :
      ((fieldCard : ℝ) / (queryCard : ℝ) /
        (inputRepeat + proofRepeat : ℝ)) * (inputRepeat : ℝ) * m ≤
      (inputRepeat : ℝ) * (inputSlotCard : ℝ) /
        (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ) := by
    have hscaled := mul_le_mul_of_nonneg_left hslot
      (by positivity : 0 ≤ (inputRepeat : ℝ) / (queryCard : ℝ) /
        (inputRepeat + proofRepeat : ℝ))
    calc
      _ = ((inputRepeat : ℝ) / (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) *
            ((fieldCard : ℝ) * m) := by ring
      _ ≤ ((inputRepeat : ℝ) / (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) * inputSlotCard := hscaled
      _ = _ := by ring
  have hproofLower :
      (fieldCard : ℝ) /
          ((algebraicCard + 2 * fieldCard : ℕ) : ℝ) /
          (inputRepeat + proofRepeat : ℝ) *
          min ((proofRepeat : ℝ) / 2)
            ((inputRepeat : ℝ) * m * inputLower) ≤
        ((fieldCard : ℝ) / (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) * ((proofRepeat : ℝ) / 2) := by
    calc
      _ ≤ ((fieldCard : ℝ) / (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) *
            min ((proofRepeat : ℝ) / 2)
              ((inputRepeat : ℝ) * m * inputLower) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (min_le_left _ _)
        (by positivity)
  have hinputLower' :
      (fieldCard : ℝ) /
          ((algebraicCard + 2 * fieldCard : ℕ) : ℝ) /
          (inputRepeat + proofRepeat : ℝ) *
          min ((proofRepeat : ℝ) / 2)
            ((inputRepeat : ℝ) * m * inputLower) ≤
        ((inputCard : ℝ) /
          (queryCount * (inputRepeat + proofRepeat) : ℕ) : ℝ) * inputLower := by
    calc
      _ ≤ ((fieldCard : ℝ) / (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) *
            min ((proofRepeat : ℝ) / 2)
              ((inputRepeat : ℝ) * m * inputLower) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ ((fieldCard : ℝ) / (queryCard : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) *
            ((inputRepeat : ℝ) * m * inputLower) := by
        have hcoefNonneg : 0 ≤ (fieldCard : ℝ) / (queryCard : ℝ) /
            (inputRepeat + proofRepeat : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) hcoefNonneg
      _ ≤ _ := by
        rw [hinputEq]
        simpa only [mul_assoc] using
          (mul_le_mul_of_nonneg_right hbase hinputLower)
  exact le_min (hproofLower.trans_eq hproofEq.symm)
    hinputLower'

/-- If the input is far from the input encoded by `A` (`commonTwoIndexInputFar`) and the good lines
have probability at least `1 - samplingDelta / 3`, then `uniform · (1 - samplingDelta / 3)` is at
most the expectation of `lower R` on good lines (`0` elsewhere), where `uniform` is the bound of
`weightedCarrier_min_lower_of_card_bounds` with `m = (inputFarDelta - samplingDelta / 648) ·
P(input location)`. -/
theorem commonTwoIndex_goodLine_exactWeightedCarrier_avg_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound repairDegree
      inputRepeat proofRepeat : ℕ}
    {samplingDelta inputFarDelta : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hn : 0 < n)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (assignment : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (A : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      MvPolynomial (Fin 1) F)
    (hinput : commonTwoIndexInputFar basis hh4 X
      ((commonTwoIndexRouteDimension_le X hB).trans hBf) W inputFarDelta
      (commonTwoIndexLayerPos X)
      (fun x => A x))
    (hsamplingDelta : 0 < samplingDelta)
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hgood : 1 - samplingDelta / 3 ≤
      Probability.eventProb (commonTwoIndexClaim85Good
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (repairDegree := repairDegree)
        basis hh4 hBf hB X W A assignment direction pivot)) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let inputPoint : Fin n → (Fin 1 → F) :=
      commonTwoIndexInputPoint basis hBf hB X
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)))
    let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F
    let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
    let good : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → Prop :=
      commonTwoIndexClaim85Good
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (repairDegree := repairDegree)
        basis hh4 hBf hB X W A assignment direction pivot
    letI : DecidablePred good := fun _ => Classical.propDecidable _
    let inputLower : ℝ := inputFarDelta - samplingDelta / 324
    let lower : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      min
        (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) / total *
          ((Fintype.card F : ℝ) / (Aalg + Fintype.card F) * (1 / 2 : ℝ)))
        (((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) / total * inputLower)
    let m : ℝ := (inputFarDelta - samplingDelta / 648) *
      Probability.eventProb (inputLocationEvent inputPoint)
    let carrier : ℝ := ((Aalg + 2 * Fintype.card F : ℕ) : ℝ)
    let uniform : ℝ :=
      (Fintype.card F : ℝ) / carrier /
        (inputRepeat + proofRepeat : ℝ) *
        min ((proofRepeat : ℝ) / 2)
          ((inputRepeat : ℝ) * m * inputLower)
    uniform * (1 - samplingDelta / 3) ≤
      Probability.avg (fun R => if good R then lower R else 0) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let V := symbolQueryLift
    (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
  let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2)))
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
  let inputLower : ℝ := inputFarDelta - samplingDelta / 324
  let good : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → Prop :=
    commonTwoIndexClaim85Good
      (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (repairDegree := repairDegree)
      basis hh4 hBf hB X W A assignment direction pivot
  let inputEvent := inputLocationEvent inputPoint
  let mismatchEvent :=
    commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W (fun x => A x)
  let m : ℝ := (inputFarDelta - samplingDelta / 648) *
    Probability.eventProb inputEvent
  let carrier : ℝ := ((Aalg + 2 * Fintype.card F : ℕ) : ℝ)
  let qProof : ℝ := (proofRepeat : ℝ) / 2
  let qInput : ℝ := (inputRepeat : ℝ) * m * inputLower
  let uniform : ℝ := (Fintype.card F : ℝ) / carrier /
    (inputRepeat + proofRepeat : ℝ) * min qProof qInput
  let lower : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    min
      (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total *
        ((Fintype.card F : ℝ) / (Aalg + Fintype.card F) * (1 / 2 : ℝ)))
      (((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total * inputLower)
  have hF : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hsum : 0 < (inputRepeat + proofRepeat : ℝ) := by
    exact_mod_cast (show 0 < inputRepeat + proofRepeat by omega)
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have htotal : 0 < (total : ℝ) := by
    dsimp [total, weightedQueryCount]
    exact_mod_cast Nat.mul_pos hQ (by omega : 0 < inputRepeat + proofRepeat)
  have hinput_nonneg : 0 ≤ Probability.eventProb inputEvent :=
    Probability.eventProb_nonneg _
  have hinput_half : Probability.eventProb inputEvent ≤ (1 / 2 : ℝ) := by
    rw [eventProb_inputLocationEvent_eq_card_ratio inputPoint hinj]
    simp only [Fintype.card_fin, Fintype.card_fun, pow_one]
    have htwo : 2 * n ≤ Fintype.card F := by omega
    have htwo' : (2 * n : ℝ) ≤ Fintype.card F := by exact_mod_cast htwo
    apply (div_le_iff₀ hF).2
    nlinarith
  have hglobal : inputFarDelta * Probability.eventProb inputEvent ≤
      Probability.eventProb mismatchEvent := by
    simpa [inputEvent, mismatchEvent] using
      (commonTwoIndexInputFar_globalMismatchDensity basis hBf hB hh4 X W
        inputFarDelta (fun x => A x) hinput)
  have hsub : ∀ x, mismatchEvent x → inputEvent x := by
    intro x hx
    exact commonTwoIndexInputMismatchEvent_le_inputLocationEvent
      basis hBf hB hh4 X W (fun x => A x) hx
  have hmis_le : Probability.eventProb mismatchEvent ≤ Probability.eventProb inputEvent :=
    Probability.eventProb_mono hsub
  have hmargin_nonneg : 0 ≤ m := by
    simpa [m, inputEvent, mismatchEvent] using
      (claim85_margin_bounds
        (inputFarDelta := inputFarDelta) (samplingDelta := samplingDelta)
        (inputEvent := inputEvent) (mismatchEvent := mismatchEvent) (good := good)
        hglobal hinput_nonneg hinput_half hmis_le hgood hsamplingDelta hinput_lt
        hinput_le_one).1
  have hmp : m ≤ Probability.eventProb mismatchEvent - samplingDelta / 648 *
      Probability.eventProb inputEvent := by
    simpa [m, inputEvent, mismatchEvent] using
      (claim85_margin_bounds
        (inputFarDelta := inputFarDelta) (samplingDelta := samplingDelta)
        (inputEvent := inputEvent) (mismatchEvent := mismatchEvent) (good := good)
        hglobal hinput_nonneg hinput_half hmis_le hgood hsamplingDelta hinput_lt
        hinput_le_one).2.1
  have hqInput : 0 ≤ qInput := by
    dsimp [qInput, inputLower]
    have hinputLower : 0 ≤ inputFarDelta - samplingDelta / 324 := by
      nlinarith [hsamplingDelta, hinput_lt]
    exact mul_nonneg (mul_nonneg (by positivity) hmargin_nonneg) hinputLower
  have hinputLower : 0 ≤ inputLower := by
    dsimp [inputLower]
    nlinarith [hsamplingDelta, hinput_lt]
  have hqProof : 0 ≤ qProof := by
    dsimp [qProof]
    positivity
  have hcarrier : 0 < carrier := by
    dsimp [carrier]
    positivity
  have hpoint_good : ∀ R, good R → uniform ≤ lower R := by
    intro R hR
    dsimp [lower]
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot (commonTwoIndexLayerPos X) R
    let I := proximityInputSlot direction pivot rX.lowLine inputPoint
    let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
    let : Fintype I := by
      letI : Finite I := Finite.of_injective
        (proximityInputWitness (direction := direction) (pivot := pivot)
          (line := rX.lowLine) (assignmentPoint := inputPoint))
        (proximityInputWitness_injective hinj)
      exact Fintype.ofFinite _
    have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
      dsimp [N, M, inputPoint, rX]
      exact shortQuerySlot_instance_repeat_to_common hXle
        inputPoint hinj direction pivot rX
    have hNpos : 0 < N := by
      dsimp [N]
      exact shortQuerySlotOfRandom_card_pos inputPoint hinj direction pivot rX
    have hNbound : N ≤ Aalg + 2 * Fintype.card F := by
      dsimp [N, Aalg]
      exact shortQuerySlotOfRandom_card_le inputPoint hinj direction pivot rX
    have hIcard := commonTwoIndex_weightedInputCarrier_card
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat)
      basis hh4 hBf hB hGateCardCommon hbits direction pivot X R
    have hPcard := commonTwoIndex_weightedProofCarrier_card
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat)
      basis hh4 hBf hB hGateCardCommon hbits direction pivot X R
    have hdensity_eq := finiteFieldLineEventDensity_inputMismatch_eq_card_ratio
      rX.lowLine (hdir rX.lowLine) inputPoint hinj W
        (commonTwoIndexCorrectedInputWord basis hh4 X hXf (fun x => A x))
    have hdensity : m ≤ finiteFieldLineEventDensity
        (inputMismatchEvent inputPoint W
          (commonTwoIndexCorrectedInputWord basis hh4 X hXf (fun x => A x)))
        direction (rX.lowLine.1, rX.lowLine.2.1) := by
      have hR' : commonTwoIndexClaim85Good
          (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
          (repairDegree := repairDegree) basis hh4 hBf hB X W (fun x => A x)
          assignment direction pivot R := by
        simpa [good] using hR
      have hline := commonTwoIndex_claim85_density_ge_marginP_of_good
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (repairDegree := repairDegree) basis hh4 hBf hB direction pivot X W
        (fun x => A x) assignment R hR'
      have hline' : Probability.eventProb mismatchEvent - samplingDelta / 648 *
          Probability.eventProb inputEvent ≤
          finiteFieldLineEventDensity
            (inputMismatchEvent inputPoint W
              (commonTwoIndexCorrectedInputWord basis hh4 X hXf (fun x => A x)))
            direction (rX.lowLine.1, rX.lowLine.2.1) := by
        change commonTwoIndexClaim85MarginP
            (samplingDelta := samplingDelta) basis hBf hB hh4 X W (fun x => A x) ≤
          commonTwoIndexClaim85Density basis hBf hB hh4 direction pivot X W
            (fun x => A x) R at hline
        change Probability.eventProb mismatchEvent - samplingDelta / 648 *
            Probability.eventProb inputEvent ≤
          finiteFieldLineEventDensity
            (inputMismatchEvent inputPoint W
              (commonTwoIndexCorrectedInputWord basis hh4 X hXf (fun x => A x)))
            direction (rX.lowLine.1, rX.lowLine.2.1) at hline
        exact hline
      exact hmp.trans hline'
    have hIlower : (Fintype.card F : ℝ) * m ≤ (Nat.card I : ℝ) := by
      let mismatch : Finset I := Finset.univ.filter (fun i : I =>
        W i.1 ≠ (commonTwoIndexCorrectedInputWord basis hh4 X hXf
          (fun x => A x)) i.1)
      have hfilter : mismatch.card ≤ Fintype.card I := by
        dsimp [mismatch]
        calc
          (Finset.univ.filter (fun i : I =>
              W i.1 ≠ (commonTwoIndexCorrectedInputWord basis hh4 X hXf
                (fun x => A x)) i.1)).card ≤ (Finset.univ : Finset I).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          _ = Fintype.card I := by simp
      have hratio : finiteFieldLineEventDensity
          (inputMismatchEvent inputPoint W
            (commonTwoIndexCorrectedInputWord basis hh4 X hXf (fun x => A x)))
          direction (rX.lowLine.1, rX.lowLine.2.1) =
          (mismatch.card : ℝ) / (Fintype.card F : ℝ) := by
        simpa [mismatch, I] using hdensity_eq
      have hmdensity : m ≤ (mismatch.card : ℝ) / (Fintype.card F : ℝ) := by
        exact hdensity.trans_eq hratio
      have hmul := mul_le_mul_of_nonneg_left hmdensity (le_of_lt hF)
      have hcard : (mismatch.card : ℝ) ≤ (Nat.card I : ℝ) := by
        have hcardNat : mismatch.card ≤ Nat.card I := by
          simpa only [Nat.card_eq_fintype_card] using hfilter
        exact_mod_cast hcardNat
      calc
        (Fintype.card F : ℝ) * m ≤
            (Fintype.card F : ℝ) * ((mismatch.card : ℝ) /
              (Fintype.card F : ℝ)) := hmul
        _ = (mismatch.card : ℝ) := by
          rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hF)]
        _ ≤ (Nat.card I : ℝ) := hcard
    have hPcard' :
        (weightedProofCarrier (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R).card =
          proofRepeat * factorialQueryRepeat M N * (Aalg + Fintype.card F) := by
      change (weightedProofCarrier (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V X R).card =
        proofRepeat * factorialQueryRepeat M N * (Aalg + Fintype.card F) at hPcard
      exact hPcard
    have hIcard' :
        (weightedInputCarrier (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R).card =
          inputRepeat * factorialQueryRepeat M N * Nat.card I := by
      change (weightedInputCarrier (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V X R).card =
        inputRepeat * factorialQueryRepeat M N * Nat.card I at hIcard
      exact hIcard
    have hcarrierLower := weightedCarrier_min_lower_of_card_bounds
      (fieldCard := Fintype.card F) (algebraicCard := Aalg) (queryCard := N)
      (queryCount := factorialQueryCount M) (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) (repeatCount := factorialQueryRepeat M N)
      (proofCard := (weightedProofCarrier (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V X R).card)
      (inputCard := (weightedInputCarrier (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V X R).card)
      (inputSlotCard := Nat.card I) (m := m) (inputLower := inputLower)
      (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F))
      hNpos hNbound (by omega) (by exact Nat.factorial_pos _)
      hRepeat hPcard' hIcard' hinputLower hmargin_nonneg hIlower
    dsimp [uniform, qProof, qInput, carrier, total, weightedQueryCount]
    simpa only [Nat.cast_add, Nat.cast_mul] using hcarrierLower
  have hpoint : ∀ R, (if good R then uniform else 0) ≤
      (if good R then lower R else 0) := by
    intro R
    by_cases hR : good R
    · simp only [ite_eq_left hR]
      exact hpoint_good R hR
    · simp [hR]
  have hmasked : Probability.avg (fun R => if good R then uniform else 0) ≤
      Probability.avg (fun R => if good R then lower R else 0) := Probability.avg_le_avg hpoint
  have hindicator : Probability.avg (fun R => if good R then 1 else 0) =
      Probability.eventProb good := by
    rfl
  have havguniform : Probability.avg (fun R => if good R then uniform else 0) =
      uniform * Probability.eventProb good := by
    calc
      Probability.avg (fun R => if good R then uniform else 0) =
          Probability.avg (fun R => uniform * (if good R then 1 else 0)) := by
        apply congrArg Probability.avg
        funext R
        by_cases hR : good R <;> simp [hR]
      _ = uniform * Probability.avg (fun R => if good R then 1 else 0) := by
        rw [Probability.avg_mul_left]
      _ = uniform * Probability.eventProb good := by rw [hindicator]
  have huniform_nonneg : 0 ≤ uniform := by
    dsimp [uniform]
    positivity
  calc
    uniform * (1 - samplingDelta / 3) ≤ uniform * Probability.eventProb good := by
      exact mul_le_mul_of_nonneg_left hgood huniform_nonneg
    _ = Probability.avg (fun R => if good R then uniform else 0) := havguniform.symm
    _ ≤ Probability.avg (fun R => if good R then lower R else 0) := hmasked

/-- Claim 8.5 for the exact weighted verifier, averaged: under the hypotheses of
`commonTwoIndex_goodLine_exactWeightedDistance_avg_ge` and
`commonTwoIndex_goodLine_exactWeightedCarrier_avg_ge`, the expected exact weighted distance to
acceptance is at least `uniform · (1 - samplingDelta / 3)`. -/
theorem commonTwoIndex_goodLine_exactWeightedDistance_avg_lower
    {n B f answerBits assignmentDegree constraintDegree degreeBound repairDegree
      inputRepeat proofRepeat : ℕ}
    {samplingDelta inputFarDelta : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hn : 0 < n)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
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
    (hdecode : ∀ x s,
      fieldSymbolDecode (F := F)
        (commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE (inputPadded_proofOracleLength_le_common X
            (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s)))) =
        some (bundledFieldOracle assignment constraint x s))
    (hinputZ : ∀ i, eccBoolToFinTwo (binaryExtractInput z i) = W i)
    (hdegree : degreeBound ≤ repairDegree)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hinput : commonTwoIndexInputFar basis hh4 X
      ((commonTwoIndexRouteDimension_le X hB).trans hBf) W inputFarDelta
      (commonTwoIndexLayerPos X)
      (fun x => A x))
    (hsamplingDelta : 0 < samplingDelta)
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hgood : 1 - samplingDelta / 3 ≤
      Probability.eventProb (commonTwoIndexClaim85Good
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (repairDegree := repairDegree)
        basis hh4 hBf hB X W A assignment direction pivot)) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let inputPoint : Fin n → (Fin 1 → F) :=
      commonTwoIndexInputPoint basis hBf hB X
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)))
    let good : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → Prop :=
      commonTwoIndexClaim85Good
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (repairDegree := repairDegree)
        basis hh4 hBf hB X W A assignment direction pivot
    letI : DecidablePred good := fun _ => Classical.propDecidable _
    let inputLower : ℝ := inputFarDelta - samplingDelta / 324
    let m : ℝ := (inputFarDelta - samplingDelta / 648) *
      Probability.eventProb (inputLocationEvent inputPoint)
    let carrier : ℝ := ((Aalg + 2 * Fintype.card F : ℕ) : ℝ)
    let uniform : ℝ :=
      (Fintype.card F : ℝ) / carrier /
        (inputRepeat + proofRepeat : ℝ) *
        min ((proofRepeat : ℝ) / 2)
          ((inputRepeat : ℝ) * m * inputLower)
    uniform * (1 - samplingDelta / 3) ≤
      Probability.avg (fun R =>
        RobustLTC.distanceToCode
          {w | exactWeightedAcceptLocal V
            hn
            (by
              rw [proofOracleLength_eq]
              have hBpos : 0 < B := by
                exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
              positivity)
            hInput hProof X R w}
          (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R
            (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R))) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let V := symbolQueryLift
    (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
  let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2)))
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
  let good : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → Prop :=
    commonTwoIndexClaim85Good
      (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (repairDegree := repairDegree)
      basis hh4 hBf hB X W A assignment direction pivot
  let inputLower : ℝ := inputFarDelta - samplingDelta / 324
  let lower : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    min
      (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total *
        ((Fintype.card F : ℝ) / (Aalg + Fintype.card F) * (1 / 2 : ℝ)))
      (((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total * inputLower)
  let m : ℝ := (inputFarDelta - samplingDelta / 648) *
    Probability.eventProb (inputLocationEvent inputPoint)
  let carrier : ℝ := ((Aalg + 2 * Fintype.card F : ℕ) : ℝ)
  let uniform : ℝ :=
    (Fintype.card F : ℝ) / carrier /
      (inputRepeat + proofRepeat : ℝ) *
      min ((proofRepeat : ℝ) / 2)
        ((inputRepeat : ℝ) * m * inputLower)
  let : DecidablePred good := fun R => Classical.propDecidable _
  have hcarrier := commonTwoIndex_goodLine_exactWeightedCarrier_avg_ge
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) (repairDegree := repairDegree)
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
    basis hh4 hBf hB hGateCardCommon hbits direction pivot hn hInput hProof X W
    assignment A hinput hsamplingDelta hinput_lt hinput_le_one hdir hgood
  have hdistance := commonTwoIndex_goodLine_exactWeightedDistance_avg_ge
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) (repairDegree := repairDegree)
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
    basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard hn hInput hProof
    X W z assignment constraint A hdecode hinputZ hdegree hdir
  calc
    uniform * (1 - samplingDelta / 3) ≤
        Probability.avg (fun R => if good R then lower R else 0) := by
      simpa only [uniform, carrier, m, lower, inputLower, total, M, V, Aalg,
        D, hX, Nat.cast_add, Nat.cast_mul] using hcarrier
    _ ≤ Probability.avg (fun R =>
        RobustLTC.distanceToCode
          {w | exactWeightedAcceptLocal V
            hn
            (by
              rw [proofOracleLength_eq]
              have hF : 0 < Fintype.card F := Fintype.card_pos
              have hBpos : 0 < B := by
                exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
              positivity)
            hInput hProof X R w}
          (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R
            (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R))) := by
      simpa only [lower, inputLower, total, M, V, Aalg, D, hX,
        Nat.cast_add, Nat.cast_mul] using hdistance

end
end
end PCP.BGHSV04
