import PCP.BGHSV04.Common.Binary.Claim85
import PCP.BGHSV04.Common.ExactWeightedAggregate

/-!
# Claim 8.5 averaged over the common random carrier

This file averages the Claim 8.5 proximity bound of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan,
*Robust PCPs of Proximity*, over the random strings of the common two-index verifier: first the
weighted proximity distance (`commonTwoIndex_claim85_weightedProximity_avg_lower`), then the
explicit weighted distance and the binary local distance of the verifier
(`commonTwoIndex_claim85_binaryDistance_avg_lower`). It defines the average binary distance
`commonTwoIndex_binaryDistance` and the robustness threshold
`commonTwoIndex_binaryRobustThreshold`, the minimum of six thresholds, one for each case of the
soundness analysis, and proves the binary robustness bound
`commonTwoIndex_binaryOracle_robust_compact_of_claim85`.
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

/-- The averaged Claim 8.5 bound from the margins: if `0 ≤ M ≤ P`, `M ≤ 1 / 2`, and a
`1 - samplingDelta / 3` fraction of random strings is good, then
`commonTwoIndexClaim85WeightedProximityAvgStatement` holds. -/
theorem commonTwoIndex_claim85_weightedProximity_avg_lower_of_margins
    {n B f answerBits degreeBound repairDegree : ℕ}
    {samplingDelta inputFarDelta : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcardField : Fintype.card F ≤ 2 ^ answerBits)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (assignment : commonTwoIndexLayerIndex X → (Fin 1 → F) → F)
    (constraint : commonTwoIndexLayerIndex X → Fin 2 → Fin 2 →
      (Fin 1 → F) → F)
    (A : commonTwoIndexLayerIndex X → MvPolynomial (Fin 1) F)
    (hinputZ : ∀ i, eccBoolToFinTwo (binaryExtractInput z i) = W i)
    (hencode : ∀ x s,
      fieldSymbolEncode hcardField (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s))))
    (hdegree : degreeBound ≤ repairDegree)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hmarginM_nonneg : 0 ≤ commonTwoIndexClaim85MarginM (F := F)
      (inputFarDelta := inputFarDelta) (samplingDelta := samplingDelta)
      basis hBf hB X)
    (hmarginMP : commonTwoIndexClaim85MarginM (F := F)
      (inputFarDelta := inputFarDelta) (samplingDelta := samplingDelta)
      basis hBf hB X ≤ commonTwoIndexClaim85MarginP (F := F)
        (samplingDelta := samplingDelta) basis hBf hB hh4 X W A)
    (hmarginM_half : commonTwoIndexClaim85MarginM (F := F)
      (inputFarDelta := inputFarDelta) (samplingDelta := samplingDelta)
      basis hBf hB X ≤ (1 / 2 : ℝ))
    (hgood : 1 - samplingDelta / 3 ≤
      Probability.eventProb (commonTwoIndexClaim85Good
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot)) :
    commonTwoIndexClaim85WeightedProximityAvgStatement
      (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (degreeBound := degreeBound) (F := F) basis hh4 hBf hB hbits
      direction pivot X z := by
  classical
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let inputEvent := inputLocationEvent inputPoint
  let mismatchEvent :=
    commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A
  let good : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → Prop :=
    commonTwoIndexClaim85Good
      (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot
  let density : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ :=
    commonTwoIndexClaim85Density basis hBf hB hh4 direction pivot X W A
  let algebraicCard := commonTwoIndexClaim85AlgebraicCard (F := F) X
  let queryCard : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℕ :=
    fun R => commonTwoIndexClaim85QueryCard (F := F) basis hBf hB direction pivot X R
  let p := Probability.eventProb mismatchEvent - samplingDelta / 648 * Probability.eventProb inputEvent
  let m := (inputFarDelta - samplingDelta / 648) * Probability.eventProb inputEvent
  have hm' : 0 ≤ m := by
    change 0 ≤ commonTwoIndexClaim85MarginM (F := F)
      (inputFarDelta := inputFarDelta) (samplingDelta := samplingDelta)
      basis hBf hB X
    exact hmarginM_nonneg
  have hmp' : m ≤ p := by
    change commonTwoIndexClaim85MarginM (F := F)
        (inputFarDelta := inputFarDelta) (samplingDelta := samplingDelta)
        basis hBf hB X ≤
      commonTwoIndexClaim85MarginP (F := F)
        (samplingDelta := samplingDelta) basis hBf hB hh4 X W A
    exact hmarginMP
  have hmhalf' : m ≤ (1 / 2 : ℝ) := by
    change commonTwoIndexClaim85MarginM (F := F)
        (inputFarDelta := inputFarDelta) (samplingDelta := samplingDelta)
        basis hBf hB X ≤ (1 / 2 : ℝ)
    exact hmarginM_half
  have hgood' : 1 - samplingDelta / 3 ≤ Probability.eventProb good := by
    change 1 - samplingDelta / 3 ≤
      Probability.eventProb (commonTwoIndexClaim85Good
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot)
    exact hgood
  have hfield : 0 < Fintype.card F := Fintype.card_pos
  have hquery : ∀ R, 0 < queryCard R := by
    intro R
    simpa [queryCard] using (commonTwoIndex_claim85_queryCard_bounds
      basis hBf hB direction pivot X R).1
  have hbound : ∀ R, queryCard R ≤ 2 * Fintype.card F := by
    intro R
    simpa [queryCard] using (commonTwoIndex_claim85_queryCard_bounds
      basis hBf hB direction pivot X R).2
  have hdist : ∀ R, 0 ≤ commonTwoIndexProximityDistance
      (degreeBound := degreeBound) basis hh4 hBf hB hbits direction pivot X z R := by
    intro R
    simp [commonTwoIndexProximityDistance, distanceToCode_nonneg]
  have hline : ∀ R, good R →
      commonTwoIndexClaim85LineMin basis hh4 hBf hB direction pivot X W A R ≤
        commonTwoIndexProximityDistance
          (degreeBound := degreeBound) basis hh4 hBf hB hbits direction pivot X z R := by
    intro R hR
    have hlineR := commonTwoIndex_claim85_line_min_bound_of_good
      (degreeBound := degreeBound) (repairDegree := repairDegree)
      (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      basis hh4 hBf hB hbits direction pivot hcardField X W z assignment constraint A R
      hinputZ hencode hdegree hdir (by
        simpa [good, commonTwoIndexClaim85Good] using hR)
    exact hlineR
  have hBpos : 0 < B := by
    exact (Nat.clog_pos (by omega) (by omega)).trans_le hB
  have h5B : 0 < 5 * B := by omega
  let : Nonempty (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :=
    algebraicTestRandom_zero_nonempty pivot h5B
  have havg := avg_queryCard_mul_distance_ge_of_good
    (fieldCard := Fintype.card F) (algebraicCard := algebraicCard)
    (queryCard := queryCard) (distance := fun R =>
      commonTwoIndexProximityDistance
        (degreeBound := degreeBound) basis hh4 hBf hB hbits direction pivot X z R)
    (good := good) (p := 1 - samplingDelta / 3) (m := m)
    hfield hquery hbound hdist
    (by
      intro R hR
      have hR' := commonTwoIndex_claim85_density_ge_marginP_of_good
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (repairDegree := repairDegree) basis hh4 hBf hB direction pivot X W A assignment R
        (by simpa [good] using hR)
      have hm_density : m ≤ density R := hmp'.trans hR'
      have hleft :
          (Fintype.card F : ℝ) / (queryCard R : ℝ) * m ≤
            (Fintype.card F : ℝ) / (queryCard R : ℝ) * density R :=
        mul_le_mul_of_nonneg_left hm_density (by positivity)
      have hright :
          (Fintype.card F : ℝ) / (queryCard R : ℝ) * m ≤
            (Fintype.card F : ℝ) / (queryCard R : ℝ) * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hmhalf' (by positivity)
      apply (le_min hleft hright).trans
      change commonTwoIndexClaim85LineMin basis hh4 hBf hB direction pivot X W A R ≤
        commonTwoIndexProximityDistance
          (degreeBound := degreeBound) basis hh4 hBf hB hbits direction pivot X z R
      exact hline R hR)
    hm' hgood'
  change (Fintype.card F : ℝ) * (1 - samplingDelta / 3) *
      ((inputFarDelta - samplingDelta / 648) * Probability.eventProb inputEvent) ≤
    ((algebraicCard + 2 * Fintype.card F : ℕ) : ℝ) *
      Probability.avg (fun R =>
        (queryCard R : ℝ) /
          ((algebraicCard + queryCard R : ℕ) : ℝ) *
          commonTwoIndexProximityDistance
            (degreeBound := degreeBound) basis hh4 hBf hB hbits direction pivot X z R)
  simpa only [p, m] using havg

/-- The averaged Claim 8.5 bound when `W` is `inputFarDelta`-far from the input encoded by `A`
and a `1 - samplingDelta / 3` fraction of random strings is good. -/
theorem commonTwoIndex_claim85_weightedProximity_avg_lower_of_good
    {n B f answerBits degreeBound repairDegree : ℕ}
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
    (hcardField : Fintype.card F ≤ 2 ^ answerBits)
    (hn : 0 < n)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (assignment : commonTwoIndexLayerIndex X → (Fin 1 → F) → F)
    (constraint : commonTwoIndexLayerIndex X → Fin 2 → Fin 2 →
      (Fin 1 → F) → F)
    (A : commonTwoIndexLayerIndex X → MvPolynomial (Fin 1) F)
    (hinputZ : ∀ i, eccBoolToFinTwo (binaryExtractInput z i) = W i)
    (hencode : ∀ x s,
      fieldSymbolEncode hcardField (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s))))
    (hdegree : degreeBound ≤ repairDegree)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsamplingDelta : 0 < samplingDelta)
    (hinput : commonTwoIndexInputFar basis hh4 X
      ((commonTwoIndexRouteDimension_le X hB).trans hBf) W inputFarDelta
      (commonTwoIndexLayerPos X) A)
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hgood : 1 - samplingDelta / 3 ≤
      Probability.eventProb (commonTwoIndexClaim85Good
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot)) :
    commonTwoIndexClaim85WeightedProximityAvgStatement
      (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (degreeBound := degreeBound) (F := F) basis hh4 hBf hB hbits
      direction pivot X z := by
  classical
  let hX := RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let inputEvent := inputLocationEvent inputPoint
  let mismatchEvent :=
    commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A
  let goodLine : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → Prop :=
    commonTwoIndexClaim85GoodLine (samplingDelta := samplingDelta)
      (inputFarDelta := inputFarDelta) (repairDegree := repairDegree)
      basis hh4 hBf hB X W A assignment direction pivot
  let good : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → Prop :=
    commonTwoIndexClaim85Good
      (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot
  let density : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ :=
    commonTwoIndexClaim85Density basis hBf hB hh4 direction pivot X W A
  let algebraicCard := commonTwoIndexClaim85AlgebraicCard (F := F) X
  let queryCard : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℕ :=
    fun R => commonTwoIndexClaim85QueryCard (F := F) basis hBf hB direction pivot X R
  let p := Probability.eventProb mismatchEvent - samplingDelta / 648 * Probability.eventProb inputEvent
  let m := (inputFarDelta - samplingDelta / 648) * Probability.eventProb inputEvent
  have hgood' : 1 - samplingDelta / 3 ≤ Probability.eventProb good := by
    exact hgood
  have hglobal : inputFarDelta * Probability.eventProb inputEvent ≤
      Probability.eventProb mismatchEvent := by
    simpa [inputEvent, mismatchEvent] using
      (commonTwoIndexInputFar_globalMismatchDensity basis hBf hB hh4 X W
        inputFarDelta A hinput)
  have hinput_nonneg : 0 ≤ Probability.eventProb inputEvent :=
    Probability.eventProb_nonneg _
  have hinput_half : Probability.eventProb inputEvent ≤ (1 / 2 : ℝ) := by
    rw [eventProb_inputLocationEvent_eq_card_ratio inputPoint hinj]
    simp only [Fintype.card_fin, Fintype.card_fun, Nat.zero_add, pow_one]
    have hfield : 0 < Fintype.card F := by
      exact Nat.zero_lt_of_lt (by omega : 0 < Fintype.card F)
    have htwo : 2 * n ≤ Fintype.card F := by omega
    have htwo' : (2 * n : ℝ) ≤ Fintype.card F := by exact_mod_cast htwo
    have hfield' : (0 : ℝ) < Fintype.card F := by exact_mod_cast hfield
    apply (div_le_iff₀ hfield').2
    nlinarith
  have hsub : ∀ x, mismatchEvent x → inputEvent x := by
    intro x hx
    exact commonTwoIndexInputMismatchEvent_le_inputLocationEvent
      basis hBf hB hh4 X W A hx
  have hmis_le : Probability.eventProb mismatchEvent ≤ Probability.eventProb inputEvent := by
    exact Probability.eventProb_mono hsub
  have hmargin : 0 ≤ m ∧ m ≤ p ∧ m ≤ (1 / 2 : ℝ) ∧ p ≤ Probability.eventProb good := by
    simpa [p, m] using (claim85_margin_bounds
      (inputFarDelta := inputFarDelta) (samplingDelta := samplingDelta)
      (inputEvent := inputEvent) (mismatchEvent := mismatchEvent) (good := good)
      hglobal hinput_nonneg hinput_half hmis_le hgood' hsamplingDelta hinput_lt
      hinput_le_one)
  exact commonTwoIndex_claim85_weightedProximity_avg_lower_of_margins
    basis hh4 hBf hB hbits direction pivot hcardField X W z assignment constraint A
    hinputZ hencode hdegree hdir
    (hmarginM_nonneg := hmargin.1)
    (hmarginMP := hmargin.2.1)
    (hmarginM_half := hmargin.2.2.1)
    (hgood := hgood)

/-- The averaged Claim 8.5 proximity bound for the common verifier: when the input `W` carried by
`z` is `inputFarDelta`-far from the inputs encoded by the low-degree polynomial `A` close to the
first assignment layer, and the parameters satisfy the sampling conditions for a
`lambda`-biased direction set, `commonTwoIndexClaim85WeightedProximityAvgStatement` holds. -/
theorem commonTwoIndex_claim85_weightedProximity_avg_lower
    {n B f answerBits degreeBound repairDegree : ℕ}
    {ε samplingDelta inputFarDelta lambda : ℝ}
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
    (hcardField : Fintype.card F ≤ 2 ^ answerBits)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
    (hn : 0 < n)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (assignment : commonTwoIndexLayerIndex X → (Fin 1 → F) → F)
    (constraint : commonTwoIndexLayerIndex X → Fin 2 → Fin 2 →
      (Fin 1 → F) → F)
    (A : commonTwoIndexLayerIndex X → MvPolynomial (Fin 1) F)
    (hinputZ : ∀ i, eccBoolToFinTwo (binaryExtractInput z i) = W i)
    (hencode : ∀ x s,
      fieldSymbolEncode hcardField (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s))))
    (hdegree : degreeBound ≤ repairDegree)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hdegreeA : (A ⟨0, commonTwoIndexLayerPos X⟩).totalDegree ≤ repairDegree)
    (hcloseA : relativeDistance (assignment ⟨0, commonTwoIndexLayerPos X⟩)
      (fun x => MvPolynomial.eval x (A ⟨0, commonTwoIndexLayerPos X⟩)) < 8 * ε)
    (hinput : commonTwoIndexInputFar basis hh4 X
      ((commonTwoIndexRouteDimension_le X hB).trans hBf) W inputFarDelta
      (commonTwoIndexLayerPos X) A)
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
    commonTwoIndexClaim85WeightedProximityAvgStatement
      (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (degreeBound := degreeBound) (F := F) basis hh4 hBf hB hbits
      direction pivot X z := by
  classical
  have hBpos : 0 < B := by
    exact (Nat.clog_pos (by omega) (by omega)).trans_le hB
  have h5B : 0 < 5 * B := by omega
  have hdirY : ∀ y : Y, direction y ≠ 0 :=
    commonTwoIndex_direction_ne_zero_of_pivot direction pivot hdir
  have hrepairGood : 1 - samplingDelta / 3 ≤
      Probability.eventProb (fun s =>
        commonTwoIndexClaim85GoodLine (samplingDelta := samplingDelta)
          (inputFarDelta := inputFarDelta) (repairDegree := repairDegree)
          basis hh4 hBf hB X W A assignment direction
          (nonzeroDirectionPivot (F := F) direction hdirY) s) := by
    convert (commonTwoIndex_claim85_repair_event_with_mismatch_density
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (lambda := lambda) basis hh4 hBf hB hn X W A assignment direction hdirY hsmall
      hlambda hsamplingDelta hdegreeA hcloseA hinput hε hinput_lt hinput_le_one
      hdegree_param hcardRepair hparam hproof_param) using 1
    congr 1
  have hgoodLine := commonTwoIndex_claim85_good_line_probability_of_pivot
    (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
    (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot hdirY
    hrepairGood
  have hgood : 1 - samplingDelta / 3 ≤
      Probability.eventProb (commonTwoIndexClaim85Good
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot) := by
    change 1 - samplingDelta / 3 ≤
      Probability.eventProb (fun R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot =>
        commonTwoIndexClaim85GoodLine (samplingDelta := samplingDelta)
          (inputFarDelta := inputFarDelta) (repairDegree := repairDegree)
          basis hh4 hBf hB X W A assignment direction pivot R.lowLine)
    exact commonTwoIndex_claim85_good_random_probability
      (L := 5 * B) (H := 2 ^ B) (samplingDelta := samplingDelta)
      h5B pivot (fun s =>
        commonTwoIndexClaim85GoodLine (samplingDelta := samplingDelta)
          (inputFarDelta := inputFarDelta) (repairDegree := repairDegree)
          basis hh4 hBf hB X W A assignment direction pivot s) hgoodLine
  exact commonTwoIndex_claim85_weightedProximity_avg_lower_of_good
    basis hh4 hBf hB hGateCardCommon hbits direction pivot hcardField hn X W z
    assignment constraint A hinputZ hencode hdegree hdir hsamplingDelta
    hinput hinput_lt hinput_le_one hgood

/-- The explicit weighted distance of the common verifier's view is at least the proximity share
times the proximity distance. -/
theorem commonTwoIndex_explicitWeightedDistance_ge_proximity
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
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
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    (commonTwoIndexClaim85QueryCard (F := F) basis hBf hB direction pivot X R : ℝ) /
        ((commonTwoIndexClaim85AlgebraicCard (F := F) X +
          commonTwoIndexClaim85QueryCard (F := F) basis hBf hB direction pivot X R : ℕ) : ℝ) *
        commonTwoIndexProximityDistance
          (degreeBound := degreeBound) basis hh4 hBf hB hbits direction pivot X z R ≤
      commonTwoIndexExplicitWeightedDistance
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot X
        (commonTwoIndexDecodedFieldProof hbits z) R := by
  classical
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let inputLocal : Fin n → Fin (2 ^ answerBits) := fun i =>
    commonTwoIndexDecodedFieldProof hbits z
      (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
        (Fin.castAdd (proofOracleLength F (5 * hX) 1) i))
  let proofLocal : Fin (proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) := fun j =>
    commonTwoIndexDecodedFieldProof hbits z
      (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
        (Fin.natAdd n j))
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let : Fintype (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
    shortProximityQueryFintype direction pivot rX.lowLine inputPoint hinj
  let : DecidableEq (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
    shortProximityQueryDecidableEq direction pivot rX.lowLine inputPoint
  let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F :=
    structuredHNodes basis hXf
  let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
    fun j => wrappedDeBruijnLayerSuccessor hlX j
  let gamma₀ : Fin (5 * hX) → (Fin (0 + 1) → F) → (Fin (0 + 1) → F) :=
    fun _ x => x
  let gamma₁ : Fin (5 * hX) → (Fin (0 + 1) → F) → (Fin (0 + 1) → F) :=
    fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
  have hprox := explicitShortQueryWeightedDistance_ge_proximityDistance
    (l := 5 * hX) (H := Fintype.card (Fin hX → ZMod 2)) (K := n)
    (f := f) (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound)
    basis hh4 inputPoint hinj hbits direction pivot edgeRule₀ edgeRule₁
    hlX nodes nextLayer gamma₀ gamma₁ rX
    inputLocal proofLocal
  dsimp [commonTwoIndexProximityDistance, commonTwoIndexExplicitWeightedDistance,
    commonTwoIndexClaim85QueryCard, commonTwoIndexClaim85AlgebraicCard]
  simpa [D, hX, hXle, hXf, inputPoint, hinj, inputLocal, proofLocal, rX,
    edgeRule₀, edgeRule₁, nodes, nextLayer, gamma₀, gamma₁,
    commonTwoIndexProximityWord] using hprox

/-- The averaged Claim 8.5 bound for the explicit weighted distance of the common verifier,
under the hypotheses of `commonTwoIndex_claim85_weightedProximity_avg_lower`. -/
theorem commonTwoIndex_claim85_explicitWeightedDistance_avg_lower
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
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcardField : Fintype.card F ≤ 2 ^ answerBits)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
    (hn : 0 < n)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (assignment : commonTwoIndexLayerIndex X → (Fin 1 → F) → F)
    (constraint : commonTwoIndexLayerIndex X → Fin 2 → Fin 2 →
      (Fin 1 → F) → F)
    (A : commonTwoIndexLayerIndex X → MvPolynomial (Fin 1) F)
    (hinputZ : ∀ i, eccBoolToFinTwo (binaryExtractInput z i) = W i)
    (hencode : ∀ x s,
      fieldSymbolEncode hcardField (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s))))
    (hdegree : degreeBound ≤ repairDegree)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hdegreeA : (A ⟨0, commonTwoIndexLayerPos X⟩).totalDegree ≤ repairDegree)
    (hcloseA : relativeDistance (assignment ⟨0, commonTwoIndexLayerPos X⟩)
      (fun x => MvPolynomial.eval x (A ⟨0, commonTwoIndexLayerPos X⟩)) < 8 * ε)
    (hinput : commonTwoIndexInputFar basis hh4 X
      ((commonTwoIndexRouteDimension_le X hB).trans hBf) W inputFarDelta
      (commonTwoIndexLayerPos X) A)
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
    let inputPoint : Fin n → (Fin (0 + 1) → F) :=
      commonTwoIndexInputPoint basis hBf hB X
    let algebraicCard := commonTwoIndexClaim85AlgebraicCard (F := F) X
    (Fintype.card F : ℝ) * (1 - samplingDelta / 3) *
        ((inputFarDelta - samplingDelta / 648) *
          Probability.eventProb (inputLocationEvent inputPoint)) ≤
      ((algebraicCard + 2 * Fintype.card F : ℕ) : ℝ) *
        Probability.avg (fun R =>
          commonTwoIndexExplicitWeightedDistance
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits
              direction pivot X (commonTwoIndexDecodedFieldProof hbits z) R) := by
  classical
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  have hprox := commonTwoIndex_claim85_weightedProximity_avg_lower
    (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
    (lambda := lambda) (degreeBound := degreeBound) (repairDegree := repairDegree)
    basis hh4 hBf hB hGateCardCommon hbits direction pivot hcardField hcardRepair hn X W z
    assignment constraint A hinputZ hencode hdegree hdir hsmall hlambda hsamplingDelta
    hdegreeA hcloseA hinput hε hinput_lt hinput_le_one hdegree_param hparam hproof_param
  have hprox' :
      (Fintype.card F : ℝ) * (1 - samplingDelta / 3) *
          ((inputFarDelta - samplingDelta / 648) *
            Probability.eventProb (inputLocationEvent inputPoint)) ≤
        ((commonTwoIndexClaim85AlgebraicCard (F := F) X + 2 * Fintype.card F : ℕ) : ℝ) *
          Probability.avg (fun R =>
            (commonTwoIndexClaim85QueryCard (F := F) basis hBf hB direction pivot X R : ℝ) /
              ((commonTwoIndexClaim85AlgebraicCard (F := F) X +
                commonTwoIndexClaim85QueryCard (F := F) basis hBf hB direction pivot X R : ℕ) : ℝ) *
              commonTwoIndexProximityDistance
                (degreeBound := degreeBound) basis hh4 hBf hB hbits direction pivot X z R) := by
    change (Fintype.card F : ℝ) * (1 - samplingDelta / 3) *
        ((inputFarDelta - samplingDelta / 648) *
          Probability.eventProb (inputLocationEvent inputPoint)) ≤
      ((commonTwoIndexClaim85AlgebraicCard (F := F) X + 2 * Fintype.card F : ℕ) : ℝ) *
        Probability.avg (fun R =>
          (commonTwoIndexClaim85QueryCard (F := F) basis hBf hB direction pivot X R : ℝ) /
            ((commonTwoIndexClaim85AlgebraicCard (F := F) X +
              commonTwoIndexClaim85QueryCard (F := F) basis hBf hB direction pivot X R : ℕ) : ℝ) *
            commonTwoIndexProximityDistance
              (degreeBound := degreeBound) basis hh4 hBf hB hbits direction pivot X z R) at hprox
    exact hprox
  have havg := Probability.avg_le_avg (fun R =>
    commonTwoIndex_explicitWeightedDistance_ge_proximity
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      X z R)
  have hcarrier : 0 ≤
      ((commonTwoIndexClaim85AlgebraicCard (F := F) X + 2 * Fintype.card F : ℕ) : ℝ) := by
    exact_mod_cast
      (Nat.zero_le (commonTwoIndexClaim85AlgebraicCard (F := F) X + 2 * Fintype.card F))
  change (Fintype.card F : ℝ) * (1 - samplingDelta / 3) *
      ((inputFarDelta - samplingDelta / 648) *
        Probability.eventProb (inputLocationEvent inputPoint)) ≤
    ((commonTwoIndexClaim85AlgebraicCard (F := F) X + 2 * Fintype.card F : ℕ) : ℝ) *
      Probability.avg (fun R =>
        commonTwoIndexExplicitWeightedDistance
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
            X (commonTwoIndexDecodedFieldProof hbits z) R)
  exact hprox'.trans (mul_le_mul_of_nonneg_left havg hcarrier)

/-- The averaged Claim 8.5 bound for the binary local distance of the binary lift of the common
verifier: the Spielman robustness factor times the Claim 8.5 lower bound is at most the number of
field queries times the average binary distance to acceptance. -/
theorem commonTwoIndex_claim85_binaryDistance_avg_lower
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
    (hcardField : Fintype.card F ≤ 2 ^ answerBits)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
    (hn : 0 < n)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (assignment : commonTwoIndexLayerIndex X → (Fin 1 → F) → F)
    (constraint : commonTwoIndexLayerIndex X → Fin 2 → Fin 2 →
      (Fin 1 → F) → F)
    (A : commonTwoIndexLayerIndex X → MvPolynomial (Fin 1) F)
    (hinputZ : ∀ i, eccBoolToFinTwo (binaryExtractInput z i) = W i)
    (hencode : ∀ x s,
      fieldSymbolEncode hcardField (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s))))
    (hdegree : degreeBound ≤ repairDegree)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hdegreeA : (A ⟨0, commonTwoIndexLayerPos X⟩).totalDegree ≤ repairDegree)
    (hcloseA : relativeDistance (assignment ⟨0, commonTwoIndexLayerPos X⟩)
      (fun x => MvPolynomial.eval x (A ⟨0, commonTwoIndexLayerPos X⟩)) < 8 * ε)
    (hinput : commonTwoIndexInputFar basis hh4 X
      ((commonTwoIndexRouteDimension_le X hB).trans hBf) W inputFarDelta
      (commonTwoIndexLayerPos X) A)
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
    let hX := RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)
    let carrier : ℝ :=
      ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ)
    let V := commonTwoIndexQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    let MV := symbolQueryLift V hbits
    spielmanRobustFactor answerBits *
        ((Fintype.card F : ℝ) * (1 - samplingDelta / 3) *
          ((inputFarDelta - samplingDelta / 648) *
            Probability.eventProb (inputLocationEvent
              (commonTwoIndexInputPoint basis hBf hB X)))) ≤
      carrier * Probability.avg (fun R => binaryLocalDistToAccept MV hA X z R) := by
  classical
  dsimp
  have hL := commonTwoIndex_claim85_explicitWeightedDistance_avg_lower
    (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
    (lambda := lambda) (assignmentDegree := assignmentDegree)
    (constraintDegree := constraintDegree) (degreeBound := degreeBound)
    (repairDegree := repairDegree)
    basis hh4 hBf hB hGateCardCommon hbits direction pivot hcardField hcardRepair hn X W z
    assignment constraint A hinputZ hencode hdegree hdir hsmall hlambda hsamplingDelta
    hdegreeA hcloseA hinput hε hinput_lt hinput_le_one hdegree_param hparam hproof_param
  have htransfer := commonTwoIndex_binaryWeightedLower_of_lowerBound
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot
    hcardField X z
    ((Fintype.card F : ℝ) * (1 - samplingDelta / 3) *
      ((inputFarDelta - samplingDelta / 648) *
        Probability.eventProb (inputLocationEvent
          (commonTwoIndexInputPoint basis hBf hB X)))) hL
  simpa using htransfer

/-- The average over random strings of the binary local distance to acceptance of the binary lift
of the common verifier on input `X` and binary proof `z`. -/
noncomputable def commonTwoIndex_binaryDistance
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits) (hA : 0 < answerBits)
    (direction : Y → (Fin 1 → F)) (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2) : ℝ :=
  let V := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  Probability.avg (fun R => binaryLocalDistToAccept (symbolQueryLift V hbits) hA X z R)

/-- The robustness threshold of the binary common verifier: the minimum of six thresholds, one for
each case of the soundness analysis (a bad proof, low agreement, the terminal test, the
zero-propagation test, the edge tests, and Claim 8.5 for a far input), each scaled by the
Spielman robustness factor and divided by the number of field queries. -/
noncomputable def commonTwoIndex_binaryRobustThreshold
    {n B answerBits : ℕ} {ε samplingDelta inputFarDelta : ℝ}
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (X : CircuitValueInput n) : ℝ :=
  let hX := RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)
  let carrier :=
    ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ)
  let badThreshold : ℝ := carrier⁻¹ * spielmanRobustFactor answerBits
  let lowThreshold : ℝ :=
    spielmanRobustFactor answerBits * ((Fintype.card F : ℝ) * (8 * ε)) / carrier
  let terminalThreshold : ℝ :=
    spielmanRobustFactor answerBits * ((Fintype.card F : ℝ) * (1 - 9 * ε)) / carrier
  let zeroThreshold : ℝ :=
    spielmanRobustFactor answerBits *
        (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) /
          (5 * B : ℝ) * (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
          (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2)) / carrier
  let edgeThreshold : ℝ :=
    spielmanRobustFactor answerBits *
        ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) *
          (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5)) / carrier
  let claim85Threshold : ℝ :=
    spielmanRobustFactor answerBits *
      ((Fintype.card F : ℝ) * (1 - samplingDelta / 3) *
        ((inputFarDelta - samplingDelta / 648) * ((n : ℝ) / (Fintype.card F : ℝ)))) /
      carrier
  min badThreshold (min lowThreshold
    (min terminalThreshold (min zeroThreshold
      (min edgeThreshold claim85Threshold))))

/-- Binary robustness of the common verifier: if `W` is `inputFarDelta`-far from the Circuit Value
language for the circuit `X` and `z` carries the input `W`, then the average binary distance to
acceptance is at least `commonTwoIndex_binaryRobustThreshold`, under the degree, field-size and
sampling conditions on the parameters. -/
theorem commonTwoIndex_binaryOracle_robust_compact_of_claim85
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
        (answerBits := answerBits) (ε := ε)
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta) X ≤
      commonTwoIndex_binaryDistance (F := F) (Y := Y)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot X z := by
  classical
  let hX := RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)
  let carrier : ℝ :=
    ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ)
  let V := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let MV := symbolQueryLift V hbits
  let binaryDistance : ℝ := Probability.avg (fun R => binaryLocalDistToAccept MV hA X z R)
  let badThreshold : ℝ := carrier⁻¹ * spielmanRobustFactor answerBits
  let lowThreshold : ℝ :=
    spielmanRobustFactor answerBits * ((Fintype.card F : ℝ) * (8 * ε)) / carrier
  let terminalThreshold : ℝ :=
    spielmanRobustFactor answerBits * ((Fintype.card F : ℝ) * (1 - 9 * ε)) / carrier
  let zeroThreshold : ℝ :=
    spielmanRobustFactor answerBits *
        (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) /
          (5 * B : ℝ) * (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
          (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2)) / carrier
  let edgeThreshold : ℝ :=
    spielmanRobustFactor answerBits *
        ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) *
          (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5)) / carrier
  let claim85Threshold : ℝ :=
    spielmanRobustFactor answerBits *
      ((Fintype.card F : ℝ) * (1 - samplingDelta / 3) *
        ((inputFarDelta - samplingDelta / 648) * ((n : ℝ) / (Fintype.card F : ℝ)))) /
      carrier
  let rho : ℝ := commonTwoIndex_binaryRobustThreshold (n := n) (B := B) (F := F)
    (answerBits := answerBits) (ε := ε)
    (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta) X
  change rho ≤ binaryDistance
  have hsplit := commonTwoIndex_binaryOracle_invalid_or_quantitative_compact
    (ε := ε) (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot hcard
    X W inputFarDelta hn hfar z R₀ hdir hresDegree₀ hresDegree₁ hrootConstraint hrootDegreeBound
  have hcarrier : 0 < carrier := by
    dsimp [carrier, hX]
    positivity
  have hbad : rho ≤ badThreshold := by
    dsimp [rho]
    exact min_le_left _ _
  have hlow : rho ≤ lowThreshold := by
    dsimp [rho]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hterminal : rho ≤ terminalThreshold := by
    dsimp [rho]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hzero : rho ≤ zeroThreshold := by
    dsimp [rho]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hedge : rho ≤ edgeThreshold := by
    dsimp [rho]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hclaim : rho ≤ claim85Threshold := by
    dsimp [rho]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _))))
  rcases hsplit with hbadSplit | hvalid
  · rcases hbadSplit with ⟨p, hp, hdist⟩
    exact hbad.trans (by
      simpa [badThreshold, binaryDistance, carrier, hX, V, MV] using hdist)
  · rcases hvalid with ⟨assignment, constraint, hdecode, hencode, hlowSplit | htables⟩
    · exact hlow.trans (by
        apply (div_le_iff₀ hcarrier).2
        change spielmanRobustFactor answerBits * ((Fintype.card F : ℝ) * (8 * ε)) ≤
          binaryDistance * carrier
        convert hlowSplit using 1
        ring)
    · rcases htables with ⟨A, P, hdegreeA, hcloseA, hcloseP, halternative⟩
      rcases halternative with hterminalSplit | hzeroSplit | hedgeSplit | hinput
      · apply le_trans hterminal
        apply (div_le_iff₀ hcarrier).2
        change spielmanRobustFactor answerBits * ((Fintype.card F : ℝ) * (1 - 9 * ε)) ≤
          binaryDistance * carrier
        change spielmanRobustFactor answerBits * ((Fintype.card F : ℝ) * (1 - 9 * ε)) ≤
          carrier * binaryDistance at hterminalSplit
        calc
          spielmanRobustFactor answerBits * ((Fintype.card F : ℝ) * (1 - 9 * ε)) ≤
              carrier * binaryDistance := hterminalSplit
          _ = binaryDistance * carrier := mul_comm _ _
      · apply le_trans hzero
        apply (div_le_iff₀ hcarrier).2
        change spielmanRobustFactor answerBits *
            (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) /
              (5 * B : ℝ) * (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
              (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2)) ≤
          binaryDistance * carrier
        change spielmanRobustFactor answerBits *
            (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) /
              (5 * B : ℝ) * (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
              (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2)) ≤
          carrier * binaryDistance at hzeroSplit
        calc
          spielmanRobustFactor answerBits *
              (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) /
                (5 * B : ℝ) * (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
                (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2)) ≤
              carrier * binaryDistance := hzeroSplit
          _ = binaryDistance * carrier := mul_comm _ _
      · apply le_trans hedge
        apply (div_le_iff₀ hcarrier).2
        change spielmanRobustFactor answerBits *
            ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) *
              (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5)) ≤
          binaryDistance * carrier
        change spielmanRobustFactor answerBits *
            ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) *
              (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5)) ≤
          carrier * binaryDistance at hedgeSplit
        calc
          spielmanRobustFactor answerBits *
              ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) *
                (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5)) ≤
              carrier * binaryDistance := hedgeSplit
          _ = binaryDistance * carrier := mul_comm _ _
      · have hclaim85 := commonTwoIndex_claim85_binaryDistance_avg_lower
          (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
          (lambda := lambda) (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          (repairDegree := repairDegree) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot
          hcard hcardRepair hn X W z assignment constraint A hinputZ hencode hdegree hdir hsmall
          hlambda hsamplingDelta
          ((hdegreeA ⟨0, commonTwoIndexLayerPos X⟩).trans (by
            have hcard4 : 1 ≤ Fintype.card (Fin 4 → ZMod 2) := by
              have hcard4_pos : 0 < Fintype.card (Fin 4 → ZMod 2) := Fintype.card_pos
              omega
            exact (le_mul_of_one_le_left (Nat.zero_le _ ) hcard4).trans
              ((Nat.le_max_right _ _).trans (hresDegree₀.trans hdegree))))
          (hcloseA ⟨0, commonTwoIndexLayerPos X⟩) hinput hε hinput_lt hinput_le_one
          hdegree_param hparam hproof_param
        rw [commonTwoIndex_inputLocationEvent_prob basis hBf hB X] at hclaim85
        apply le_trans hclaim
        apply (div_le_iff₀ hcarrier).2
        change spielmanRobustFactor answerBits *
            ((Fintype.card F : ℝ) * (1 - samplingDelta / 3) *
              ((inputFarDelta - samplingDelta / 648) *
                ((n : ℝ) / (Fintype.card F : ℝ)))) ≤
          binaryDistance * carrier
        change spielmanRobustFactor answerBits *
            ((Fintype.card F : ℝ) * (1 - samplingDelta / 3) *
              ((inputFarDelta - samplingDelta / 648) *
                ((n : ℝ) / (Fintype.card F : ℝ)))) ≤
          carrier * binaryDistance at hclaim85
        calc
          spielmanRobustFactor answerBits *
              ((Fintype.card F : ℝ) * (1 - samplingDelta / 3) *
                ((inputFarDelta - samplingDelta / 648) *
                  ((n : ℝ) / (Fintype.card F : ℝ)))) ≤
              carrier * binaryDistance := hclaim85
          _ = binaryDistance * carrier := mul_comm _ _

/-- On a good line, the proximity share times the line minimum is at most the explicit weighted
distance of the common verifier's view. -/
theorem commonTwoIndex_claim85_explicitWeightedDistance_ge_lineMin_of_good
    {n B f answerBits assignmentDegree constraintDegree degreeBound repairDegree : ℕ}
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
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (assignment : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → Fin 2 → Fin 2 →
        (Fin 1 → F) → F)
    (A : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → MvPolynomial (Fin 1) F)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hinputZ : ∀ i, eccBoolToFinTwo (binaryExtractInput z i) = W i)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s))))
    (hdegree : degreeBound ≤ repairDegree)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hR : commonTwoIndexClaim85GoodLine (samplingDelta := samplingDelta)
      (inputFarDelta := inputFarDelta) (repairDegree := repairDegree)
      basis hh4 hBf hB X W A assignment direction pivot R.lowLine) :
    let algebraicCard := commonTwoIndexClaim85AlgebraicCard (F := F) X
    let queryCard : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℕ :=
      fun S => commonTwoIndexClaim85QueryCard (F := F) basis hBf hB direction pivot X S
    (queryCard R : ℝ) / ((algebraicCard + queryCard R : ℕ) : ℝ) *
        commonTwoIndexClaim85LineMin basis hh4 hBf hB direction pivot X W A R ≤
      commonTwoIndexExplicitWeightedDistance
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot X
        (commonTwoIndexDecodedFieldProof hbits z) R := by
  classical
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let inputLocal : Fin n → Fin (2 ^ answerBits) := fun i =>
    commonTwoIndexDecodedFieldProof hbits z
      (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
        (Fin.castAdd (proofOracleLength F (5 * hX) 1) i))
  let proofLocal : Fin (proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) := fun j =>
    commonTwoIndexDecodedFieldProof hbits z
      (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
        (Fin.natAdd n j))
  let actual : Fin n → Fin 2 := fun i => eccBoolToFinTwo (binaryExtractInput z i)
  let correctedWord : Fin n → Fin 2 :=
    commonTwoIndexCorrectedInputWord basis hh4 X hXf A
  let correctedPoly : Polynomial F :=
    canonicalLineRestriction R.lowLine.2.1 (direction R.lowLine.1)
      (A ⟨0, commonTwoIndexLayerPos X⟩)
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let : Fintype (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
    shortProximityQueryFintype direction pivot rX.lowLine inputPoint hinj
  let : DecidableEq (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
    shortProximityQueryDecidableEq direction pivot rX.lowLine inputPoint
  let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F :=
    structuredHNodes basis hXf
  let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
    fun j => wrappedDeBruijnLayerSuccessor hlX j
  let gamma₀ : Fin (5 * hX) → (Fin (0 + 1) → F) → (Fin (0 + 1) → F) :=
    fun _ x => x
  let gamma₁ : Fin (5 * hX) → (Fin (0 + 1) → F) → (Fin (0 + 1) → F) :=
    fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
  let hinput : ∀ i, inputLocal i = binarySymbolEncode hbits (actual i) := by
    intro i
    change commonTwoIndexDecodedFieldProof hbits z
        (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
          (Fin.castAdd (proofOracleLength F (5 * hX) 1) i)) =
      binarySymbolEncode hbits (eccBoolToFinTwo (binaryExtractInput z i))
    rw [show
      Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
          (Fin.castAdd (proofOracleLength F (5 * hX) 1) i) =
        Fin.castAdd (proofOracleLength F (5 * B) 1) i by
      apply Fin.ext
      rfl]
    simpa [inputLocal, actual] using
      (commonTwoIndexDecodedFieldProof_input_eq_binarySymbolEncode hbits z i)
  let hcorrected : ∀ i : proximityInputSlot direction pivot rX.lowLine inputPoint,
      correctedWord i.1 =
        if zmodTwoToBool (basis.repr
          (correctedPoly.eval (proximityInputWitness i)) ⟨2, by omega⟩)
        then 1 else 0 := by
    intro i
    have hi := Classical.choose_spec i.2
    convert (commonTwoIndexCorrectedInputWord_eq_canonicalLineRestriction_on_inputSlot
      basis hh4 hBf hB X direction pivot rX.lowLine A i
      (proximityInputWitness i) hi) using 1
    simp [correctedPoly, D, hX, rX,
      projectAlgebraicTestRandom]
    rfl
  let hencodeLocal : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proofLocal (proofOraclePosition x s) := by
    intro x s
    simpa [proofLocal] using hencode x s
  let hactual : actual = W := by
    funext i
    exact hinputZ i
  let hpoint : ∀ (s : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) (t : F),
      canonicalLinePoint direction pivot s t =
        s.2.1 + subfieldLineMap (K := F) (F := F) 1 (direction s.1) t := by
    intro s t
    ext i
    simp [canonicalLinePoint, subfieldLineMap, Pi.smul_apply, Algebra.algebraMap_self]
  let hcommon :
      commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A =
        inputMismatchEvent (commonTwoIndexInputPoint basis hBf hB X) W
          (commonTwoIndexCorrectedInputWord basis hh4 X hXf A) := by
    rfl
  let hrepairEvent : commonTwoIndexClaim85RepairEvent (repairDegree := repairDegree)
      basis hh4 hBf hB X W A assignment constraint direction pivot R
      samplingDelta inputFarDelta := by
    change claim85LocalRepairEvent _ _ _ _ _ _
    have hR' := hR.1
    change claim85LocalRepairEvent _ _ _ _ _ _ at hR'
    rw [hcommon] at hR'
    simpa [claim85LocalRepairEvent, commonTwoIndexClaim85RepairEvent, inputPoint, hinj,
      hpoint, hXf, commonTwoIndexInputMismatchEvent] using hR'
  let actualField : F → F := fun t =>
    bundledFieldOracle assignment constraint
      (canonicalLinePoint direction pivot rX.lowLine t) (assignmentSlot ⟨0, hlX⟩)
  let hrepair : claim85LocalRepairEvent (fun _ => actualField) (fun _ => correctedPoly)
      (fun s => claim85InputRepairDistance
        (fun s => finiteFieldLineEventDensity
          (inputLocationEvent inputPoint) direction (s.1, s.2.1))
        (fun s => finiteFieldLineEventDensity
          (inputMismatchEvent inputPoint actual correctedWord) direction
            (s.1, s.2.1)) s)
      repairDegree (inputFarDelta - samplingDelta / 324) rX.lowLine := by
    rw [hactual]
    simpa [commonTwoIndexClaim85RepairEvent, actualField, correctedWord,
      correctedPoly, rX, projectAlgebraicTestRandom, inputPoint, hXf, hlX] using hrepairEvent
  have hexplicit := explicitShortQueryWeightedDistance_ge_proximity_claim85
    (l := 5 * hX) (H := Fintype.card (Fin hX → ZMod 2)) (K := n)
    (f := f) (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) (repairDegree := repairDegree)
    basis hh4 inputPoint hinj hbits direction pivot edgeRule₀ edgeRule₁ hlX nodes
    nextLayer gamma₀ gamma₁ assignment constraint rX inputLocal proofLocal hcard
    (hdir rX.lowLine) actual correctedWord correctedPoly
    (inputFarDelta - samplingDelta / 324) hdegree hinput hcorrected hencodeLocal hrepair
  dsimp [commonTwoIndexClaim85LineMin, commonTwoIndexClaim85QueryCard,
    commonTwoIndexClaim85Density, commonTwoIndexClaim85AlgebraicCard,
    commonTwoIndexExplicitWeightedDistance]
  simpa [inputPoint, hinj, hX, hXf, hlX, rX, inputLocal, proofLocal, edgeRule₀,
    edgeRule₁, nodes, nextLayer, gamma₀, gamma₁, hcommon, hactual, actual,
    correctedWord, correctedPoly] using hexplicit

end
end
end PCP.BGHSV04
