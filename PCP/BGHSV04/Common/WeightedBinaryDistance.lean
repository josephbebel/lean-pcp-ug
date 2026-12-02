import PCP.BGHSV04.Common.ExactWeightedAggregate
import PCP.BGHSV04.Binary.ExactWeightedDistance
import PCP.BGHSV04.Common.Identity.Average

/-!
# Weighted binary distance of the common two-index verifier

The quantitative soundness analysis of the repeat-weighted, binary form of the common two-index
verifier `commonTwoIndexQueryVerifier` of §8.3 (the verifier for all circuits of a given size,
which reads a layer carrier of size `5 * B` and projects it onto the instance's `5 * hX` layers).
Each case of the Lemma 8.8 case split (malformed symbol, low degree, terminal identity,
zero propagation, edge, and the Claim 8.5 input case on good lines) is charged to the weighted
proof or input relative distance and then to the exact weighted binary local distance.

## Main results

* `commonTwoIndex_weightedBinaryDistance_avg_ge_of_valid_sixWay`: when every queried proof symbol
  decodes to a field element, the averaged weighted binary distance is at least the five-way
  threshold `commonTwoIndexWeightedBinaryRobustThresholdValid`, given the case split.
* `commonTwoIndex_weightedBinaryDistance_avg_ge_of_sixWay`: the same lower bound for an input
  that is far from the Circuit Value language, when `Fintype.card F = 2 ^ answerBits` (so every
  symbol decodes) and the case split is supplied by `lowDegreeAlternative_or_correctedTables`.
* `exactWeightedBinaryLocalDistToAccept_avg_ge_of_base_distance`: a distance bound on the base
  view of any mixed verifier transports through the repeat weighting at the factor
  `min inputRepeat proofRepeat / (inputRepeat + proofRepeat)`.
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

set_option maxHeartbeats 2000000 in
theorem algebraicTestFieldDistance_ge_zeroPropagation
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l h : ℕ}
    (hl : 0 < l)
    (pivot : Y → Fin 1)
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    [DecidableEq (algebraicQuerySlot F l 0 h)]
    (fieldView : algebraicQuerySlot F l 0 h → F)
    (hC : ({view : algebraicQuerySlot F l 0 h → F |
      algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r view}).Nonempty) :
    (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) *
        distanceToCode
          {view : zeroPropagationQueryIndex F h → F |
            algebraicZeroPropagationAccepts constraintDegree nodes view}
          (fun q => fieldView (Sum.inr (Sum.inr (Sum.inl q)))) ≤
      (Fintype.card (algebraicQuerySlot F l 0 h) : ℝ) *
        distanceToCode
          {view : algebraicQuerySlot F l 0 h → F |
            algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
              edgeRule₀ edgeRule₁ r view}
          fieldView := by
  classical
  let : Nonempty (lowDegreeQuerySlot F l 1) :=
    ⟨Sum.inl (⟨0, hl⟩, 0)⟩
  let : Nonempty (edgeQuerySlot F l) := ⟨(⟨0, hl⟩, 0, 0)⟩
  let : Nonempty (zeroPropagationQueryIndex F h) := ⟨Sum.inl (0, 0)⟩
  let : Nonempty (identityQuerySlot F l) := ⟨(⟨0, hl⟩, 0, 0)⟩
  let : Nonempty (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
      identityQuerySlot F l) :=
    ⟨Sum.inl (⟨0, hl⟩, 0, 0)⟩
  have hfieldSplit := algebraicTestFieldDistance_ge_lowDegree_add_tail
    pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r fieldView hC
  have hfieldDecidableEq :
      (instDecidableEqSum : DecidableEq (algebraicQuerySlot F l 0 h)) =
        (inferInstance : DecidableEq (algebraicQuerySlot F l 0 h)) :=
    Subsingleton.elim _ _
  rw [hfieldDecidableEq] at hfieldSplit
  have htailSplit := algebraicTailDistance_ge_edge_add_zero_add_identity
    pivot constraintDegree nodes edgeRule₀ edgeRule₁ r
    (fun q => fieldView (Sum.inr q))
    (by
      rcases hC with ⟨view, hview⟩
      exact ⟨fun q => view (Sum.inr q), hview.2.2⟩)
  have hlowNonneg : 0 ≤
      (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
        distanceToCode
          {view : lowDegreeQuerySlot F l 1 → F |
            algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
          (fun q => fieldView (Sum.inl q)) := by
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hedgeNonneg : 0 ≤
      (Fintype.card (edgeQuerySlot F l) : ℝ) *
        distanceToCode
          {view : edgeQuerySlot F l → F |
            algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
          (fun q => fieldView (Sum.inr (Sum.inl q))) := by
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hidNonneg : 0 ≤
      (Fintype.card (identityQuerySlot F l) : ℝ) *
        distanceToCode
          {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
          (fun q => fieldView (Sum.inr (Sum.inr (Sum.inr q)))) := by
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  calc
    _ ≤
        (Fintype.card (edgeQuerySlot F l) : ℝ) *
            distanceToCode
              {view : edgeQuerySlot F l → F |
                algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
              (fun q => fieldView (Sum.inr (Sum.inl q))) +
          (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) *
            distanceToCode
              {view : zeroPropagationQueryIndex F h → F |
                algebraicZeroPropagationAccepts constraintDegree nodes view}
              (fun q => fieldView (Sum.inr (Sum.inr (Sum.inl q)))) +
          (Fintype.card (identityQuerySlot F l) : ℝ) *
            distanceToCode
              {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
              (fun q => fieldView (Sum.inr (Sum.inr (Sum.inr q)))) := by
      linarith
    _ ≤ (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
          identityQuerySlot F l) : ℝ) *
        distanceToCode
          {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
              identityQuerySlot F l → F |
            algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}
          (fun q => fieldView (Sum.inr q)) := htailSplit
    _ ≤ _ := by
      have hfieldSplit' :
          (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
              distanceToCode
                {view : lowDegreeQuerySlot F l 1 → F |
                  algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
                (fun q => fieldView (Sum.inl q)) +
            (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
                identityQuerySlot F l) : ℝ) *
              distanceToCode
                {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
                    identityQuerySlot F l → F |
                  algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}
                (fun q => fieldView (Sum.inr q)) ≤
          (Fintype.card (algebraicQuerySlot F l 0 h) : ℝ) *
            distanceToCode
              {view : algebraicQuerySlot F l 0 h → F |
                algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
                  edgeRule₀ edgeRule₁ r view} fieldView := by
        simpa only [Nat.zero_add] using hfieldSplit
      exact (le_add_of_nonneg_left hlowNonneg).trans hfieldSplit'

set_option maxHeartbeats 2000000 in
theorem algebraicTestFieldDistance_ge_edge
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l h : ℕ}
    (hl : 0 < l)
    (pivot : Y → Fin 1)
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    [DecidableEq (algebraicQuerySlot F l 0 h)]
    (fieldView : algebraicQuerySlot F l 0 h → F)
    (hC : ({view : algebraicQuerySlot F l 0 h → F |
      algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r view}).Nonempty) :
    (Fintype.card (edgeQuerySlot F l) : ℝ) *
        distanceToCode
          {view : edgeQuerySlot F l → F |
            algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
          (fun q => fieldView (Sum.inr (Sum.inl q))) ≤
      (Fintype.card (algebraicQuerySlot F l 0 h) : ℝ) *
        distanceToCode
          {view : algebraicQuerySlot F l 0 h → F |
            algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
              edgeRule₀ edgeRule₁ r view}
          fieldView := by
  classical
  let : Nonempty (lowDegreeQuerySlot F l 1) :=
    ⟨Sum.inl (⟨0, hl⟩, 0)⟩
  let : Nonempty (edgeQuerySlot F l) := ⟨(⟨0, hl⟩, 0, 0)⟩
  let : Nonempty (zeroPropagationQueryIndex F h) := ⟨Sum.inl (0, 0)⟩
  let : Nonempty (identityQuerySlot F l) := ⟨(⟨0, hl⟩, 0, 0)⟩
  let : Nonempty (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
      identityQuerySlot F l) :=
    ⟨Sum.inl (⟨0, hl⟩, 0, 0)⟩
  have hfieldSplit := algebraicTestFieldDistance_ge_lowDegree_add_tail
    pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r fieldView hC
  have hfieldDecidableEq :
      (instDecidableEqSum : DecidableEq (algebraicQuerySlot F l 0 h)) =
        (inferInstance : DecidableEq (algebraicQuerySlot F l 0 h)) :=
    Subsingleton.elim _ _
  rw [hfieldDecidableEq] at hfieldSplit
  have htailSplit := algebraicTailDistance_ge_edge_add_zero_add_identity
    pivot constraintDegree nodes edgeRule₀ edgeRule₁ r
    (fun q => fieldView (Sum.inr q))
    (by
      rcases hC with ⟨view, hview⟩
      exact ⟨fun q => view (Sum.inr q), hview.2.2⟩)
  have hlowNonneg : 0 ≤
      (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
        distanceToCode
          {view : lowDegreeQuerySlot F l 1 → F |
            algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
          (fun q => fieldView (Sum.inl q)) := by
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hzeroNonneg : 0 ≤
      (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) *
        distanceToCode
          {view : zeroPropagationQueryIndex F h → F |
            algebraicZeroPropagationAccepts constraintDegree nodes view}
          (fun q => fieldView (Sum.inr (Sum.inr (Sum.inl q)))) := by
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hidNonneg : 0 ≤
      (Fintype.card (identityQuerySlot F l) : ℝ) *
        distanceToCode
          {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
          (fun q => fieldView (Sum.inr (Sum.inr (Sum.inr q)))) := by
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  calc
    _ ≤
        (Fintype.card (edgeQuerySlot F l) : ℝ) *
            distanceToCode
              {view : edgeQuerySlot F l → F |
                algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
              (fun q => fieldView (Sum.inr (Sum.inl q))) +
          (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) *
            distanceToCode
              {view : zeroPropagationQueryIndex F h → F |
                algebraicZeroPropagationAccepts constraintDegree nodes view}
              (fun q => fieldView (Sum.inr (Sum.inr (Sum.inl q)))) +
          (Fintype.card (identityQuerySlot F l) : ℝ) *
            distanceToCode
              {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
              (fun q => fieldView (Sum.inr (Sum.inr (Sum.inr q)))) := by
      linarith
    _ ≤ (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
          identityQuerySlot F l) : ℝ) *
        distanceToCode
          {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
              identityQuerySlot F l → F |
            algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}
          (fun q => fieldView (Sum.inr q)) := htailSplit
    _ ≤ _ := by
      have hfieldSplit' :
          (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
              distanceToCode
                {view : lowDegreeQuerySlot F l 1 → F |
                  algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
                (fun q => fieldView (Sum.inl q)) +
            (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
                identityQuerySlot F l) : ℝ) *
              distanceToCode
                {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
                    identityQuerySlot F l → F |
                  algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}
                (fun q => fieldView (Sum.inr q)) ≤
          (Fintype.card (algebraicQuerySlot F l 0 h) : ℝ) *
            distanceToCode
              {view : algebraicQuerySlot F l 0 h → F |
                algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
                  edgeRule₀ edgeRule₁ r view} fieldView := by
        simpa only [Nat.zero_add] using hfieldSplit
      exact (le_add_of_nonneg_left hlowNonneg).trans hfieldSplit'

theorem commonTwoIndex_claim85_good_probability
    {n B f repairDegree : ℕ}
    {ε samplingDelta inputFarDelta lambda : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hn : 0 < n)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (A : commonTwoIndexLayerIndex X → MvPolynomial (Fin 1) F)
    (assignment : commonTwoIndexLayerIndex X → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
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
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 *
          Probability.eventProb (inputLocationEvent
            (commonTwoIndexInputPoint basis hBf hB X))) ≤ samplingDelta / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12) :
    1 - samplingDelta / 3 ≤
      Probability.eventProb (commonTwoIndexClaim85Good
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot) := by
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

theorem commonTwoIndex_goodLine_exactWeightedDistance_pointwise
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
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F
    let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
    let proofLower : ℝ :=
      (Fintype.card F : ℝ) /
        (Fintype.card (algebraicQuerySlot F (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2))) + Fintype.card F) * (1 / 2 : ℝ)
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
    letI : DecidablePred good := fun R => Classical.propDecidable _
    let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
      rw [proofOracleLength_eq]
      have hBpos : 0 < B := by
        exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
      positivity
    ∀ R,
      (if good R then lower R else 0) ≤
        RobustLTC.distanceToCode
          {w | exactWeightedAcceptLocal V hn hProofLen hInput hProof X R w}
          (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R
            (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R)) := by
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
  let : DecidablePred good := fun R => Classical.propDecidable _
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
        exact ⟨view, by simpa [V, exactWeightedAcceptingBaseCandidates] using hview⟩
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
      change lower R ≤ _
      rw [hlower]
      exact RobustLTC.distanceToCode_nonneg _ _
  · rw [ite_eq_right hR]
    exact RobustLTC.distanceToCode_nonneg _ _


theorem commonTwoIndex_goodLine_exactWeightedBinaryDistance_avg_ge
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
    (hA : 0 < answerBits)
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
      (commonTwoIndexLayerPos X) (fun x => A x))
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
    let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
      rw [proofOracleLength_eq]
      have hBpos : 0 < B := by
        exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
      positivity
    let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)))
    let good : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → Prop :=
      commonTwoIndexClaim85Good
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (repairDegree := repairDegree)
        basis hh4 hBf hB X W A assignment direction pivot
    let inputLower : ℝ := inputFarDelta - samplingDelta / 324
    let m : ℝ := (inputFarDelta - samplingDelta / 648) *
      Probability.eventProb (inputLocationEvent inputPoint)
    let carrier : ℝ := ((Aalg + 2 * Fintype.card F : ℕ) : ℝ)
    let uniform : ℝ :=
      (Fintype.card F : ℝ) / carrier /
        (inputRepeat + proofRepeat : ℝ) *
        min ((proofRepeat : ℝ) / 2)
          ((inputRepeat : ℝ) * m * inputLower)
    letI : DecidablePred good := fun R => Classical.propDecidable _
    spielmanRobustFactor answerBits * (uniform * (1 - samplingDelta / 3)) ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof)
        hA X z R)

  := by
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
  let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
    rw [proofOracleLength_eq]
    have hF : 0 < Fintype.card F := Fintype.card_pos
    have hBpos : 0 < B := by
      exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
    positivity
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
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have hfixed : ∀ R, (if good R then lower R else 0) ≤
      RobustLTC.distanceToCode
        {w | exactWeightedAcceptLocal V hn hProofLen hInput hProof X R w}
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R)) := by
    simpa only [D, hX, hXle, hXf, inputPoint, hinj, V, M, total,
      inputLower, lower, good] using
      (commonTwoIndex_goodLine_exactWeightedDistance_pointwise
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (repairDegree := repairDegree)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard hn hInput hProof
        X W z assignment constraint A hdecode hinputZ hdegree hdir)
  have hC : ∀ R, Set.Nonempty {c | V.acceptLocal X R c ∧ V.queryCompatible X R c} := by
    intro R
    rcases commonTwoIndex_mixedAcceptingCode_nonempty
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        hcard X R with ⟨view, hview⟩
    exact ⟨view, by simpa [V, exactWeightedAcceptingBaseCandidates] using hview⟩
  have hρ : uniform * (1 - samplingDelta / 3) ≤
      Probability.avg (fun R => if good R then lower R else 0) := by
    simpa only [uniform, carrier, m, inputLower, lower, total, M, V, Aalg,
      D, hX, Nat.cast_add, Nat.cast_mul] using
      (commonTwoIndex_goodLine_exactWeightedCarrier_avg_ge
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (repairDegree := repairDegree)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot hn hInput hProof X W
        assignment A hinput hsamplingDelta hinput_lt hinput_le_one hdir hgood)
  exact exactWeightedBinaryLocalDistToAccept_avg_ge_of_distanceToCode
    V hQ hn hProofLen hInput hProof hA X (fun _ => z) hfixed hC hρ


theorem commonTwoIndex_decodedFieldProof_restrict_eq_combineProof
    {n B h answerBits : ℕ} {F : Type} [Fintype F]
    (hbits : 2 ≤ 2 ^ answerBits)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (hpad : n + proofOracleLength F (5 * h) 1 ≤
      n + proofOracleLength F (5 * B) 1)
    (j : Fin (n + proofOracleLength F (5 * h) 1)) :
    commonTwoIndexDecodedFieldProof hbits z (Fin.castLE hpad j) =
      combineProof
        (fun i : Fin n => boolSymbol hbits (binaryExtractInput z i))
        (fun i : Fin (proofOracleLength F (5 * h) 1) =>
          commonTwoIndexDecodedFieldProof hbits z
            (Fin.castLE hpad (Fin.natAdd n i))) j := by
  induction j using Fin.addCases with
  | left i =>
      have hcast :
          Fin.castLE hpad (Fin.castAdd (proofOracleLength F (5 * h) 1) i) =
            Fin.castAdd (proofOracleLength F (5 * B) 1) i := by
        apply Fin.ext
        rfl
      rw [hcast]
      simp [commonTwoIndexDecodedFieldProof, combineProof]
  | right i =>
      simp [commonTwoIndexDecodedFieldProof, combineProof]

theorem commonTwoIndex_fieldComponent_to_weightedProofRelativeDistance
    {answerBits : ℕ} {F A I : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A]
    [Nonempty A] [Fintype I]
    {N : ℕ}
    (e : A ⊕ (F ⊕ I) ≃ Fin N)
    (P : Fin N → Prop) [DecidablePred P]
    (uLocal cLocal : Fin N → Fin (2 ^ answerBits))
    (fieldMass : ℝ)
    (fieldCode : Set (A → F))
    (fieldView : A → F)
    (binaryCode : Set (A → Fin (2 ^ answerBits)))
    (hfieldMass : fieldMass ≤ (Fintype.card A : ℝ) *
      distanceToCode fieldCode fieldView)
    (hfieldBinary : distanceToCode fieldCode fieldView ≤
      distanceToCode binaryCode (fun q : A => uLocal (e (Sum.inl q))))
    (hbinaryLe : distanceToCode binaryCode (fun q : A => uLocal (e (Sum.inl q))) ≤
      relativeDistance (fun q : A => uLocal (e (Sum.inl q)))
        (fun q : A => cLocal (e (Sum.inl q))))
    (hP : ∀ q : A, P (e (Sum.inl q)))
    (htagCard : (Finset.univ.filter P).card = Fintype.card A + Fintype.card F)
    (weighted : ℝ)
    (hWeighted : weighted =
      ((Finset.univ.filter (fun i : Fin N => P i ∧ uLocal i ≠ cLocal i)).card : ℝ) /
        (Finset.univ.filter P).card) :
    fieldMass ≤ ((Fintype.card A + Fintype.card F : ℕ) : ℝ) * weighted := by
  classical
  have hApos : (0 : ℝ) < Fintype.card A := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hmis :
      ((Finset.univ : Finset A).filter (fun q : A =>
        uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card ≤
        (Finset.univ.filter (fun i : Fin N =>
          P i ∧ uLocal i ≠ cLocal i)).card := by
    let eA : A ↪ Fin N :=
      ⟨fun q => e (Sum.inl q), by
        intro q₁ q₂ hq
        apply Sum.inl_injective
        exact e.injective hq⟩
    have hsub :
        ((Finset.univ : Finset A).filter (fun q : A =>
          uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).map eA ⊆
          (Finset.univ : Finset (Fin N)).filter (fun i : Fin N =>
            P i ∧ uLocal i ≠ cLocal i) := by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨q, hq, rfl⟩
      have hq' : uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)) := by
        simpa using (Finset.mem_filter.mp hq).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hP q, hq'⟩
    have hcard := Finset.card_le_card hsub
    simpa [eA] using hcard
  have htagPos : (0 : ℝ) < (Finset.univ.filter P).card := by
    rw [htagCard]
    positivity
  have hcardMismatch :
      (((Finset.univ : Finset A).filter (fun q : A =>
        uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin N =>
          P i ∧ uLocal i ≠ cLocal i)).card : ℝ) := by
    exact_mod_cast hmis
  calc
    fieldMass ≤ (Fintype.card A : ℝ) * distanceToCode fieldCode fieldView := hfieldMass
    _ ≤ (Fintype.card A : ℝ) *
        distanceToCode binaryCode (fun q : A => uLocal (e (Sum.inl q))) := by
      exact mul_le_mul_of_nonneg_left hfieldBinary (by positivity)
    _ ≤ (Fintype.card A : ℝ) *
        relativeDistance (fun q : A => uLocal (e (Sum.inl q)))
          (fun q : A => cLocal (e (Sum.inl q))) := by
      exact mul_le_mul_of_nonneg_left hbinaryLe (by positivity)
    _ = (((Finset.univ : Finset A).filter (fun q : A =>
        uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card : ℝ) := by
      simp only [relativeDistance, hammingDistance]
      field_simp [ne_of_gt hApos]
    _ ≤ ((Finset.univ.filter (fun i : Fin N =>
        P i ∧ uLocal i ≠ cLocal i)).card : ℝ) := hcardMismatch
    _ = ((Finset.univ.filter (fun i : Fin N =>
        P i ∧ uLocal i ≠ cLocal i)).card : ℝ) /
        (Finset.univ.filter P).card * ((Finset.univ.filter P).card : ℝ) := by
      field_simp [ne_of_gt htagPos]
    _ = weighted * ((Finset.univ.filter P).card : ℝ) := by
      rw [← hWeighted]
    _ = ((Fintype.card A + Fintype.card F : ℕ) : ℝ) * weighted := by
      rw [htagCard]
      ring

set_option maxHeartbeats 12000000 in
theorem commonTwoIndex_invalid_weightedProofRelativeDistance_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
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
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (p : Fin (proofOracleLength F
      (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1))
    (hbad : fieldSymbolDecode (F := F)
      (commonTwoIndexDecodedFieldProof hbits z
        (Fin.castLE
          (inputPadded_proofOracleLength_le_common X
            (commonTwoIndexRouteDimension_le X hB))
          (Fin.natAdd n p))) = none)
    (c : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F)) →
      MixedQueryAnswer answerBits)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (symbolQueryLift
        (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) X R) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)))
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    (1 / ((Aalg + Fintype.card F : ℕ) : ℝ)) ≤
      weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R
        (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  let e := shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let MV := symbolQueryLift QV hbits
  let proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits) :=
    commonTwoIndexDecodedFieldProof hbits z
  let inputLocal : Fin n → Fin (2 ^ answerBits) := fun i =>
    boolSymbol hbits (binaryExtractInput z i)
  let proofLocal : Fin (proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) := fun j =>
    commonTwoIndexDecodedFieldProof hbits z
      (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
        (Fin.natAdd n j))
  obtain ⟨qInvalid, hqInvalid⟩ :=
    exists_shortQueryAlgebraic_invalid_of_proofPosition
      (l := 5 * hX) (H := Fintype.card (Fin hX → ZMod 2)) (K := n)
      inputPoint direction pivot hlX (structuredHNodes basis hXf)
      (fun j => wrappedDeBruijnLayerSuccessor hlX j)
      (fun _ x => x)
      (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
        (by omega) j.1 x)
      rX inputLocal proofLocal hdir p (by
        simpa [proofLocal] using hbad)
  let baseLocal : shortQuerySlotOfRandom inputPoint direction pivot rX →
      Fin (2 ^ answerBits) := fun s =>
    commonTwoIndexDecodedFieldProof hbits z
      (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
        (shortQueryPositionOfRandom hlX inputPoint direction pivot
          (structuredHNodes basis hXf)
          (fun j => wrappedDeBruijnLayerSuccessor hlX j)
          (fun _ x => x)
          (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
            (by omega) j.1 x) rX s))
  let uLocal : Fin N → Fin (2 ^ answerBits) :=
    PCP.RobustLTC.MProduct.reindexWord e baseLocal
  let qIndex : Fin (factorialQueryCount M) → Fin N :=
    fun q => (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1
  let qLocal : Fin (factorialQueryCount M) →
      shortQuerySlotOfRandom inputPoint direction pivot rX :=
    fun q => commonTwoIndexQuerySlot basis hBf hB direction pivot X R q
  have hlocalBad : fieldSymbolDecode (F := F)
      (uLocal (e (Sum.inl qInvalid))) = none := by
    simp only [uLocal, PCP.RobustLTC.MProduct.reindexWord]
    dsimp [baseLocal]
    rw [commonTwoIndex_decodedFieldProof_restrict_eq_combineProof
      hbits z (inputPadded_proofOracleLength_le_common X hXle)]
    have hqe : e.symm (e (Sum.inl qInvalid)) = Sum.inl qInvalid :=
      e.symm_apply_apply _
    rw [hqe]
    exact hqInvalid
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have hprod : 0 < N * factorialQueryRepeat M N := by
    rw [hRepeat]
    exact hQ
  have ht : 0 < factorialQueryRepeat M N :=
    Nat.pos_of_mul_pos_left hprod
  obtain ⟨cLocal, hCaccept, hCDecode⟩ :=
    commonTwoIndex_mixedCandidate_repeated_decode
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      X R c hc
  have hslotEquiv :
      commonTwoIndexSlotEquiv basis hBf hB direction pivot X R = e := by
    dsimp [commonTwoIndexSlotEquiv, e, inputPoint, hinj, hXf, rX]
  have hCaccept' := hCaccept
  rw [hslotEquiv] at hCaccept'
  have hCandDecode : ∀ q : algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) ⊕ F, ∃ z : F,
      fieldSymbolDecode (F := F)
        (cLocal (e (localProofCarrierEmbedding q))) = some z := by
    have hdecode' := shortQueryAccepts_localProofCarrierDecode
      (F := F) (Y := Y) (l := 5 * hX) (n := 0)
      (H := Fintype.card (Fin hX → ZMod 2)) (K := n)
      basis hh4 inputPoint hbits assignmentDegree constraintDegree degreeBound
      (structuredHNodes basis hXf) direction pivot
      (structuredEdgeRule₀ basis hh4)
      (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) rX
      (fun s => cLocal (e s)) hCaccept'
    simpa only [localProofCarrierEmbedding] using hdecode'
  have hP : ∀ q, mixedQueryTargetIsProof (symbolQueryTarget (QV.query X R q)) ↔
      localProofTag (e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) := by
    intro q
    have hqLocal :
        commonTwoIndexQuerySlot basis hBf hB direction pivot X R q =
          e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
      rfl
    have htag := commonTwoIndex_queryTarget_isProof_iff basis hBf hB direction pivot X R q
    rw [hqLocal] at htag
    change mixedQueryTargetIsProof
        (symbolQueryTarget (QV.query X R q)) ↔
      localProofTag (e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) at htag
    exact htag
  have hUCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (QV.query X R q))
      (MV.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R q) := by
    intro q
    exact symbolQueryLift_localView_compatible QV hbits X
      (binaryExtractInput z) (binaryDecodedProofNearest z) R q
  have hc' : MV.acceptLocal X R c ∧ MV.queryCompatible X R c := by
    simpa [exactWeightedAcceptingBaseCandidates] using hc
  have hCCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (QV.query X R q)) (c q) := by
    intro q
    exact (hc'.1).1 q
  have hUDecode' : ∀ q, mixedSymbolAnswer hbits
      (MV.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R q) =
        uLocal (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
    intro q
    have hview := symbolQueryLift_localView_eq QV hbits X
      (binaryExtractInput z) (binaryDecodedProofNearest z) R
    have hquery :
        commonTwoIndexQueryPosition basis hBf hB direction pivot X R q =
          Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
            (shortQueryPositionOfRandom hlX inputPoint direction pivot
              (structuredHNodes basis hXf)
              (fun j => wrappedDeBruijnLayerSuccessor hlX j)
              (fun _ x => x)
              (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
                (by omega) j.1 x) rX (qLocal q)) := by
      simpa [D, hX, hXle, hXf, hlX, rX, inputPoint, hinj, N, M, hRepeat,
        e, qIndex, qLocal] using
        (commonTwoIndexQueryPosition_eq_local basis hBf hB direction pivot X R q)
    calc
      mixedSymbolAnswer hbits
          (MV.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R q) =
          QV.localView X proof R q := by
        simpa [MV, proof, commonTwoIndexDecodedFieldProof, combineProof] using
          congrFun hview q
      _ = proof (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q) := by
        simp only [PCP.QueryPCPVerifier.localView, QV, commonTwoIndexQueryVerifier]
      _ = proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
          (shortQueryPositionOfRandom hlX inputPoint direction pivot
            (structuredHNodes basis hXf)
            (fun j => wrappedDeBruijnLayerSuccessor hlX j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
              (by omega) j.1 x) rX (qLocal q))) := by rw [hquery]
      _ = commonRepeatedView hRepeat uLocal q := by
        have hqLocal : qLocal q = e.symm (qIndex q) := by
          rfl
        rw [hqLocal]
        simp [commonRepeatedView, uLocal, PCP.RobustLTC.MProduct.reindexWord,
          baseLocal, proof, qIndex]
  have hCDecode' : ∀ q, mixedSymbolAnswer hbits (c q) =
      cLocal (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
    intro q
    simpa [commonRepeatedView] using hCDecode q
  have hPcard : 0 < (Finset.univ.filter (fun i : Fin N =>
      localProofTag (e.symm i))).card := by
    let S := shortQuerySlotOfRandom inputPoint direction pivot rX
    let s : S := Sum.inl (Sum.inl (Sum.inl ⟨⟨0, hlX⟩, 0⟩))
    have hs : localProofTag s := by
      simp [s, localProofTag]
    have hPes : localProofTag (e.symm (e s)) := by
      rw [e.symm_apply_apply]
      exact hs
    apply Finset.card_pos.mpr
    exact ⟨e s, by simpa using hPes⟩
  let : Finite (proximityInputSlot direction pivot rX.lowLine inputPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := rX.lowLine) (assignmentPoint := inputPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot rX.lowLine inputPoint) :=
    Fintype.ofFinite _
  have htagCard : (Finset.univ.filter (fun i : Fin N =>
      localProofTag (e.symm i))).card =
      Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) + Fintype.card F :=
    localProofTag_reindexed_card e
  have hEq := weightedProofRelativeDistance_eq_local_repeated
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (V := MV) (x := X) (R := R)
    (P := fun i : Fin N => localProofTag (e.symm i))
    (T := fun q => symbolQueryTarget (QV.query X R q))
    hRepeat (fun _ => rfl) hP ht hProof hbits
    (MV.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) c
    uLocal cLocal hUCompat hCCompat hUDecode' hCDecode' hPcard
  have hmis := localProofMismatch_ge_inv_card_of_invalid
    e uLocal cLocal hCandDecode (Sum.inl qInvalid) hlocalBad
  calc
    1 / ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))) + Fintype.card F : ℕ) : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i))).card := by
      calc
        1 / ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2))) + Fintype.card F : ℕ) : ℝ) =
            1 / ((Finset.univ.filter (fun i : Fin N =>
              localProofTag (e.symm i))).card : ℝ) := by rw [htagCard]
        _ ≤ ((Finset.univ.filter (fun i : Fin N =>
            localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
            (Finset.univ.filter (fun i : Fin N =>
              localProofTag (e.symm i))).card := hmis
    _ = weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) MV X R
        (MV.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) c :=
      hEq.symm

set_option maxHeartbeats 12000000 in
theorem commonTwoIndex_terminal_identityField_to_weightedProofRelativeDistance
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (hProof : 0 < proofRepeat)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (assignment : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s))))
    (c : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
        2 * Fintype.card F)) → MixedQueryAnswer answerBits)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (symbolQueryLift
        (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) X R) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F :=
      structuredHNodes basis hXf
    let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
      fun j => wrappedDeBruijnLayerSuccessor hlX j
    let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
      fun _ x => x
    let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
      fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
    let Aalg := algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    (Fintype.card (identityQuerySlot F (5 * hX)) : ℝ) *
        distanceToCode
          {view : identityQuerySlot F (5 * hX) → F | algebraicIdentityAccepts view}
          (fun q : identityQuerySlot F (5 * hX) =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ rX (Sum.inr (Sum.inr (Sum.inr q)))) ≤
      ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let Aalg := algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2))
  let I := proximityInputSlot direction pivot rX.lowLine inputPoint
  let : Fintype I := by
    letI : Finite I := Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := rX.lowLine) (assignmentPoint := inputPoint))
      (proximityInputWitness_injective hinj)
    exact Fintype.ofFinite _
  let : DecidableEq I := Classical.decEq I
  let : DecidableEq Aalg := Classical.decEq Aalg
  let S := Aalg ⊕ (F ⊕ I)
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  let e : S ≃ Fin N :=
    shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F :=
    structuredHNodes basis hXf
  let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
    fun j => wrappedDeBruijnLayerSuccessor hlX j
  let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun _ x => x
  let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
  let edgeRule₀ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let inputLocal : Fin n → Fin (2 ^ answerBits) := fun i =>
    boolSymbol hbits (binaryExtractInput z i)
  let proofLocal : Fin (proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) := fun j =>
    commonTwoIndexDecodedFieldProof hbits z
      (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
        (Fin.natAdd n j))
  have hencodeLocal : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proofLocal (proofOraclePosition x s) := by
    intro x s
    simpa [proofLocal] using hencode x s
  obtain ⟨uLocal, hUDecode⟩ :=
    commonTwoIndex_mixedLocalView_repeated_decode
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      X (binaryExtractInput z) (binaryDecodedProofNearest z) R
  obtain ⟨cLocal, hCaccept, hCDecode⟩ :=
    commonTwoIndex_mixedCandidate_repeated_decode
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      X R c hc
  have hslotEquiv :
      commonTwoIndexSlotEquiv basis hBf hB direction pivot X R = e := by
    dsimp [commonTwoIndexSlotEquiv, e, inputPoint, hinj, hXf, rX]
  have hCaccept' := hCaccept
  rw [hslotEquiv] at hCaccept'
  have hCAlg :
      algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ rX (fun q => cLocal (e (Sum.inl q))) := by
    have hCAlgRaw := hCaccept'.1
    dsimp [D, hX, hXle, hXf, hlX, nodes, edgeRule₀, edgeRule₁,
      commonTwoIndexEdgeRule₁, rX, inputPoint]
    exact hCAlgRaw
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have hprod : 0 < N * factorialQueryRepeat M N := by
    rw [hRepeat]
    exact hQ
  have ht : 0 < factorialQueryRepeat M N :=
    Nat.pos_of_mul_pos_left hprod
  have hPcard : 0 < (Finset.univ.filter (fun i : Fin N =>
      localProofTag (e.symm i))).card := by
    let s : S := Sum.inl (Sum.inl (Sum.inl ⟨⟨0, hlX⟩, 0⟩))
    have hs : localProofTag s := by
      simp [s, localProofTag]
    have hPes : localProofTag (e.symm (e s)) := by
      rw [e.symm_apply_apply]
      exact hs
    apply Finset.card_pos.mpr
    exact ⟨e s, by simpa using hPes⟩
  have hP : ∀ q, mixedQueryTargetIsProof (symbolQueryTarget (QV.query X R q)) ↔
      localProofTag (e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) := by
    intro q
    have hqLocal :
        commonTwoIndexQuerySlot basis hBf hB direction pivot X R q =
          e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
      rfl
    have htag := commonTwoIndex_queryTarget_isProof_iff
      basis hBf hB direction pivot X R q
    rw [hqLocal] at htag
    change mixedQueryTargetIsProof
        (symbolQueryTarget (QV.query X R q)) ↔
      localProofTag (e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) at htag
    exact htag
  have hUCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (QV.query X R q))
      (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R q) := by
    intro q
    exact symbolQueryLift_localView_compatible QV hbits X
      (binaryExtractInput z) (binaryDecodedProofNearest z) R q
  have hc' : V.acceptLocal X R c ∧ V.queryCompatible X R c := by
    simpa [exactWeightedAcceptingBaseCandidates, V] using hc
  have hCCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (QV.query X R q)) (c q) := by
    intro q
    exact (hc'.1).1 q
  have hUDecode' : ∀ q, mixedSymbolAnswer hbits
      (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R q) =
        uLocal (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
    intro q
    simpa only [V, commonRepeatedView] using hUDecode q
  have hCDecode' : ∀ q, mixedSymbolAnswer hbits (c q) =
      cLocal (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
    intro q
    simpa [commonRepeatedView] using hCDecode q
  have hEq := weightedProofRelativeDistance_eq_local_repeated
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (V := V) (x := X) (R := R)
    (P := fun i : Fin N => localProofTag (e.symm i))
    (T := fun q => symbolQueryTarget (QV.query X R q))
    hRepeat (fun _ => rfl) hP ht hProof hbits
    (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) c
    uLocal cLocal hUCompat hCCompat hUDecode' hCDecode' hPcard
  have hUAlg : ∀ q : Aalg,
      fieldSymbolDecode (F := F) (uLocal (e (Sum.inl q))) = some (
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ rX q) := by
    intro q
    let s : S := Sum.inl q
    let j : Fin (factorialQueryRepeat M N) :=
      ⟨0, by exact ht⟩
    let query : Fin (factorialQueryCount M) :=
      Fin.cast hRepeat (finProdFinEquiv (e s, j))
    have hlocal := commonRepeatedView_local_decode_at hRepeat e uLocal
      (fun q => mixedSymbolAnswer hbits
        (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R q))
      hUDecode s j
    have hview := symbolQueryLift_localView_eq QV hbits X
      (binaryExtractInput z) (binaryDecodedProofNearest z) R
    let qLocal : S :=
      commonTwoIndexQuerySlot basis hBf hB direction pivot X R query
    have hqLocal :
        commonTwoIndexQuerySlot basis hBf hB direction pivot X R query = s := by
      change e.symm ((finProdFinEquiv.symm (Fin.cast hRepeat.symm query)).1) = s
      dsimp [query]
      have hfst :
          (finProdFinEquiv.symm (finProdFinEquiv (e s, j))).1 = e s := by
        simp
      rw [hfst, e.symm_apply_apply]
    have hquery :
        commonTwoIndexQueryPosition basis hBf hB direction pivot X R query =
          Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
            (shortQueryPositionOfRandom hlX inputPoint direction pivot
              nodes nextLayer gamma₀ gamma₁ rX s) := by
      have hquery' := commonTwoIndexQueryPosition_eq_local basis hBf hB direction pivot X R query
      rw [hqLocal] at hquery'
      simpa [D, hX, hXle, hXf, hlX, rX, inputPoint, hinj, N, M, hRepeat,
        e, query, s, nodes, nextLayer, gamma₀, gamma₁] using hquery'
    have hcanonical := shortQueryCanonicalReadback_algebraic_of_unbundled
      hcard hlX inputPoint direction pivot nodes nextLayer gamma₀ gamma₁
      assignment constraint inputLocal proofLocal hencodeLocal rX q
    have hsource :
        fieldSymbolDecode (F := F)
          (mixedSymbolAnswer hbits
            (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R query)) =
          some (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ rX q) := by
      calc
        fieldSymbolDecode (F := F)
            (mixedSymbolAnswer hbits
              (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R query)) =
            fieldSymbolDecode (F := F)
              (QV.localView X (commonTwoIndexDecodedFieldProof hbits z) R query) := by
          simpa [V, commonTwoIndexDecodedFieldProof, combineProof] using
            congrArg (fieldSymbolDecode (F := F)) (congrFun hview query)
        _ = fieldSymbolDecode (F := F)
            (commonTwoIndexDecodedFieldProof hbits z
              (commonTwoIndexQueryPosition basis hBf hB direction pivot X R query)) := by
          simp only [PCP.QueryPCPVerifier.localView, QV, commonTwoIndexQueryVerifier]
        _ = fieldSymbolDecode (F := F)
            (combineProof inputLocal proofLocal
              (shortQueryPositionOfRandom hlX inputPoint direction pivot
                nodes nextLayer gamma₀ gamma₁ rX (Sum.inl q))) := by
          rw [hquery]
          rw [commonTwoIndex_decodedFieldProof_restrict_eq_combineProof
            hbits z (inputPadded_proofOracleLength_le_common X hXle)]
          rfl
        _ = some (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ rX q) := hcanonical
    have hlocal' :
        mixedSymbolAnswer hbits
            (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R query) =
          uLocal (e s) := by
      simpa [commonRepeatedView] using hlocal
    rw [hlocal'] at hsource
    simpa [s] using hsource
  have hfieldCode :
      ({view : Aalg → F | algebraicTestFieldAccepts pivot assignmentDegree constraintDegree
        nodes edgeRule₀ edgeRule₁ rX view}).Nonempty := by
    rcases algebraicTestFieldAccepts_nonempty pivot assignmentDegree constraintDegree
        nodes edgeRule₀ edgeRule₁ rX with ⟨view, hview⟩
    exact ⟨view, hview⟩
  have hfieldBinary := algebraicTestBinaryDistance_ge_fieldDistance_of_valid
    pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ rX hcard
    (fun q => uLocal (e (Sum.inl q)))
    (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ rX q) hUAlg
    (by
      refine ⟨fun q => cLocal (e (Sum.inl q)), ?_⟩
      exact hCAlg)
  have hbinaryLe := distanceToCode_le (C :=
      {view : Aalg → Fin (2 ^ answerBits) |
        algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
          edgeRule₀ edgeRule₁ rX view})
    (r := fun q => uLocal (e (Sum.inl q)))
    (c := fun q => cLocal (e (Sum.inl q))) hCAlg
  have hidentityField := algebraicTestFieldDistance_ge_identityTail
    hlX pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ rX
    (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ rX q) hfieldCode
  have hmis :
      ((Finset.univ : Finset Aalg).filter (fun q : Aalg =>
        uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card ≤
        (Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card := by
    let eA : Aalg ↪ Fin N :=
      ⟨fun q => e (Sum.inl q), by
        intro q₁ q₂ hq
        apply Sum.inl_injective
        exact e.injective hq⟩
    have hsub :
        ((Finset.univ : Finset Aalg).filter (fun q : Aalg =>
          uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).map eA ⊆
          (Finset.univ : Finset (Fin N)).filter (fun i : Fin N =>
            localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i) := by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨q, hq, rfl⟩
      have hq' : uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)) := by
        simpa using (Finset.mem_filter.mp hq).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hq'⟩
      change localProofTag (e.symm (e (Sum.inl q)))
      rw [e.symm_apply_apply]
      simp [localProofTag]
    have hcard := Finset.card_le_card hsub
    simpa [eA] using hcard
  have htagCard :
      (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card =
        Fintype.card Aalg + Fintype.card F :=
    localProofTag_reindexed_card e
  have htagPos : (0 : ℝ) <
      (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card := by
    rw [htagCard]
    positivity
  have hApos : (0 : ℝ) < (Fintype.card Aalg : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Aalg)
  have hfieldToMismatch :
      (Fintype.card Aalg : ℝ) *
          distanceToCode
            {view : Aalg → F | algebraicTestFieldAccepts pivot assignmentDegree
              constraintDegree nodes edgeRule₀ edgeRule₁ rX view}
        (fun q => algebraicTestFieldView assignment constraint direction pivot nodes
              nextLayer gamma₀ gamma₁ rX q) ≤
        (((Finset.univ : Finset Aalg).filter (fun q : Aalg =>
          uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card : ℝ) := by
    calc
      _ ≤ (Fintype.card Aalg : ℝ) * distanceToCode
          {view : Aalg → Fin (2 ^ answerBits) |
            algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
              edgeRule₀ edgeRule₁ rX view}
          (fun q => uLocal (e (Sum.inl q))) := by
        exact mul_le_mul_of_nonneg_left hfieldBinary (by positivity)
      _ ≤ (Fintype.card Aalg : ℝ) *
          PCP.RobustLTC.relativeDistance
            (fun q => uLocal (e (Sum.inl q)))
            (fun q => cLocal (e (Sum.inl q))) := by
        exact mul_le_mul_of_nonneg_left hbinaryLe (by positivity)
      _ = (((Finset.univ : Finset Aalg).filter (fun q : Aalg =>
          uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card : ℝ) := by
        simp only [PCP.RobustLTC.relativeDistance, PCP.RobustLTC.hammingDistance]
        field_simp [ne_of_gt hApos]
  have hnum :
      ((Finset.univ : Finset Aalg).filter (fun q : Aalg =>
        uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card ≤
        (Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card := hmis
  have hcardMismatch :
      (((Finset.univ : Finset Aalg).filter (fun q : Aalg =>
        uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) := by
    exact_mod_cast hnum
  have hidentity := hidentityField
  have hleft :
      (Fintype.card (identityQuerySlot F (5 * hX)) : ℝ) *
          distanceToCode
            {view : identityQuerySlot F (5 * hX) → F | algebraicIdentityAccepts view}
            (fun q : identityQuerySlot F (5 * hX) =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ rX (Sum.inr (Sum.inr (Sum.inr q)))) ≤
        ((Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) := by
    exact hidentity.trans (hfieldToMismatch.trans hcardMismatch)
  calc
    _ ≤ ((Finset.univ.filter (fun i : Fin N =>
        localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) := hleft
    _ = ((Finset.univ.filter (fun i : Fin N =>
        localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
        (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card *
        ((Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i))).card : ℝ) := by
      field_simp [ne_of_gt htagPos]
    _ = ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) *
        (((Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card) := by
      rw [htagCard]
      ring
    _ = ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
      rw [hEq]

set_option maxHeartbeats 12000000 in
theorem commonTwoIndex_zeroPropagation_to_weightedProofRelativeDistance
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (hProof : 0 < proofRepeat)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (assignment : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s))))
    (c : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
        2 * Fintype.card F)) → MixedQueryAnswer answerBits)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (symbolQueryLift
        (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) X R) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F :=
      structuredHNodes basis hXf
    let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
      fun j => wrappedDeBruijnLayerSuccessor hlX j
    let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
      fun _ x => x
    let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
      fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
    let Aalg := algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    (Fintype.card (zeroPropagationQueryIndex F
        (Fintype.card (Fin hX → ZMod 2))) : ℝ) *
        distanceToCode
          {view : zeroPropagationQueryIndex F
              (Fintype.card (Fin hX → ZMod 2)) → F |
            algebraicZeroPropagationAccepts constraintDegree nodes view}
          (fun q : zeroPropagationQueryIndex F
              (Fintype.card (Fin hX → ZMod 2)) =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ rX (Sum.inr (Sum.inr (Sum.inl q)))) ≤
      ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let Aalg := algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2))
  let I := proximityInputSlot direction pivot rX.lowLine inputPoint
  let : Fintype I := by
    letI : Finite I := Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := rX.lowLine) (assignmentPoint := inputPoint))
      (proximityInputWitness_injective hinj)
    exact Fintype.ofFinite _
  let : DecidableEq I := Classical.decEq I
  let : DecidableEq Aalg := Classical.decEq Aalg
  let S := Aalg ⊕ (F ⊕ I)
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  let e : S ≃ Fin N :=
    shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F :=
    structuredHNodes basis hXf
  let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
    fun j => wrappedDeBruijnLayerSuccessor hlX j
  let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun _ x => x
  let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
  let edgeRule₀ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let inputLocal : Fin n → Fin (2 ^ answerBits) := fun i =>
    boolSymbol hbits (binaryExtractInput z i)
  let proofLocal : Fin (proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) := fun j =>
    commonTwoIndexDecodedFieldProof hbits z
      (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
        (Fin.natAdd n j))
  have hencodeLocal : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proofLocal (proofOraclePosition x s) := by
    intro x s
    simpa [proofLocal] using hencode x s
  obtain ⟨uLocal, hUDecode⟩ :=
    commonTwoIndex_mixedLocalView_repeated_decode
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      X (binaryExtractInput z) (binaryDecodedProofNearest z) R
  obtain ⟨cLocal, hCaccept, hCDecode⟩ :=
    commonTwoIndex_mixedCandidate_repeated_decode
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      X R c hc
  have hslotEquiv :
      commonTwoIndexSlotEquiv basis hBf hB direction pivot X R = e := by
    dsimp [commonTwoIndexSlotEquiv, e, inputPoint, hinj, hXf, rX]
  have hCaccept' := hCaccept
  rw [hslotEquiv] at hCaccept'
  have hCAlg :
      algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ rX (fun q => cLocal (e (Sum.inl q))) := by
    have hCAlgRaw := hCaccept'.1
    dsimp [D, hX, hXle, hXf, hlX, nodes, edgeRule₀, edgeRule₁,
      commonTwoIndexEdgeRule₁, rX, inputPoint]
    exact hCAlgRaw
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have hprod : 0 < N * factorialQueryRepeat M N := by
    rw [hRepeat]
    exact hQ
  have ht : 0 < factorialQueryRepeat M N :=
    Nat.pos_of_mul_pos_left hprod
  have hPcard : 0 < (Finset.univ.filter (fun i : Fin N =>
      localProofTag (e.symm i))).card := by
    let s : S := Sum.inl (Sum.inl (Sum.inl ⟨⟨0, hlX⟩, 0⟩))
    have hs : localProofTag s := by
      simp [s, localProofTag]
    have hPes : localProofTag (e.symm (e s)) := by
      rw [e.symm_apply_apply]
      exact hs
    apply Finset.card_pos.mpr
    exact ⟨e s, by simpa using hPes⟩
  have hP : ∀ q, mixedQueryTargetIsProof (symbolQueryTarget (QV.query X R q)) ↔
      localProofTag (e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) := by
    intro q
    have hqLocal :
        commonTwoIndexQuerySlot basis hBf hB direction pivot X R q =
          e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
      rfl
    have htag := commonTwoIndex_queryTarget_isProof_iff
      basis hBf hB direction pivot X R q
    rw [hqLocal] at htag
    change mixedQueryTargetIsProof
        (symbolQueryTarget (QV.query X R q)) ↔
      localProofTag (e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) at htag
    exact htag
  have hUCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (QV.query X R q))
      (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R q) := by
    intro q
    exact symbolQueryLift_localView_compatible QV hbits X
      (binaryExtractInput z) (binaryDecodedProofNearest z) R q
  have hc' : V.acceptLocal X R c ∧ V.queryCompatible X R c := by
    simpa [exactWeightedAcceptingBaseCandidates, V] using hc
  have hCCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (QV.query X R q)) (c q) := by
    intro q
    exact (hc'.1).1 q
  have hUDecode' : ∀ q, mixedSymbolAnswer hbits
      (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R q) =
        uLocal (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
    intro q
    simpa only [V, commonRepeatedView] using hUDecode q
  have hCDecode' : ∀ q, mixedSymbolAnswer hbits (c q) =
      cLocal (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
    intro q
    simpa [commonRepeatedView] using hCDecode q
  have hEq := weightedProofRelativeDistance_eq_local_repeated
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (V := V) (x := X) (R := R)
    (P := fun i : Fin N => localProofTag (e.symm i))
    (T := fun q => symbolQueryTarget (QV.query X R q))
    hRepeat (fun _ => rfl) hP ht hProof hbits
    (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) c
    uLocal cLocal hUCompat hCCompat hUDecode' hCDecode' hPcard
  have hUAlg : ∀ q : Aalg,
      fieldSymbolDecode (F := F) (uLocal (e (Sum.inl q))) = some (
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ rX q) := by
    intro q
    let s : S := Sum.inl q
    let j : Fin (factorialQueryRepeat M N) :=
      ⟨0, by exact ht⟩
    let query : Fin (factorialQueryCount M) :=
      Fin.cast hRepeat (finProdFinEquiv (e s, j))
    have hlocal := commonRepeatedView_local_decode_at hRepeat e uLocal
      (fun q => mixedSymbolAnswer hbits
        (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R q))
      hUDecode s j
    have hview := symbolQueryLift_localView_eq QV hbits X
      (binaryExtractInput z) (binaryDecodedProofNearest z) R
    let qLocal : S :=
      commonTwoIndexQuerySlot basis hBf hB direction pivot X R query
    have hqLocal :
        commonTwoIndexQuerySlot basis hBf hB direction pivot X R query = s := by
      change e.symm ((finProdFinEquiv.symm (Fin.cast hRepeat.symm query)).1) = s
      dsimp [query]
      have hfst :
          (finProdFinEquiv.symm (finProdFinEquiv (e s, j))).1 = e s := by
        simp
      rw [hfst, e.symm_apply_apply]
    have hquery :
        commonTwoIndexQueryPosition basis hBf hB direction pivot X R query =
          Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
            (shortQueryPositionOfRandom hlX inputPoint direction pivot
              nodes nextLayer gamma₀ gamma₁ rX s) := by
      have hquery' := commonTwoIndexQueryPosition_eq_local basis hBf hB direction pivot X R query
      rw [hqLocal] at hquery'
      simpa [D, hX, hXle, hXf, hlX, rX, inputPoint, hinj, N, M, hRepeat,
        e, query, s, nodes, nextLayer, gamma₀, gamma₁] using hquery'
    have hcanonical := shortQueryCanonicalReadback_algebraic_of_unbundled
      hcard hlX inputPoint direction pivot nodes nextLayer gamma₀ gamma₁
      assignment constraint inputLocal proofLocal hencodeLocal rX q
    have hsource :
        fieldSymbolDecode (F := F)
          (mixedSymbolAnswer hbits
            (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R query)) =
          some (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ rX q) := by
      calc
        fieldSymbolDecode (F := F)
            (mixedSymbolAnswer hbits
              (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R query)) =
            fieldSymbolDecode (F := F)
              (QV.localView X (commonTwoIndexDecodedFieldProof hbits z) R query) := by
          simpa [V, commonTwoIndexDecodedFieldProof, combineProof] using
            congrArg (fieldSymbolDecode (F := F)) (congrFun hview query)
        _ = fieldSymbolDecode (F := F)
            (commonTwoIndexDecodedFieldProof hbits z
              (commonTwoIndexQueryPosition basis hBf hB direction pivot X R query)) := by
          simp only [PCP.QueryPCPVerifier.localView, QV, commonTwoIndexQueryVerifier]
        _ = fieldSymbolDecode (F := F)
            (combineProof inputLocal proofLocal
              (shortQueryPositionOfRandom hlX inputPoint direction pivot
                nodes nextLayer gamma₀ gamma₁ rX (Sum.inl q))) := by
          rw [hquery]
          rw [commonTwoIndex_decodedFieldProof_restrict_eq_combineProof
            hbits z (inputPadded_proofOracleLength_le_common X hXle)]
          rfl
        _ = some (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ rX q) := hcanonical
    have hlocal' :
        mixedSymbolAnswer hbits
            (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R query) =
          uLocal (e s) := by
      simpa [commonRepeatedView] using hlocal
    rw [hlocal'] at hsource
    simpa [s] using hsource
  have hfieldCode :
      ({view : Aalg → F | algebraicTestFieldAccepts pivot assignmentDegree constraintDegree
        nodes edgeRule₀ edgeRule₁ rX view}).Nonempty := by
    rcases algebraicTestFieldAccepts_nonempty pivot assignmentDegree constraintDegree
        nodes edgeRule₀ edgeRule₁ rX with ⟨view, hview⟩
    exact ⟨view, hview⟩
  have hfieldBinary := algebraicTestBinaryDistance_ge_fieldDistance_of_valid
    pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ rX hcard
    (fun q => uLocal (e (Sum.inl q)))
    (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ rX q) hUAlg
    (by
      refine ⟨fun q => cLocal (e (Sum.inl q)), ?_⟩
      exact hCAlg)
  have hbinaryLe := distanceToCode_le (C :=
      {view : Aalg → Fin (2 ^ answerBits) |
        algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
          edgeRule₀ edgeRule₁ rX view})
    (r := fun q => uLocal (e (Sum.inl q)))
    (c := fun q => cLocal (e (Sum.inl q))) hCAlg
  have hzeroField := algebraicTestFieldDistance_ge_zeroPropagation
    hlX pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ rX
    (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ rX q) hfieldCode
  have hmis :
      ((Finset.univ : Finset Aalg).filter (fun q : Aalg =>
        uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card ≤
        (Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card := by
    let eA : Aalg ↪ Fin N :=
      ⟨fun q => e (Sum.inl q), by
        intro q₁ q₂ hq
        apply Sum.inl_injective
        exact e.injective hq⟩
    have hsub :
        ((Finset.univ : Finset Aalg).filter (fun q : Aalg =>
          uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).map eA ⊆
          (Finset.univ : Finset (Fin N)).filter (fun i : Fin N =>
            localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i) := by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨q, hq, rfl⟩
      have hq' : uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)) := by
        simpa using (Finset.mem_filter.mp hq).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hq'⟩
      change localProofTag (e.symm (e (Sum.inl q)))
      rw [e.symm_apply_apply]
      simp [localProofTag]
    have hcard := Finset.card_le_card hsub
    simpa [eA] using hcard
  have htagCard :
      (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card =
        Fintype.card Aalg + Fintype.card F :=
    localProofTag_reindexed_card e
  have htagPos : (0 : ℝ) <
      (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card := by
    rw [htagCard]
    positivity
  have hApos : (0 : ℝ) < (Fintype.card Aalg : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Aalg)
  have hfieldToMismatch :
      (Fintype.card Aalg : ℝ) *
          distanceToCode
            {view : Aalg → F | algebraicTestFieldAccepts pivot assignmentDegree
              constraintDegree nodes edgeRule₀ edgeRule₁ rX view}
        (fun q => algebraicTestFieldView assignment constraint direction pivot nodes
              nextLayer gamma₀ gamma₁ rX q) ≤
        (((Finset.univ : Finset Aalg).filter (fun q : Aalg =>
          uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card : ℝ) := by
    calc
      _ ≤ (Fintype.card Aalg : ℝ) * distanceToCode
          {view : Aalg → Fin (2 ^ answerBits) |
            algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
              edgeRule₀ edgeRule₁ rX view}
          (fun q => uLocal (e (Sum.inl q))) := by
        exact mul_le_mul_of_nonneg_left hfieldBinary (by positivity)
      _ ≤ (Fintype.card Aalg : ℝ) *
          PCP.RobustLTC.relativeDistance
            (fun q => uLocal (e (Sum.inl q)))
            (fun q => cLocal (e (Sum.inl q))) := by
        exact mul_le_mul_of_nonneg_left hbinaryLe (by positivity)
      _ = (((Finset.univ : Finset Aalg).filter (fun q : Aalg =>
          uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card : ℝ) := by
        simp only [PCP.RobustLTC.relativeDistance, PCP.RobustLTC.hammingDistance]
        field_simp [ne_of_gt hApos]
  have hnum :
      ((Finset.univ : Finset Aalg).filter (fun q : Aalg =>
        uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card ≤
        (Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card := hmis
  have hcardMismatch :
      (((Finset.univ : Finset Aalg).filter (fun q : Aalg =>
        uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) := by
    exact_mod_cast hnum
  have hzero := hzeroField
  have hleft :
      (Fintype.card (zeroPropagationQueryIndex F
          (Fintype.card (Fin hX → ZMod 2))) : ℝ) *
          distanceToCode
            {view : zeroPropagationQueryIndex F
                (Fintype.card (Fin hX → ZMod 2)) → F |
              algebraicZeroPropagationAccepts constraintDegree nodes view}
            (fun q : zeroPropagationQueryIndex F
                (Fintype.card (Fin hX → ZMod 2)) =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ rX (Sum.inr (Sum.inr (Sum.inl q)))) ≤
        ((Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) := by
    exact hzero.trans (hfieldToMismatch.trans hcardMismatch)
  calc
    _ ≤ ((Finset.univ.filter (fun i : Fin N =>
        localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) := hleft
    _ = ((Finset.univ.filter (fun i : Fin N =>
        localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
        (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card *
        ((Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i))).card : ℝ) := by
      field_simp [ne_of_gt htagPos]
    _ = ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) *
        (((Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card) := by
      rw [htagCard]
      ring
    _ = ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
      rw [hEq]

set_option maxHeartbeats 12000000 in
theorem commonTwoIndex_edge_to_weightedProofRelativeDistance
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (hProof : 0 < proofRepeat)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (assignment : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s))))
    (c : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
        2 * Fintype.card F)) → MixedQueryAnswer answerBits)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (symbolQueryLift
        (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) X R) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F :=
      structuredHNodes basis hXf
    let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
      fun j => wrappedDeBruijnLayerSuccessor hlX j
    let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
      fun _ x => x
    let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
      fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
    let Aalg := algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    let edgeRule₀ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
      structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
    let edgeRule₁ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
      commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
    (Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) *
        distanceToCode
          {view : edgeQuerySlot F (5 * hX) → F |
            algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ rX view}
          (fun q : edgeQuerySlot F (5 * hX) =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ rX (Sum.inr (Sum.inl q))) ≤
      ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let Aalg := algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2))
  let I := proximityInputSlot direction pivot rX.lowLine inputPoint
  let : Fintype I := by
    letI : Finite I := Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := rX.lowLine) (assignmentPoint := inputPoint))
      (proximityInputWitness_injective hinj)
    exact Fintype.ofFinite _
  let : DecidableEq I := Classical.decEq I
  let : DecidableEq Aalg := Classical.decEq Aalg
  let S := Aalg ⊕ (F ⊕ I)
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  let e : S ≃ Fin N :=
    shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F :=
    structuredHNodes basis hXf
  let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
    fun j => wrappedDeBruijnLayerSuccessor hlX j
  let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun _ x => x
  let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
  let edgeRule₀ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let inputLocal : Fin n → Fin (2 ^ answerBits) := fun i =>
    boolSymbol hbits (binaryExtractInput z i)
  let proofLocal : Fin (proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) := fun j =>
    commonTwoIndexDecodedFieldProof hbits z
      (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
        (Fin.natAdd n j))
  have hencodeLocal : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proofLocal (proofOraclePosition x s) := by
    intro x s
    simpa [proofLocal] using hencode x s
  obtain ⟨uLocal, hUDecode⟩ :=
    commonTwoIndex_mixedLocalView_repeated_decode
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      X (binaryExtractInput z) (binaryDecodedProofNearest z) R
  obtain ⟨cLocal, hCaccept, hCDecode⟩ :=
    commonTwoIndex_mixedCandidate_repeated_decode
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      X R c hc
  have hslotEquiv :
      commonTwoIndexSlotEquiv basis hBf hB direction pivot X R = e := by
    dsimp [commonTwoIndexSlotEquiv, e, inputPoint, hinj, hXf, rX]
  have hCaccept' := hCaccept
  rw [hslotEquiv] at hCaccept'
  have hCAlg :
      algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ rX (fun q => cLocal (e (Sum.inl q))) := by
    have hCAlgRaw := hCaccept'.1
    dsimp [D, hX, hXle, hXf, hlX, nodes, edgeRule₀, edgeRule₁,
      commonTwoIndexEdgeRule₁, rX, inputPoint]
    exact hCAlgRaw
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have hprod : 0 < N * factorialQueryRepeat M N := by
    rw [hRepeat]
    exact hQ
  have ht : 0 < factorialQueryRepeat M N :=
    Nat.pos_of_mul_pos_left hprod
  have hPcard : 0 < (Finset.univ.filter (fun i : Fin N =>
      localProofTag (e.symm i))).card := by
    let s : S := Sum.inl (Sum.inl (Sum.inl ⟨⟨0, hlX⟩, 0⟩))
    have hs : localProofTag s := by
      simp [s, localProofTag]
    have hPes : localProofTag (e.symm (e s)) := by
      rw [e.symm_apply_apply]
      exact hs
    apply Finset.card_pos.mpr
    exact ⟨e s, by simpa using hPes⟩
  have hP : ∀ q, mixedQueryTargetIsProof (symbolQueryTarget (QV.query X R q)) ↔
      localProofTag (e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) := by
    intro q
    have hqLocal :
        commonTwoIndexQuerySlot basis hBf hB direction pivot X R q =
          e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
      rfl
    have htag := commonTwoIndex_queryTarget_isProof_iff
      basis hBf hB direction pivot X R q
    rw [hqLocal] at htag
    change mixedQueryTargetIsProof
        (symbolQueryTarget (QV.query X R q)) ↔
      localProofTag (e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) at htag
    exact htag
  have hUCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (QV.query X R q))
      (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R q) := by
    intro q
    exact symbolQueryLift_localView_compatible QV hbits X
      (binaryExtractInput z) (binaryDecodedProofNearest z) R q
  have hc' : V.acceptLocal X R c ∧ V.queryCompatible X R c := by
    simpa [exactWeightedAcceptingBaseCandidates, V] using hc
  have hCCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (QV.query X R q)) (c q) := by
    intro q
    exact (hc'.1).1 q
  have hUDecode' : ∀ q, mixedSymbolAnswer hbits
      (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R q) =
        uLocal (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
    intro q
    simpa only [V, commonRepeatedView] using hUDecode q
  have hCDecode' : ∀ q, mixedSymbolAnswer hbits (c q) =
      cLocal (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
    intro q
    simpa [commonRepeatedView] using hCDecode q
  have hEq := weightedProofRelativeDistance_eq_local_repeated
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (V := V) (x := X) (R := R)
    (P := fun i : Fin N => localProofTag (e.symm i))
    (T := fun q => symbolQueryTarget (QV.query X R q))
    hRepeat (fun _ => rfl) hP ht hProof hbits
    (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) c
    uLocal cLocal hUCompat hCCompat hUDecode' hCDecode' hPcard
  have hUAlg : ∀ q : Aalg,
      fieldSymbolDecode (F := F) (uLocal (e (Sum.inl q))) = some (
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ rX q) := by
    intro q
    let s : S := Sum.inl q
    let j : Fin (factorialQueryRepeat M N) :=
      ⟨0, by exact ht⟩
    let query : Fin (factorialQueryCount M) :=
      Fin.cast hRepeat (finProdFinEquiv (e s, j))
    have hlocal := commonRepeatedView_local_decode_at hRepeat e uLocal
      (fun q => mixedSymbolAnswer hbits
        (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R q))
      hUDecode s j
    have hview := symbolQueryLift_localView_eq QV hbits X
      (binaryExtractInput z) (binaryDecodedProofNearest z) R
    let qLocal : S :=
      commonTwoIndexQuerySlot basis hBf hB direction pivot X R query
    have hqLocal :
        commonTwoIndexQuerySlot basis hBf hB direction pivot X R query = s := by
      change e.symm ((finProdFinEquiv.symm (Fin.cast hRepeat.symm query)).1) = s
      dsimp [query]
      have hfst :
          (finProdFinEquiv.symm (finProdFinEquiv (e s, j))).1 = e s := by
        simp
      rw [hfst, e.symm_apply_apply]
    have hquery :
        commonTwoIndexQueryPosition basis hBf hB direction pivot X R query =
          Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
            (shortQueryPositionOfRandom hlX inputPoint direction pivot
              nodes nextLayer gamma₀ gamma₁ rX s) := by
      have hquery' := commonTwoIndexQueryPosition_eq_local basis hBf hB direction pivot X R query
      rw [hqLocal] at hquery'
      simpa [D, hX, hXle, hXf, hlX, rX, inputPoint, hinj, N, M, hRepeat,
        e, query, s, nodes, nextLayer, gamma₀, gamma₁] using hquery'
    have hcanonical := shortQueryCanonicalReadback_algebraic_of_unbundled
      hcard hlX inputPoint direction pivot nodes nextLayer gamma₀ gamma₁
      assignment constraint inputLocal proofLocal hencodeLocal rX q
    have hsource :
        fieldSymbolDecode (F := F)
          (mixedSymbolAnswer hbits
            (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R query)) =
          some (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ rX q) := by
      calc
        fieldSymbolDecode (F := F)
            (mixedSymbolAnswer hbits
              (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R query)) =
            fieldSymbolDecode (F := F)
              (QV.localView X (commonTwoIndexDecodedFieldProof hbits z) R query) := by
          simpa [V, commonTwoIndexDecodedFieldProof, combineProof] using
            congrArg (fieldSymbolDecode (F := F)) (congrFun hview query)
        _ = fieldSymbolDecode (F := F)
            (commonTwoIndexDecodedFieldProof hbits z
              (commonTwoIndexQueryPosition basis hBf hB direction pivot X R query)) := by
          simp only [PCP.QueryPCPVerifier.localView, QV, commonTwoIndexQueryVerifier]
        _ = fieldSymbolDecode (F := F)
            (combineProof inputLocal proofLocal
              (shortQueryPositionOfRandom hlX inputPoint direction pivot
                nodes nextLayer gamma₀ gamma₁ rX (Sum.inl q))) := by
          rw [hquery]
          rw [commonTwoIndex_decodedFieldProof_restrict_eq_combineProof
            hbits z (inputPadded_proofOracleLength_le_common X hXle)]
          rfl
        _ = some (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ rX q) := hcanonical
    have hlocal' :
        mixedSymbolAnswer hbits
            (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R query) =
          uLocal (e s) := by
      simpa [commonRepeatedView] using hlocal
    rw [hlocal'] at hsource
    simpa [s] using hsource
  have hfieldCode :
      ({view : Aalg → F | algebraicTestFieldAccepts pivot assignmentDegree constraintDegree
        nodes edgeRule₀ edgeRule₁ rX view}).Nonempty := by
    rcases algebraicTestFieldAccepts_nonempty pivot assignmentDegree constraintDegree
        nodes edgeRule₀ edgeRule₁ rX with ⟨view, hview⟩
    exact ⟨view, hview⟩
  have hfieldBinary := algebraicTestBinaryDistance_ge_fieldDistance_of_valid
    pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ rX hcard
    (fun q => uLocal (e (Sum.inl q)))
    (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ rX q) hUAlg
    (by
      refine ⟨fun q => cLocal (e (Sum.inl q)), ?_⟩
      exact hCAlg)
  have hbinaryLe := distanceToCode_le (C :=
      {view : Aalg → Fin (2 ^ answerBits) |
        algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
          edgeRule₀ edgeRule₁ rX view})
    (r := fun q => uLocal (e (Sum.inl q)))
    (c := fun q => cLocal (e (Sum.inl q))) hCAlg
  have hedgeField := algebraicTestFieldDistance_ge_edge
    hlX pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ rX
    (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ rX q) hfieldCode
  have hmis :
      ((Finset.univ : Finset Aalg).filter (fun q : Aalg =>
        uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card ≤
        (Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card := by
    let eA : Aalg ↪ Fin N :=
      ⟨fun q => e (Sum.inl q), by
        intro q₁ q₂ hq
        apply Sum.inl_injective
        exact e.injective hq⟩
    have hsub :
        ((Finset.univ : Finset Aalg).filter (fun q : Aalg =>
          uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).map eA ⊆
          (Finset.univ : Finset (Fin N)).filter (fun i : Fin N =>
            localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i) := by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨q, hq, rfl⟩
      have hq' : uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)) := by
        simpa using (Finset.mem_filter.mp hq).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hq'⟩
      change localProofTag (e.symm (e (Sum.inl q)))
      rw [e.symm_apply_apply]
      simp [localProofTag]
    have hcard := Finset.card_le_card hsub
    simpa [eA] using hcard
  have htagCard :
      (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card =
        Fintype.card Aalg + Fintype.card F :=
    localProofTag_reindexed_card e
  have htagPos : (0 : ℝ) <
      (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card := by
    rw [htagCard]
    positivity
  have hApos : (0 : ℝ) < (Fintype.card Aalg : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Aalg)
  have hfieldToMismatch :
      (Fintype.card Aalg : ℝ) *
          distanceToCode
            {view : Aalg → F | algebraicTestFieldAccepts pivot assignmentDegree
              constraintDegree nodes edgeRule₀ edgeRule₁ rX view}
        (fun q => algebraicTestFieldView assignment constraint direction pivot nodes
              nextLayer gamma₀ gamma₁ rX q) ≤
        (((Finset.univ : Finset Aalg).filter (fun q : Aalg =>
          uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card : ℝ) := by
    calc
      _ ≤ (Fintype.card Aalg : ℝ) * distanceToCode
          {view : Aalg → Fin (2 ^ answerBits) |
            algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
              edgeRule₀ edgeRule₁ rX view}
          (fun q => uLocal (e (Sum.inl q))) := by
        exact mul_le_mul_of_nonneg_left hfieldBinary (by positivity)
      _ ≤ (Fintype.card Aalg : ℝ) *
          PCP.RobustLTC.relativeDistance
            (fun q => uLocal (e (Sum.inl q)))
            (fun q => cLocal (e (Sum.inl q))) := by
        exact mul_le_mul_of_nonneg_left hbinaryLe (by positivity)
      _ = (((Finset.univ : Finset Aalg).filter (fun q : Aalg =>
          uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card : ℝ) := by
        simp only [PCP.RobustLTC.relativeDistance, PCP.RobustLTC.hammingDistance]
        field_simp [ne_of_gt hApos]
  have hnum :
      ((Finset.univ : Finset Aalg).filter (fun q : Aalg =>
        uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card ≤
        (Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card := hmis
  have hcardMismatch :
      (((Finset.univ : Finset Aalg).filter (fun q : Aalg =>
        uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) := by
    exact_mod_cast hnum
  have hedge := hedgeField
  have hleft :
      (Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) *
          distanceToCode
            {view : edgeQuerySlot F (5 * hX) → F |
              algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ rX view}
            (fun q : edgeQuerySlot F (5 * hX) =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ rX (Sum.inr (Sum.inl q))) ≤
        ((Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) := by
    exact hedge.trans (hfieldToMismatch.trans hcardMismatch)
  calc
    _ ≤ ((Finset.univ.filter (fun i : Fin N =>
        localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) := hleft
    _ = ((Finset.univ.filter (fun i : Fin N =>
        localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
        (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card *
        ((Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i))).card : ℝ) := by
      field_simp [ne_of_gt htagPos]
    _ = ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) *
        (((Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card) := by
      rw [htagCard]
      ring
    _ = ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
      rw [hEq]
set_option maxHeartbeats 12000000 in
theorem commonTwoIndex_terminal_identityField_to_exactWeightedProofDistanceToAccept_avg_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (hProof : 0 < proofRepeat)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (assignment : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s)))) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
    let Aalg := algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    let identityDistance :
        AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      distanceToCode
        {view : identityQuerySlot F (5 * hX) → F | algebraicIdentityAccepts view}
        (fun q : identityQuerySlot F (5 * hX) =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inr (Sum.inr q))))
    (Fintype.card (identityQuerySlot F (5 * hX)) : ℝ) /
        ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) *
        Probability.avg identityDistance ≤
      Probability.avg (fun R =>
        exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R)) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
  let Aalg := algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2))
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  let identityDistance :
      AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : identityQuerySlot F (5 * hX) → F | algebraicIdentityAccepts view}
      (fun q : identityQuerySlot F (5 * hX) =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inr (Sum.inr q))))
  let u := fun R =>
    V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R
  let cardIdentity : ℝ := Fintype.card (identityQuerySlot F (5 * hX))
  let cardProof : ℝ := ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ)
  have hcardProof : 0 < cardProof := by
    dsimp [cardProof]
    positivity
  have hC : ∀ R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot,
      (exactWeightedAcceptingBaseCandidates V X R).Nonempty := by
    intro R
    rcases commonTwoIndex_mixedAcceptingCode_nonempty
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        hcard X R with ⟨view, hview⟩
    exact ⟨view, by simpa [V, QV, exactWeightedAcceptingBaseCandidates] using hview⟩
  have hbase : ∀ R, ∀ c ∈ exactWeightedAcceptingBaseCandidates V X R,
      cardIdentity / cardProof * identityDistance R ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c := by
    intro R c hc
    have hfixed := commonTwoIndex_terminal_identityField_to_weightedProofRelativeDistance
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      hProof basis hh4 hBf hB hGateCardCommon hbits hcard direction pivot X z R
      assignment constraint hencode c hc
    have hfixed' : cardIdentity * identityDistance R ≤ cardProof *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c := by
      simpa only [cardIdentity, cardProof, identityDistance, u, V, QV, rX, nodes,
        nextLayer, gamma₀, gamma₁, D, hX, hXle, hXf, hlX] using hfixed
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hcardProof).2
    calc
      cardIdentity * identityDistance R ≤ cardProof *
          weightedProofRelativeDistance (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V X R (u R) c := hfixed'
      _ = weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c * cardProof := by ring
  have hfold : ∀ R, cardIdentity / cardProof * identityDistance R ≤
      exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V X R (u R) := by
    intro R
    exact exactWeightedProofDistanceToAccept_ge_of_candidate_lower_bound
      V X R (u R) (hC R) (hbase R)
  have hresult : cardIdentity / cardProof * Probability.avg identityDistance ≤
      Probability.avg (fun R => exactWeightedProofDistanceToAccept
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R (u R)) := by
    calc
      cardIdentity / cardProof * Probability.avg identityDistance =
          Probability.avg (fun R => cardIdentity / cardProof * identityDistance R) := by
        rw [Probability.avg_mul_left]
      _ ≤ Probability.avg (fun R => exactWeightedProofDistanceToAccept
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R (u R)) :=
        Probability.avg_le_avg hfold
  simpa only [cardIdentity, cardProof, identityDistance, u, V, QV, rX, nodes,
    nextLayer, gamma₀, gamma₁, D, hX, hXle, hXf, hlX] using hresult

set_option maxHeartbeats 12000000 in
theorem commonTwoIndex_zeroPropagation_to_exactWeightedProofDistanceToAccept_avg_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (hProof : 0 < proofRepeat)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (assignment : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s)))) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
    let Aalg := algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    let zeroDistance :
        AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      distanceToCode
        {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
          algebraicZeroPropagationAccepts constraintDegree nodes view}
        (fun q : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inr (Sum.inl q))))
    (Fintype.card (zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2))) : ℝ) /
        ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) *
        Probability.avg zeroDistance ≤
      Probability.avg (fun R =>
        exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R)) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
  let Aalg := algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2))
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  let zeroDistance :
      AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
          algebraicZeroPropagationAccepts constraintDegree nodes view}
      (fun q : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inr (Sum.inl q))))
  let u := fun R =>
    V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R
  let cardZero : ℝ :=
    Fintype.card (zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)))
  let cardProof : ℝ := ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ)
  have hcardProof : 0 < cardProof := by
    dsimp [cardProof]
    positivity
  have hC : ∀ R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot,
      (exactWeightedAcceptingBaseCandidates V X R).Nonempty := by
    intro R
    rcases commonTwoIndex_mixedAcceptingCode_nonempty
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        hcard X R with ⟨view, hview⟩
    exact ⟨view, by simpa [V, QV, exactWeightedAcceptingBaseCandidates] using hview⟩
  have hbase : ∀ R, ∀ c ∈ exactWeightedAcceptingBaseCandidates V X R,
      cardZero / cardProof * zeroDistance R ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c := by
    intro R c hc
    have hfixed := commonTwoIndex_zeroPropagation_to_weightedProofRelativeDistance
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      hProof basis hh4 hBf hB hGateCardCommon hbits hcard direction pivot X z R
      assignment constraint hencode c hc
    have hfixed' : cardZero * zeroDistance R ≤ cardProof *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c := by
      simpa only [cardZero, cardProof, zeroDistance, u, V, QV, rX, nodes,
        nextLayer, gamma₀, gamma₁, D, hX, hXle, hXf, hlX] using hfixed
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hcardProof).2
    calc
      cardZero * zeroDistance R ≤ cardProof *
          weightedProofRelativeDistance (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V X R (u R) c := hfixed'
      _ = weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c * cardProof := by ring
  have hfold : ∀ R, cardZero / cardProof * zeroDistance R ≤
      exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V X R (u R) := by
    intro R
    exact exactWeightedProofDistanceToAccept_ge_of_candidate_lower_bound
      V X R (u R) (hC R) (hbase R)
  have hresult : cardZero / cardProof * Probability.avg zeroDistance ≤
      Probability.avg (fun R => exactWeightedProofDistanceToAccept
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R (u R)) := by
    calc
      cardZero / cardProof * Probability.avg zeroDistance =
          Probability.avg (fun R => cardZero / cardProof * zeroDistance R) := by
        rw [Probability.avg_mul_left]
      _ ≤ Probability.avg (fun R => exactWeightedProofDistanceToAccept
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R (u R)) :=
        Probability.avg_le_avg hfold
  simpa only [cardZero, cardProof, zeroDistance, u, V, QV, rX, nodes,
    nextLayer, gamma₀, gamma₁, D, hX, hXle, hXf, hlX] using hresult
set_option maxHeartbeats 12000000 in
theorem commonTwoIndex_edge_to_exactWeightedProofDistanceToAccept_avg_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (hProof : 0 < proofRepeat)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (assignment : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s)))) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
    let edgeRule₀ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
      structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
    let edgeRule₁ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
      commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
    let Aalg := algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    let edgeDistance :
        AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      distanceToCode
        {view : edgeQuerySlot F (5 * hX) → F |
          algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ (rX R) view}
        (fun q : edgeQuerySlot F (5 * hX) =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inl q)))
    (Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) /
        ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) *
        Probability.avg edgeDistance ≤
      Probability.avg (fun R =>
        exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R)) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
  let edgeRule₀ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let Aalg := algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2))
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  let edgeDistance :
      AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : edgeQuerySlot F (5 * hX) → F |
          algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ (rX R) view}
      (fun q : edgeQuerySlot F (5 * hX) =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inl q)))
  let u := fun R =>
    V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R
  let cardEdge : ℝ :=
    Fintype.card (edgeQuerySlot F (5 * hX))
  let cardProof : ℝ := ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ)
  have hcardProof : 0 < cardProof := by
    dsimp [cardProof]
    positivity
  have hC : ∀ R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot,
      (exactWeightedAcceptingBaseCandidates V X R).Nonempty := by
    intro R
    rcases commonTwoIndex_mixedAcceptingCode_nonempty
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        hcard X R with ⟨view, hview⟩
    exact ⟨view, by simpa [V, QV, exactWeightedAcceptingBaseCandidates] using hview⟩
  have hbase : ∀ R, ∀ c ∈ exactWeightedAcceptingBaseCandidates V X R,
      cardEdge / cardProof * edgeDistance R ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c := by
    intro R c hc
    have hfixed := commonTwoIndex_edge_to_weightedProofRelativeDistance
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      hProof basis hh4 hBf hB hGateCardCommon hbits hcard direction pivot X z R
      assignment constraint hencode c hc
    have hfixed' : cardEdge * edgeDistance R ≤ cardProof *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c := by
      simpa only [cardEdge, cardProof, edgeDistance, u, V, QV, rX, edgeRule₀, edgeRule₁, nodes,
        nextLayer, gamma₀, gamma₁, D, hX, hXle, hXf, hlX] using hfixed
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hcardProof).2
    calc
      cardEdge * edgeDistance R ≤ cardProof *
          weightedProofRelativeDistance (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V X R (u R) c := hfixed'
      _ = weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c * cardProof := by ring
  have hfold : ∀ R, cardEdge / cardProof * edgeDistance R ≤
      exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V X R (u R) := by
    intro R
    exact exactWeightedProofDistanceToAccept_ge_of_candidate_lower_bound
      V X R (u R) (hC R) (hbase R)
  have hresult : cardEdge / cardProof * Probability.avg edgeDistance ≤
      Probability.avg (fun R => exactWeightedProofDistanceToAccept
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R (u R)) := by
    calc
      cardEdge / cardProof * Probability.avg edgeDistance =
          Probability.avg (fun R => cardEdge / cardProof * edgeDistance R) := by
        rw [Probability.avg_mul_left]
      _ ≤ Probability.avg (fun R => exactWeightedProofDistanceToAccept
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R (u R)) :=
        Probability.avg_le_avg hfold
  simpa only [cardEdge, cardProof, edgeDistance, u, V, QV, rX, edgeRule₀, edgeRule₁, nodes,
    nextLayer, gamma₀, gamma₁, D, hX, hXle, hXf, hlX] using hresult

theorem commonTwoIndex_invalid_exactWeightedProofDistanceToAccept_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (hProof : 0 < proofRepeat)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (p : Fin (proofOracleLength F
      (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1))
    (hbad : fieldSymbolDecode (F := F)
      (commonTwoIndexDecodedFieldProof hbits z
        (Fin.castLE
          (inputPadded_proofOracleLength_le_common X
            (commonTwoIndexRouteDimension_le X hB))
          (Fin.natAdd n p))) = none) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)))
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    (1 / ((Aalg + Fintype.card F : ℕ) : ℝ)) ≤
      exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V X R
        (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2)))
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let MV := symbolQueryLift QV hbits
  have hC : (exactWeightedAcceptingBaseCandidates MV X R).Nonempty := by
    rcases commonTwoIndex_mixedAcceptingCode_nonempty
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        hcard X R with ⟨view, hview⟩
    exact ⟨view, by simpa [MV, exactWeightedAcceptingBaseCandidates] using hview⟩
  have hbase : ∀ c ∈ exactWeightedAcceptingBaseCandidates MV X R,
      1 / ((Aalg + Fintype.card F : ℕ) : ℝ) ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) MV X R
          (MV.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
    intro c hc
    exact commonTwoIndex_invalid_weightedProofRelativeDistance_ge
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) hProof basis hh4 hBf hB
      hGateCardCommon hbits direction pivot X z R hdir p hbad c hc
  exact exactWeightedProofDistanceToAccept_ge_of_candidate_lower_bound
    MV X R (MV.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R)
    hC hbase

theorem commonTwoIndex_invalid_exactWeightedDistanceToCode_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hn : 0 < n)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (p : Fin (proofOracleLength F
      (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1))
    (hbad : fieldSymbolDecode (F := F)
      (commonTwoIndexDecodedFieldProof hbits z
        (Fin.castLE
          (inputPadded_proofOracleLength_le_common X
            (commonTwoIndexRouteDimension_le X hB))
          (Fin.natAdd n p))) = none) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)))
    let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F
    let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
      rw [proofOracleLength_eq]
      have hBpos : 0 < B := by
        exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
      positivity
    ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total *
        (1 / ((Aalg + Fintype.card F : ℕ) : ℝ)) ≤
      RobustLTC.distanceToCode
        {w | exactWeightedAcceptLocal V hn hProofLen hInput hProof X R w}
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R)) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2)))
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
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
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have htotal : (0 : ℝ) < total := by
    dsimp [total, weightedQueryCount]
    have hsum : 0 < inputRepeat + proofRepeat := by omega
    exact_mod_cast Nat.mul_pos hQ hsum
  have hP : 0 < (weightedProofCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V X R).card := by
    have hcarrier := commonTwoIndex_weightedProofCarrier_card
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits direction pivot X R
    rw [hcarrier]
    have hF : 0 < Fintype.card F := Fintype.card_pos
    have hprod : 0 < N * factorialQueryRepeat M N := by
      rw [hRepeat]
      exact hQ
    have ht : 0 < factorialQueryRepeat M N :=
      Nat.pos_of_mul_pos_left hprod
    have hAcard : 0 < Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) + Fintype.card F := by
      positivity
    exact Nat.mul_pos (Nat.mul_pos hProof ht) hAcard
  have hC : (exactWeightedAcceptingBaseCandidates V X R).Nonempty := by
    rcases commonTwoIndex_mixedAcceptingCode_nonempty
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        hcard X R with ⟨view, hview⟩
    exact ⟨view, by simpa [V, QV, exactWeightedAcceptingBaseCandidates] using hview⟩
  have hproof := commonTwoIndex_invalid_exactWeightedProofDistanceToAccept_ge
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    hProof basis hh4 hBf hB hGateCardCommon hbits hcard direction pivot X z R hdir p hbad
  have hweight : 0 ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total := by
    exact div_nonneg (by positivity) (le_of_lt htotal)
  have hdist := exactWeightedDistanceToAccept_ge_of_proof_distance
    V hQ hn hProofLen hInput hProof X R
      (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) hP hC
  calc
    ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total *
        (1 / ((Aalg + Fintype.card F : ℕ) : ℝ)) ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total *
        exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) :=
      mul_le_mul_of_nonneg_left hproof hweight
    _ ≤ RobustLTC.distanceToCode
        {w | exactWeightedAcceptLocal V hn hProofLen hInput hProof X R w}
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R)) := hdist

theorem commonTwoIndex_invalid_exactWeightedBinaryDistance_avg_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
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
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (p : Fin (proofOracleLength F
      (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1))
    (hbad : fieldSymbolDecode (F := F)
      (commonTwoIndexDecodedFieldProof hbits z
        (Fin.castLE
          (inputPadded_proofOracleLength_le_common X
            (commonTwoIndexRouteDimension_le X hB))
          (Fin.natAdd n p))) = none) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)))
    let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F
    let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
      rw [proofOracleLength_eq]
      have hBpos : 0 < B := by
        exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
      positivity
    spielmanRobustFactor answerBits *
        Probability.avg (fun R =>
          ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V X R).card : ℝ) / total *
            (1 / ((Aalg + Fintype.card F : ℕ) : ℝ))) ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2)))
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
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
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  let rho : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V X R).card : ℝ) / total *
      (1 / ((Aalg + Fintype.card F : ℕ) : ℝ))
  have hfixed : ∀ R, rho R ≤
      RobustLTC.distanceToCode
        {w | exactWeightedAcceptLocal V hn hProofLen hInput hProof X R w}
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R)) := by
    intro R
    simpa only [rho] using
      (commonTwoIndex_invalid_exactWeightedDistanceToCode_ge
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hcard direction pivot
        hn hInput hProof X z R hdir p hbad)
  have hC : ∀ R, Set.Nonempty {c | V.acceptLocal X R c ∧ V.queryCompatible X R c} := by
    intro R
    rcases commonTwoIndex_mixedAcceptingCode_nonempty
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        hcard X R with ⟨view, hview⟩
    exact ⟨view, by simpa [V, QV, exactWeightedAcceptingBaseCandidates] using hview⟩
  have hbin := exactWeightedBinaryLocalDistToAccept_avg_ge_of_distanceToCode
    V hQ hn hProofLen hInput hProof hA X (fun _ => z)
    hfixed hC (le_refl (Probability.avg rho))
  change spielmanRobustFactor answerBits * Probability.avg rho ≤
    Probability.avg (fun R => binaryLocalDistToAccept
      (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R)
  exact hbin

theorem commonTwoIndex_invalid_exactWeightedProofCarrier_avg_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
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
    (X : CircuitValueInput n) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)))
    let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F
    let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    (proofRepeat : ℝ) /
        ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
        (inputRepeat + proofRepeat : ℝ) ≤
      Probability.avg (fun R =>
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) / total *
          (1 / ((Aalg + Fintype.card F : ℕ) : ℝ))) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2)))
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have hsumReal : 0 < (inputRepeat + proofRepeat : ℝ) := by
    exact_mod_cast hsum
  have hpoint : ∀ R, (proofRepeat : ℝ) /
      ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
      (inputRepeat + proofRepeat : ℝ) ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total *
        (1 / ((Aalg + Fintype.card F : ℕ) : ℝ)) := by
    intro R
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    let inputPoint : Fin n → (Fin 1 → F) :=
      commonTwoIndexInputPoint basis hBf hB X
    let hinj : Function.Injective inputPoint :=
      commonTwoIndexInputPoint_injective basis hBf hB X
    let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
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
    have hrepeatPos : 0 < factorialQueryRepeat M N := by
      apply Nat.pos_of_mul_pos_left
      rw [hRepeat]
      exact hQ
    have hrepeatReal : (N : ℝ) * (factorialQueryRepeat M N : ℝ) =
        factorialQueryCount M := by
      exact_mod_cast hRepeat
    have hNReal : 0 < (N : ℝ) := by exact_mod_cast hNpos
    have hNboundReal : (N : ℝ) ≤
        ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) := by
      exact_mod_cast hNbound
    have hAF : 0 < ((Aalg + Fintype.card F : ℕ) : ℝ) := by positivity
    have hPcard := commonTwoIndex_weightedProofCarrier_card
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits direction pivot X R
    have hPcard' :
        (weightedProofCarrier (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R).card =
          proofRepeat * factorialQueryRepeat M N * (Aalg + Fintype.card F) := by
      change (weightedProofCarrier (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V X R).card =
        proofRepeat * factorialQueryRepeat M N * (Aalg + Fintype.card F) at hPcard
      exact hPcard
    have hρeq :
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) / total *
          (1 / ((Aalg + Fintype.card F : ℕ) : ℝ)) =
        (proofRepeat : ℝ) / (N : ℝ) /
          (inputRepeat + proofRepeat : ℝ) := by
      rw [hPcard']
      dsimp [total, weightedQueryCount]
      norm_num [Nat.cast_mul, Nat.cast_add]
      rw [← hrepeatReal]
      field_simp [ne_of_gt hNReal, ne_of_gt hsumReal,
        ne_of_gt hrepeatPos, ne_of_gt hAF]
    calc
      (proofRepeat : ℝ) /
          ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
          (inputRepeat + proofRepeat : ℝ) ≤
          (proofRepeat : ℝ) / (N : ℝ) /
            (inputRepeat + proofRepeat : ℝ) := by
        apply div_le_div_of_nonneg_right
        · apply div_le_div_of_nonneg_left
          · positivity
          · exact hNReal
          · exact hNboundReal
        · exact le_of_lt hsumReal
      _ = ((weightedProofCarrier (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R).card : ℝ) / total *
          (1 / ((Aalg + Fintype.card F : ℕ) : ℝ)) := hρeq.symm
  have hBpos : 0 < B := by
    exact (Nat.clog_pos (by omega) (by omega)).trans_le hB
  have h5B : 0 < 5 * B := by omega
  let : Nonempty (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :=
    algebraicTestRandom_zero_nonempty pivot h5B
  have havg := Probability.avg_le_avg hpoint
  calc
    (proofRepeat : ℝ) /
        ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
        (inputRepeat + proofRepeat : ℝ) =
      Probability.avg (fun _ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot =>
        (proofRepeat : ℝ) /
          ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) := by
      symm
      exact Probability.avg_const _
    _ ≤ Probability.avg (fun R =>
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) / total *
          (1 / ((Aalg + Fintype.card F : ℕ) : ℝ))) := havg

theorem commonTwoIndex_invalid_exactWeightedBinaryDistance_avg_ge_of_carrier_lower
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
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
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (p : Fin (proofOracleLength F
      (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1))
    (hbad : fieldSymbolDecode (F := F)
      (commonTwoIndexDecodedFieldProof hbits z
        (Fin.castLE
          (inputPadded_proofOracleLength_le_common X
            (commonTwoIndexRouteDimension_le X hB))
          (Fin.natAdd n p))) = none) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)))
    spielmanRobustFactor answerBits *
        ((proofRepeat : ℝ) /
          ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier
          (symbolQueryLift
            (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
              (constraintDegree := constraintDegree) (degreeBound := degreeBound)
              basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits)
          hn
          (by
            rw [proofOracleLength_eq]
            have hBpos : 0 < B := by
              exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
            positivity)
          hInput hProof)
        hA X z R) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2)))
  have hbin := commonTwoIndex_invalid_exactWeightedBinaryDistance_avg_ge
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) (inputRepeat := inputRepeat)
    (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hA hcard
    direction pivot hn hInput hProof X z hdir p hbad
  have hcarrier := commonTwoIndex_invalid_exactWeightedProofCarrier_avg_ge
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) (inputRepeat := inputRepeat)
    (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    hn hInput hProof X
  calc
    spielmanRobustFactor answerBits *
          ((proofRepeat : ℝ) /
            ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
            (inputRepeat + proofRepeat : ℝ)) ≤
        spielmanRobustFactor answerBits *
          Probability.avg (fun R =>
            ((weightedProofCarrier (inputRepeat := inputRepeat)
              (proofRepeat := proofRepeat)
              (symbolQueryLift
                (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
                  (constraintDegree := constraintDegree) (degreeBound := degreeBound)
                  basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits)
              X R).card : ℝ) /
              weightedQueryCount
                (factorialQueryCount
                  (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
                    2 * Fintype.card F)) inputRepeat proofRepeat *
              (1 / ((Aalg + Fintype.card F : ℕ) : ℝ))) := by
      exact mul_le_mul_of_nonneg_left hcarrier spielmanRobustFactor_nonneg
    _ ≤ Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier
          (symbolQueryLift
            (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
              (constraintDegree := constraintDegree) (degreeBound := degreeBound)
              basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits)
          hn
          (by
            rw [proofOracleLength_eq]
            have hF : 0 < Fintype.card F := Fintype.card_pos
            have hBpos : 0 < B := by
              exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
            positivity)
          hInput hProof)
        hA X z R) := hbin

/-- The conclusion of the Claim 8.5 input case on good lines: the averaged binary local distance
of the exact weighted verifier is at least `spielmanRobustFactor answerBits` times the uniform
input-case lower bound times `1 - samplingDelta / 3`.  Naming the proposition keeps the long
`let` expression out of the statements that conclude it. -/
def commonTwoIndexGoodLineExactWeightedBinaryEndpoint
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
    (hA : 0 < answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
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
    (A : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      MvPolynomial (Fin 1) F) : Prop :=
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let V := symbolQueryLift
    (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
  let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
    rw [proofOracleLength_eq]
    have hF : 0 < Fintype.card F := Fintype.card_pos
    have hBpos : 0 < B := by
      exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
    positivity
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
  letI : DecidablePred good := fun R => Classical.propDecidable _
  spielmanRobustFactor answerBits * (uniform * (1 - samplingDelta / 3)) ≤
    Probability.avg (fun R => binaryLocalDistToAccept
      (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof)
      hA X z R)


/-- Claim 8.5 input case: if the input is `inputFarDelta`-far (`commonTwoIndexInputFar`) and
the decoded proof carries tables `assignment`, `constraint` with the layer-0 assignment `8ε`-close
to a polynomial of degree at most `repairDegree`, then
`commonTwoIndexGoodLineExactWeightedBinaryEndpoint` holds. -/
theorem commonTwoIndex_goodLine_exactWeightedBinaryDistance_avg_ge_of_claim85
    {n B f answerBits assignmentDegree constraintDegree degreeBound repairDegree
      inputRepeat proofRepeat : ℕ}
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
      (commonTwoIndexLayerPos X) (fun x => A x))
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hε : 8 * ε ≤ (1 / 4 : ℝ))
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hdegree_param : ((repairDegree + 1 : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ≤ 1 / 6)
    (hdegreeA : (A ⟨0, commonTwoIndexLayerPos X⟩).totalDegree ≤ repairDegree)
    (hcloseA : relativeDistance (assignment ⟨0, commonTwoIndexLayerPos X⟩)
      (fun x => MvPolynomial.eval x (A ⟨0, commonTwoIndexLayerPos X⟩)) < 8 * ε)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 *
          Probability.eventProb (inputLocationEvent
            (commonTwoIndexInputPoint basis hBf hB X))) ≤ samplingDelta / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12) :
    commonTwoIndexGoodLineExactWeightedBinaryEndpoint
      (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (repairDegree := repairDegree)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hBf hB hGateCardCommon hbits hA direction pivot hn hInput hProof
      X W z assignment A
  := by
  have hgood := commonTwoIndex_claim85_good_probability
    (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
    (lambda := lambda) basis hh4 hBf hB hn X W A assignment direction pivot hdir hsmall
    hlambda hsamplingDelta hdegreeA hcloseA hinput hε hinput_lt hinput_le_one
    hdegree_param hcardRepair hparam hproof_param
  exact commonTwoIndex_goodLine_exactWeightedBinaryDistance_avg_ge
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) (repairDegree := repairDegree)
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
    basis hh4 hBf hB hGateCardCommon hbits hA direction pivot hcard hn hInput hProof
    X W z assignment constraint A hdecode hinputZ hdegree hdir hinput hsamplingDelta
    hinput_lt hinput_le_one hgood


/-- `commonTwoIndex_goodLine_exactWeightedBinaryDistance_avg_ge_of_claim85` with the decoding
hypothesis stated on the unfolded decoder (before it is named
`commonTwoIndexDecodedFieldProof`), as it arises in the quantitative case split. -/
theorem commonTwoIndex_goodLine_exactWeightedBinaryDistance_avg_ge_of_quantitativeInput
    {n B f answerBits assignmentDegree constraintDegree degreeBound repairDegree
      inputRepeat proofRepeat : ℕ}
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
        ((Fin.append (fun i => boolSymbol hbits (binaryExtractInput z i))
          (fun i => Fin.ofBits (binaryDecodedProofNearest z i)))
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
      (commonTwoIndexLayerPos X) (fun x => A x))
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hε : 8 * ε ≤ (1 / 4 : ℝ))
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hdegree_param : ((repairDegree + 1 : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ≤ 1 / 6)
    (hdegreeA : (A ⟨0, commonTwoIndexLayerPos X⟩).totalDegree ≤ repairDegree)
    (hcloseA : relativeDistance (assignment ⟨0, commonTwoIndexLayerPos X⟩)
      (fun x => MvPolynomial.eval x (A ⟨0, commonTwoIndexLayerPos X⟩)) < 8 * ε)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 *
          Probability.eventProb (inputLocationEvent
            (commonTwoIndexInputPoint basis hBf hB X))) ≤ samplingDelta / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12) :
    commonTwoIndexGoodLineExactWeightedBinaryEndpoint
      (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (repairDegree := repairDegree)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hBf hB hGateCardCommon hbits hA direction pivot hn hInput hProof
      X W z assignment A := by
  have hdecode' : ∀ x s,
      fieldSymbolDecode (F := F)
        (commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE (inputPadded_proofOracleLength_le_common X
            (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s)))) =
        some (bundledFieldOracle assignment constraint x s) := by
    intro x s
    simpa [commonTwoIndexDecodedFieldProof] using hdecode x s
  exact commonTwoIndex_goodLine_exactWeightedBinaryDistance_avg_ge_of_claim85
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) (repairDegree := repairDegree)
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (basis := basis) (hh4 := hh4) (hBf := hBf) (hB := hB)
    (hGateCardCommon := hGateCardCommon) (hbits := hbits) (hA := hA)
    (direction := direction) (pivot := pivot) (hcard := hcard)
    (hcardRepair := hcardRepair) (hn := hn) (hInput := hInput) (hProof := hProof)
    (X := X) (W := W) (z := z) (assignment := assignment)
    (constraint := constraint) (A := A) (hdecode := hdecode')
    (hinputZ := hinputZ) (hdegree := hdegree) (hdir := hdir) (hinput := hinput)
    (hsmall := hsmall) (hlambda := hlambda) (hsamplingDelta := hsamplingDelta)
    (hε := hε) (hinput_lt := hinput_lt) (hinput_le_one := hinput_le_one)
    (hdegree_param := hdegree_param) (hdegreeA := hdegreeA) (hcloseA := hcloseA)
    (hparam := hparam) (hproof_param := hproof_param)


/-- The common two-index verifier `commonTwoIndexQueryVerifier` lifted by `symbolQueryLift` to
the mixed input/proof alphabet used by the error-correcting-code transformation. -/
def commonTwoIndexSymbolQueryVerifier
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
    (pivot : Y → Fin 1) :
    MixedQueryPCPVerifier (CircuitValueInput n) n (proofOracleLength F (5 * B) 1)
      answerBits
      (factorialQueryCount
        (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
          2 * Fintype.card F))
      (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :=
  symbolQueryLift
    (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits

/-- The local view of `commonTwoIndexSymbolQueryVerifier` on randomness `R`, reading the input
part of the binary oracle `z` and its proof part decoded block by block to the nearest Spielman
codeword message. -/
def commonTwoIndexSymbolLocalView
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
    (z : Fin (n + binaryProofLength answerBits (proofOracleLength F (5 * B) 1)) → Fin 2)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
        2 * Fintype.card F)) → MixedQueryAnswer answerBits :=
  (commonTwoIndexSymbolQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot).localView
    X (binaryExtractInput z) (binaryDecodedProofNearest z) R

/-- The repeat-weighted mixed verifier `exactWeightedMixedQueryVerifier` built from
`commonTwoIndexSymbolQueryVerifier`, with input queries repeated `inputRepeat` times and proof
queries `proofRepeat` times. -/
def commonTwoIndexWeightedBinaryQueryVerifier
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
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
    (hProof : 0 < proofRepeat) :
    MixedQueryPCPVerifier (CircuitValueInput n) n (proofOracleLength F (5 * B) 1)
      answerBits
      (weightedQueryCount
        (factorialQueryCount
          (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
            2 * Fintype.card F)) inputRepeat proofRepeat)
      (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) := by
  let V := commonTwoIndexSymbolQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
    rw [proofOracleLength_eq]
    have hF : 0 < Fintype.card F := Fintype.card_pos
    have hBpos : 0 < B := by
      exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
    positivity
  exact exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof

/-- The binary local distance to acceptance of `commonTwoIndexWeightedBinaryQueryVerifier` on the
binary oracle `z`, averaged over the verifier's randomness. -/
def commonTwoIndexWeightedBinaryDistance
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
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
    (hn : 0 < n)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2) : ℝ :=
  Probability.avg (fun R => binaryLocalDistToAccept
    (commonTwoIndexWeightedBinaryQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      hn hInput hProof)
    hA X z R)

/-- The six-term lower bound for the weighted form of §8.3: the minimum of the malformed-symbol,
low-degree, terminal-identity, zero-propagation, edge and input terms, each scaled by
`spielmanRobustFactor answerBits`.  Each proof-side term is normalized by the same repeated proof
carrier `beta`; the input term keeps Claim 8.5's good-line minimum. -/
def commonTwoIndexWeightedBinaryRobustThreshold
    {n B f answerBits inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta : ℝ}
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (X : CircuitValueInput n) : ℝ :=
  let hX := RouteDimension (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)
  let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2)))
  let carrier : ℝ := ((Aalg + 2 * Fintype.card F : ℕ) : ℝ)
  let totalRepeats : ℝ := inputRepeat + proofRepeat
  let beta : ℝ := (proofRepeat : ℝ) / carrier / totalRepeats
  let theta : ℝ :=
    (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ))
  let inputLower : ℝ := inputFarDelta - samplingDelta / 324
  let inputMargin : ℝ :=
    (inputFarDelta - samplingDelta / 648) *
      Probability.eventProb (inputLocationEvent (commonTwoIndexInputPoint basis hBf hB X))
  let factor : ℝ := spielmanRobustFactor answerBits
  let badThreshold : ℝ := factor * beta
  let lowThreshold : ℝ := factor * (beta * ((Fintype.card F : ℝ) * (8 * ε)))
  let terminalThreshold : ℝ :=
    factor * (beta * ((Fintype.card F : ℝ) * (1 - 9 * ε)))
  let zeroThreshold : ℝ :=
    factor * (beta * theta *
      ((Fintype.card (Fin 2 × F) : ℝ) /
        (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) * ((1 - 19 * ε) / 2))
  let edgeThreshold : ℝ :=
    factor * (beta *
      ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) /
        (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5))
  let inputThreshold : ℝ :=
    factor * ((Fintype.card F : ℝ) / carrier / totalRepeats *
      min ((proofRepeat : ℝ) / 2) ((inputRepeat : ℝ) * inputMargin * inputLower) *
        (1 - samplingDelta / 3))
  min badThreshold (min lowThreshold
    (min terminalThreshold (min zeroThreshold (min edgeThreshold inputThreshold))))

/-- The five-term lower bound obtained from `commonTwoIndexWeightedBinaryRobustThreshold` by
omitting the malformed-symbol term.

That term (`badThreshold`) covers the case where some queried proof symbol does not decode to a
field element at all; it certifies only that *one* of the `Aalg + |F|` queried positions must
change, so it is bounded by `1 / carrier ≤ 1 / (2 * Fintype.card F)` and caps the six-term
minimum far below the paper's `Omega(1)` proof-side robustness.  The paper has no such case: its
binary proof oracle stores the raw symbol next to its ECC block, so every queried block names a
symbol.  Here the same holds as soon as the binary answer alphabet has exactly `Fintype.card F`
elements (`fieldSymbolDecode_total_of_card_eq`), and the achievable robustness is this five-term
minimum. -/
def commonTwoIndexWeightedBinaryRobustThresholdValid
    {n B f answerBits inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta : ℝ}
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (X : CircuitValueInput n) : ℝ :=
  let hX := RouteDimension (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)
  let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2)))
  let carrier : ℝ := ((Aalg + 2 * Fintype.card F : ℕ) : ℝ)
  let totalRepeats : ℝ := inputRepeat + proofRepeat
  let beta : ℝ := (proofRepeat : ℝ) / carrier / totalRepeats
  let theta : ℝ :=
    (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ))
  let inputLower : ℝ := inputFarDelta - samplingDelta / 324
  let inputMargin : ℝ :=
    (inputFarDelta - samplingDelta / 648) *
      Probability.eventProb (inputLocationEvent (commonTwoIndexInputPoint basis hBf hB X))
  let factor : ℝ := spielmanRobustFactor answerBits
  let lowThreshold : ℝ := factor * (beta * ((Fintype.card F : ℝ) * (8 * ε)))
  let terminalThreshold : ℝ :=
    factor * (beta * ((Fintype.card F : ℝ) * (1 - 9 * ε)))
  let zeroThreshold : ℝ :=
    factor * (beta * theta *
      ((Fintype.card (Fin 2 × F) : ℝ) /
        (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) * ((1 - 19 * ε) / 2))
  let edgeThreshold : ℝ :=
    factor * (beta *
      ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) /
        (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5))
  let inputThreshold : ℝ :=
    factor * ((Fintype.card F : ℝ) / carrier / totalRepeats *
      min ((proofRepeat : ℝ) / 2) ((inputRepeat : ℝ) * inputMargin * inputLower) *
        (1 - samplingDelta / 3))
  min lowThreshold
    (min terminalThreshold (min zeroThreshold (min edgeThreshold inputThreshold)))

/-- The six-term threshold is at most the five-term one, being the minimum of the
malformed-symbol term and the five-term threshold. -/
theorem commonTwoIndexWeightedBinaryRobustThreshold_le_valid
    {n B f answerBits inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta : ℝ}
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (X : CircuitValueInput n) :
    commonTwoIndexWeightedBinaryRobustThreshold
        (answerBits := answerBits) (ε := ε) (samplingDelta := samplingDelta)
        (inputFarDelta := inputFarDelta) (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) basis hBf hB X ≤
      commonTwoIndexWeightedBinaryRobustThresholdValid
        (answerBits := answerBits) (ε := ε) (samplingDelta := samplingDelta)
        (inputFarDelta := inputFarDelta) (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) basis hBf hB X :=
  min_le_right _ _

set_option maxHeartbeats 12000000 in
theorem commonTwoIndex_weightedProofCarrier_pointwise_lower
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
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
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (X : CircuitValueInput n)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    let hX := RouteDimension (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)
    let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)))
    let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F
    let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    ((proofRepeat : ℝ) / ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
      (inputRepeat + proofRepeat : ℝ)) ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total *
        (1 / ((Aalg + Fintype.card F : ℕ) : ℝ)) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2)))
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have hNpos : 0 < N := by
    dsimp [N]
    exact shortQuerySlotOfRandom_card_pos inputPoint hinj direction pivot rX
  have hNbound : N ≤ Aalg + 2 * Fintype.card F := by
    dsimp [N, Aalg]
    exact shortQuerySlotOfRandom_card_le inputPoint hinj direction pivot rX
  have hrepeatPos : 0 < factorialQueryRepeat M N := by
    apply Nat.pos_of_mul_pos_left
    rw [hRepeat]
    exact hQ
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have hsumReal : 0 < (inputRepeat + proofRepeat : ℝ) := by
    exact_mod_cast hsum
  have hrepeatReal : (N : ℝ) * (factorialQueryRepeat M N : ℝ) = factorialQueryCount M := by
    exact_mod_cast hRepeat
  have hNReal : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have hNboundReal : (N : ℝ) ≤ ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) := by
    exact_mod_cast hNbound
  have hAF : 0 < ((Aalg + Fintype.card F : ℕ) : ℝ) := by positivity
  have hPcard := commonTwoIndex_weightedProofCarrier_card
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) (inputRepeat := inputRepeat)
    (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits direction pivot X R
  have hPcard' :
      (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card = proofRepeat * factorialQueryRepeat M N * (Aalg + Fintype.card F) := by
    change (weightedProofCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V X R).card =
      proofRepeat * factorialQueryRepeat M N * (Aalg + Fintype.card F) at hPcard
    exact hPcard
  have hρeq :
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total *
        (1 / ((Aalg + Fintype.card F : ℕ) : ℝ)) =
      (proofRepeat : ℝ) / (N : ℝ) / (inputRepeat + proofRepeat : ℝ) := by
    rw [hPcard']
    dsimp [total, weightedQueryCount]
    norm_num [Nat.cast_mul, Nat.cast_add]
    rw [← hrepeatReal]
    field_simp [ne_of_gt hNReal, ne_of_gt hsumReal,
      ne_of_gt hrepeatPos, ne_of_gt hAF]
  calc
    (proofRepeat : ℝ) / ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
        (inputRepeat + proofRepeat : ℝ) ≤
        (proofRepeat : ℝ) / (N : ℝ) / (inputRepeat + proofRepeat : ℝ) := by
      apply div_le_div_of_nonneg_right
      · apply div_le_div_of_nonneg_left
        · positivity
        · exact hNReal
        · exact hNboundReal
      · exact le_of_lt hsumReal
    _ = ((weightedProofCarrier (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V X R).card : ℝ) / total *
        (1 / ((Aalg + Fintype.card F : ℕ) : ℝ)) := hρeq.symm

/-- Malformed-symbol case: if some queried proof symbol of the decoded oracle does not decode to a
field element, the averaged weighted binary distance is at least
`spielmanRobustFactor answerBits * (proofRepeat / (Aalg + 2 |F|) / (inputRepeat + proofRepeat))`. -/
theorem commonTwoIndex_invalid_exactWeightedBinaryDistance_avg_ge_of_malformed_branch
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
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
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hbad : ∃ p : Fin (proofOracleLength F
      (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1),
      fieldSymbolDecode (F := F)
        ((Fin.append (fun i => boolSymbol hbits (binaryExtractInput z i))
          (fun i => Fin.ofBits (binaryDecodedProofNearest z i)))
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n p))) = none) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)))
    ∃ p : Fin (proofOracleLength F (5 * hX) 1),
      fieldSymbolDecode (F := F)
        ((Fin.append (fun i => boolSymbol hbits (binaryExtractInput z i))
          (fun i => Fin.ofBits (binaryDecodedProofNearest z i)))
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n p))) = none ∧
      spielmanRobustFactor answerBits *
          ((proofRepeat : ℝ) /
            ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
            (inputRepeat + proofRepeat : ℝ)) ≤
        commonTwoIndexWeightedBinaryDistance
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot
          hn hInput hProof X z := by
  classical
  dsimp
  rcases hbad with ⟨p, hp⟩
  have hbad' : fieldSymbolDecode (F := F)
      (commonTwoIndexDecodedFieldProof hbits z
        (Fin.castLE
          (inputPadded_proofOracleLength_le_common X
            (commonTwoIndexRouteDimension_le X hB))
          (Fin.natAdd n p))) = none := by
    simpa [commonTwoIndexDecodedFieldProof] using hp
  refine ⟨p, hp, ?_⟩
  simpa [commonTwoIndexWeightedBinaryDistance, commonTwoIndexWeightedBinaryQueryVerifier,
    commonTwoIndexSymbolQueryVerifier] using
    (commonTwoIndex_invalid_exactWeightedBinaryDistance_avg_ge_of_carrier_lower
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hA hcard
      direction pivot hn hInput hProof X z hdir p hbad')

/-- The pointwise lower bound on randomness `R`: the minimum of the proof-carrier share times
`|F| / (2 (Aalg + |F|))` and the input-carrier share times `inputFarDelta - samplingDelta / 324`,
the shares being taken in the repeat-weighted query count. -/
def commonTwoIndexWeightedBinaryLocalThreshold
    {n B f answerBits assignmentDegree constraintDegree degreeBound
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
    (X : CircuitValueInput n)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) : ℝ :=
  let hX := RouteDimension
    (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)
  let Aalg := algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2))
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  let V := commonTwoIndexSymbolQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  min
      (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) /
        (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
        ((Fintype.card F : ℝ) / (Fintype.card Aalg + Fintype.card F) * (1 / 2 : ℝ)))
      (((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) /
        (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
        (inputFarDelta - samplingDelta / 324))

set_option maxHeartbeats 12000000 in
theorem commonTwoIndex_terminal_identityField_to_exactWeightedProofDistanceToAccept_avg_lower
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
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (assignment : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (P : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hdegreeP : ∀ i j b, (P i j b).totalDegree ≤ constraintDegree)
    (hterminal : commonTwoIndexTerminalAlternative ε constraint P)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s)))) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let Aalg := algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    (Fintype.card F : ℝ) /
        ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) * (1 - 9 * ε) ≤
      Probability.avg (fun R =>
        exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R)) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
  let Aalg := algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2))
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  let identityDistance :
      AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : identityQuerySlot F (5 * hX) → F | algebraicIdentityAccepts view}
      (fun q : identityQuerySlot F (5 * hX) =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inr (Sum.inr q))))
  have hBpos : 0 < B := by
    exact (Nat.clog_pos (by omega) (by omega)).trans_le hB
  have hfield := commonTwoIndex_terminalAlternative_identityDistance_avg_lower
    (constraintDegree := constraintDegree) basis hBf hB direction pivot X assignment constraint P
    hdegreeP hterminal hroot
  have hfield' :
      (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) * (1 - 9 * ε) ≤
        Probability.avg identityDistance := by
    simpa only [identityDistance, rX, nodes, nextLayer, gamma₀, gamma₁, D, hX, hXle, hXf,
      hlX] using hfield
  have hproof := commonTwoIndex_terminal_identityField_to_exactWeightedProofDistanceToAccept_avg_ge
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    hProof basis hh4 hBf hB hGateCardCommon hbits hcard direction pivot X z assignment constraint
    hencode
  have hproof' :
      (Fintype.card (identityQuerySlot F (5 * hX)) : ℝ) /
          ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) * Probability.avg identityDistance ≤
        Probability.avg (fun R => exactWeightedProofDistanceToAccept
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R
            (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R)) := by
    simpa only [identityDistance, rX, nodes, nextLayer, gamma₀, gamma₁, D, hX, hXle, hXf,
      hlX, Aalg, V, QV] using hproof
  let : Nonempty (identityQuerySlot F (5 * hX)) :=
    ⟨(⟨0, hlX⟩, 0, 0)⟩
  let : Nonempty (Fin (5 * hX) × Fin 2) :=
    ⟨(⟨0, hlX⟩, 0)⟩
  have hcardIdentityPos : (0 : ℝ) < Fintype.card (identityQuerySlot F (5 * hX)) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (identityQuerySlot F (5 * hX)))
  have hcardPairPos : (0 : ℝ) < Fintype.card (Fin (5 * hX) × Fin 2) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin (5 * hX) × Fin 2))
  have hXpos : 0 < hX := by
    omega
  have hXreal : (hX : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hXpos)
  have hscaled :
      (Fintype.card F : ℝ) /
          ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) * (1 - 9 * ε) ≤
        (Fintype.card (identityQuerySlot F (5 * hX)) : ℝ) /
            ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) *
          Probability.avg identityDistance := by
    have hmul := mul_le_mul_of_nonneg_left hfield'
      (by positivity : 0 ≤
        (Fintype.card (identityQuerySlot F (5 * hX)) : ℝ) /
          ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ))
    calc
      (Fintype.card F : ℝ) /
          ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) * (1 - 9 * ε) =
          (Fintype.card (identityQuerySlot F (5 * hX)) : ℝ) /
            ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) *
              ((1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
                (1 - 9 * ε)) := by
        rw [identityQuerySlot_card]
        simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        field_simp [ne_of_gt hcardPairPos, hXreal]
      _ ≤ _ := hmul
  exact hscaled.trans hproof'

set_option maxHeartbeats 30000000 in
/-- Terminal-identity case of Lemma 8.8: if the decoded proof encodes the tables `assignment`,
`constraint` (`hencode`), the averaged weighted binary distance is at least
`spielmanRobustFactor answerBits` times the average over `R` of the proof-carrier share, times
`|identityQuerySlot| / (Aalg + |F|)`, times the distance of the identity-test view from
acceptance. -/
theorem commonTwoIndex_terminal_identityField_to_exactWeightedBinaryDistance_avg_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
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
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s)))) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
    let Aalg := algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))
    let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F
    let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
      rw [proofOracleLength_eq]
      have hBpos : 0 < B := by
        exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
      positivity
    let identityDistance :
        AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      distanceToCode
        {view : identityQuerySlot F (5 * hX) → F | algebraicIdentityAccepts view}
        (fun q : identityQuerySlot F (5 * hX) =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inr (Sum.inr q))))
    spielmanRobustFactor answerBits *
        Probability.avg (fun R =>
          ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V X R).card : ℝ) / total *
            ((Fintype.card (identityQuerySlot F (5 * hX)) : ℝ) /
              ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) * identityDistance R)) ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
  let Aalg := algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2))
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
    rw [proofOracleLength_eq]
    have hF : 0 < Fintype.card F := Fintype.card_pos
    have hBpos : 0 < B := by
      exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
    positivity
  let identityDistance :
      AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : identityQuerySlot F (5 * hX) → F | algebraicIdentityAccepts view}
      (fun q : identityQuerySlot F (5 * hX) =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inr (Sum.inr q))))
  let cardIdentity : ℝ := Fintype.card (identityQuerySlot F (5 * hX))
  let cardProof : ℝ := ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ)
  let u := fun R =>
    V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have hC : ∀ R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot,
      (exactWeightedAcceptingBaseCandidates V X R).Nonempty := by
    intro R
    rcases commonTwoIndex_mixedAcceptingCode_nonempty
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        hcard X R with ⟨view, hview⟩
    exact ⟨view, by simpa [V, QV, exactWeightedAcceptingBaseCandidates] using hview⟩
  have hP : ∀ R, 0 < (weightedProofCarrier
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R).card := by
    intro R
    have hcarrier := commonTwoIndex_weightedProofCarrier_card
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits direction pivot X R
    rw [hcarrier]
    let N := Nat.card (shortQuerySlotOfRandom
      (commonTwoIndexInputPoint basis hBf hB X) direction pivot (rX R))
    have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
      dsimp [N, M, rX]
      exact shortQuerySlot_instance_repeat_to_common hXle
        (commonTwoIndexInputPoint basis hBf hB X)
        (commonTwoIndexInputPoint_injective basis hBf hB X) direction pivot (rX R)
    have hprod : 0 < N * factorialQueryRepeat M N := by
      rw [hRepeat]
      exact hQ
    have hrepeat : 0 < factorialQueryRepeat M N :=
      Nat.pos_of_mul_pos_left hprod
    have hXcard : 0 < Fintype.card Aalg + Fintype.card F := by
      dsimp [Aalg]
      positivity
    exact Nat.mul_pos (Nat.mul_pos hProof hrepeat) hXcard
  have hbase : ∀ R, ∀ c ∈ exactWeightedAcceptingBaseCandidates V X R,
      cardIdentity / cardProof * identityDistance R ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c := by
    intro R c hc
    have hfixed := commonTwoIndex_terminal_identityField_to_weightedProofRelativeDistance
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      hProof basis hh4 hBf hB hGateCardCommon hbits hcard direction pivot X z R
      assignment constraint hencode c hc
    have hfixed' : cardIdentity * identityDistance R ≤ cardProof *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c := by
      simpa only [cardIdentity, cardProof, identityDistance, u, V, QV, Aalg, rX, nodes,
        nextLayer, gamma₀, gamma₁, D, hX, hXle, hXf, hlX] using hfixed
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < cardProof)).2
    calc
      cardIdentity * identityDistance R ≤ cardProof *
          weightedProofRelativeDistance (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V X R (u R) c := hfixed'
      _ = weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c * cardProof := by ring
  have hbin :=
    exactWeightedBinaryLocalDistToAccept_avg_ge_of_weightedProofRelativeDistance
      V hQ hn hProofLen hInput hProof hA X (fun _ => z)
      (fun R => cardIdentity / cardProof * identityDistance R) hC hP hbase
  change spielmanRobustFactor answerBits *
      Probability.avg (fun R =>
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) / total *
          (cardIdentity / cardProof * identityDistance R)) ≤
    Probability.avg (fun R => binaryLocalDistToAccept
      (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R)
  exact hbin

set_option maxHeartbeats 30000000 in
/-- Zero-propagation case of Lemma 8.8: if the decoded proof encodes the tables `assignment`,
`constraint` (`hencode`), the averaged weighted binary distance is at least
`spielmanRobustFactor answerBits` times the average over `R` of the proof-carrier share, scaled by
the zero-propagation slot's share of the local proof queries, times the distance of the
zero-propagation view from acceptance. -/
theorem commonTwoIndex_zeroPropagation_to_exactWeightedBinaryDistance_avg_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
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
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s)))) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
    let Aalg := algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))
    let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F
    let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
      rw [proofOracleLength_eq]
      have hBpos : 0 < B := by
        exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
      positivity
    let zeroDistance :
        AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      distanceToCode
        {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
          algebraicZeroPropagationAccepts constraintDegree nodes view}
        (fun q : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inr (Sum.inl q))))
    spielmanRobustFactor answerBits *
        Probability.avg (fun R =>
          ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V X R).card : ℝ) / total *
            ((Fintype.card (zeroPropagationQueryIndex F
                (Fintype.card (Fin hX → ZMod 2))) : ℝ) /
              ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) * zeroDistance R)) ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
  let Aalg := algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2))
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
    rw [proofOracleLength_eq]
    have hF : 0 < Fintype.card F := Fintype.card_pos
    have hBpos : 0 < B := by
      exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
    positivity
  let zeroDistance :
      AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
          algebraicZeroPropagationAccepts constraintDegree nodes view}
      (fun q : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inr (Sum.inl q))))
  let cardZero : ℝ :=
    Fintype.card (zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)))
  let cardProof : ℝ := ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ)
  let u := fun R =>
    V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have hC : ∀ R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot,
      (exactWeightedAcceptingBaseCandidates V X R).Nonempty := by
    intro R
    rcases commonTwoIndex_mixedAcceptingCode_nonempty
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        hcard X R with ⟨view, hview⟩
    exact ⟨view, by simpa [V, QV, exactWeightedAcceptingBaseCandidates] using hview⟩
  have hP : ∀ R, 0 < (weightedProofCarrier
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R).card := by
    intro R
    have hcarrier := commonTwoIndex_weightedProofCarrier_card
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits direction pivot X R
    rw [hcarrier]
    let N := Nat.card (shortQuerySlotOfRandom
      (commonTwoIndexInputPoint basis hBf hB X) direction pivot (rX R))
    have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
      dsimp [N, M, rX]
      exact shortQuerySlot_instance_repeat_to_common hXle
        (commonTwoIndexInputPoint basis hBf hB X)
        (commonTwoIndexInputPoint_injective basis hBf hB X) direction pivot (rX R)
    have hprod : 0 < N * factorialQueryRepeat M N := by
      rw [hRepeat]
      exact hQ
    have hrepeat : 0 < factorialQueryRepeat M N :=
      Nat.pos_of_mul_pos_left hprod
    have hXcard : 0 < Fintype.card Aalg + Fintype.card F := by
      dsimp [Aalg]
      positivity
    exact Nat.mul_pos (Nat.mul_pos hProof hrepeat) hXcard
  have hbase : ∀ R, ∀ c ∈ exactWeightedAcceptingBaseCandidates V X R,
      cardZero / cardProof * zeroDistance R ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c := by
    intro R c hc
    have hfixed := commonTwoIndex_zeroPropagation_to_weightedProofRelativeDistance
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      hProof basis hh4 hBf hB hGateCardCommon hbits hcard direction pivot X z R
      assignment constraint hencode c hc
    have hfixed' : cardZero * zeroDistance R ≤ cardProof *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c := by
      simpa only [cardZero, cardProof, zeroDistance, u, V, QV, Aalg, rX, nodes,
        nextLayer, gamma₀, gamma₁, D, hX, hXle, hXf, hlX] using hfixed
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < cardProof)).2
    calc
      cardZero * zeroDistance R ≤ cardProof *
          weightedProofRelativeDistance (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V X R (u R) c := hfixed'
      _ = weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c * cardProof := by ring
  have hbin :=
    exactWeightedBinaryLocalDistToAccept_avg_ge_of_weightedProofRelativeDistance
      V hQ hn hProofLen hInput hProof hA X (fun _ => z)
      (fun R => cardZero / cardProof * zeroDistance R) hC hP hbase
  change spielmanRobustFactor answerBits *
      Probability.avg (fun R =>
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) / total *
          (cardZero / cardProof * zeroDistance R)) ≤
    Probability.avg (fun R => binaryLocalDistToAccept
      (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R)
  exact hbin

set_option maxHeartbeats 30000000 in
/-- Edge case of Lemma 8.8: if the decoded proof encodes the tables `assignment`, `constraint`
(`hencode`), the averaged weighted binary distance is at least `spielmanRobustFactor answerBits`
times the average over `R` of the proof-carrier share, scaled by the edge slot's share of the
local proof queries, times the distance of the edge-test view from acceptance. -/
theorem commonTwoIndex_edge_to_exactWeightedBinaryDistance_avg_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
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
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s)))) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
    let edgeRule₀ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
      structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
    let edgeRule₁ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
      commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
    let Aalg := algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))
    let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F
    let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
      rw [proofOracleLength_eq]
      have hBpos : 0 < B := by
        exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
      positivity
    let edgeDistance :
        AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      distanceToCode
        {view : edgeQuerySlot F (5 * hX) → F |
          algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ (rX R) view}
        (fun q : edgeQuerySlot F (5 * hX) =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inl q)))
    spielmanRobustFactor answerBits *
        Probability.avg (fun R =>
          ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V X R).card : ℝ) / total *
            ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) /
              ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) * edgeDistance R)) ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
  let edgeRule₀ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let Aalg := algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2))
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
    rw [proofOracleLength_eq]
    have hF : 0 < Fintype.card F := Fintype.card_pos
    have hBpos : 0 < B := by
      exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
    positivity
  let edgeDistance :
      AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : edgeQuerySlot F (5 * hX) → F |
          algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ (rX R) view}
      (fun q : edgeQuerySlot F (5 * hX) =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inl q)))
  let cardEdge : ℝ := Fintype.card (edgeQuerySlot F (5 * hX))
  let cardProof : ℝ := ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ)
  let u := fun R =>
    V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have hC : ∀ R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot,
      (exactWeightedAcceptingBaseCandidates V X R).Nonempty := by
    intro R
    rcases commonTwoIndex_mixedAcceptingCode_nonempty
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        hcard X R with ⟨view, hview⟩
    exact ⟨view, by simpa [V, QV, exactWeightedAcceptingBaseCandidates] using hview⟩
  have hP : ∀ R, 0 < (weightedProofCarrier
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R).card := by
    intro R
    have hcarrier := commonTwoIndex_weightedProofCarrier_card
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits direction pivot X R
    rw [hcarrier]
    let N := Nat.card (shortQuerySlotOfRandom
      (commonTwoIndexInputPoint basis hBf hB X) direction pivot (rX R))
    have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
      dsimp [N, M, rX]
      exact shortQuerySlot_instance_repeat_to_common hXle
        (commonTwoIndexInputPoint basis hBf hB X)
        (commonTwoIndexInputPoint_injective basis hBf hB X) direction pivot (rX R)
    have hprod : 0 < N * factorialQueryRepeat M N := by
      rw [hRepeat]
      exact hQ
    have hrepeat : 0 < factorialQueryRepeat M N :=
      Nat.pos_of_mul_pos_left hprod
    have hXcard : 0 < Fintype.card Aalg + Fintype.card F := by
      dsimp [Aalg]
      positivity
    exact Nat.mul_pos (Nat.mul_pos hProof hrepeat) hXcard
  have hbase : ∀ R, ∀ c ∈ exactWeightedAcceptingBaseCandidates V X R,
      cardEdge / cardProof * edgeDistance R ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c := by
    intro R c hc
    have hfixed := commonTwoIndex_edge_to_weightedProofRelativeDistance
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      hProof basis hh4 hBf hB hGateCardCommon hbits hcard direction pivot X z R
      assignment constraint hencode c hc
    have hfixed' : cardEdge * edgeDistance R ≤ cardProof *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c := by
      simpa only [cardEdge, cardProof, edgeDistance, u, V, QV, Aalg, rX, edgeRule₀,
        edgeRule₁, nodes, nextLayer, gamma₀, gamma₁, D, hX, hXle, hXf, hlX] using hfixed
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < cardProof)).2
    calc
      cardEdge * edgeDistance R ≤ cardProof *
          weightedProofRelativeDistance (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V X R (u R) c := hfixed'
      _ = weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c * cardProof := by ring
  have hbin :=
    exactWeightedBinaryLocalDistToAccept_avg_ge_of_weightedProofRelativeDistance
      V hQ hn hProofLen hInput hProof hA X (fun _ => z)
      (fun R => cardEdge / cardProof * edgeDistance R) hC hP hbase
  change spielmanRobustFactor answerBits *
      Probability.avg (fun R =>
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) / total *
          (cardEdge / cardProof * edgeDistance R)) ≤
    Probability.avg (fun R => binaryLocalDistToAccept
      (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R)
  exact hbin

end
set_option maxHeartbeats 30000000 in
theorem commonTwoIndex_lowDegree_to_weightedProofRelativeDistance
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (hProof : 0 < proofRepeat)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (assignment : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s))))
    (c : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
        2 * Fintype.card F)) → MixedQueryAnswer answerBits)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (symbolQueryLift
        (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) X R) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F :=
      structuredHNodes basis hXf
    let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
      fun j => wrappedDeBruijnLayerSuccessor hlX j
    let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
      fun _ x => x
    let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
      fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
    let Aalg := algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    (Fintype.card (lowDegreeQuerySlot F (5 * hX) 1) : ℝ) *
        distanceToCode
          {view : lowDegreeQuerySlot F (5 * hX) 1 → F |
            algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
          (fun q : lowDegreeQuerySlot F (5 * hX) 1 =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ rX (Sum.inl q)) ≤
      ((Fintype.card Aalg + Fintype.card F : ℕ) : ℝ) *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let Aalg := algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2))
  let I := proximityInputSlot direction pivot rX.lowLine inputPoint
  let : Fintype I := by
    letI : Finite I := Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := rX.lowLine) (assignmentPoint := inputPoint))
      (proximityInputWitness_injective hinj)
    exact Fintype.ofFinite _
  let : DecidableEq I := Classical.decEq I
  let : DecidableEq Aalg := Classical.decEq Aalg
  let S := Aalg ⊕ (F ⊕ I)
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  let e : S ≃ Fin N :=
    shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F :=
    structuredHNodes basis hXf
  let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
    fun j => wrappedDeBruijnLayerSuccessor hlX j
  let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun _ x => x
  let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
  let edgeRule₀ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let inputLocal : Fin n → Fin (2 ^ answerBits) := fun i =>
    boolSymbol hbits (binaryExtractInput z i)
  let proofLocal : Fin (proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) := fun j =>
    commonTwoIndexDecodedFieldProof hbits z
      (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
        (Fin.natAdd n j))
  have hencodeLocal : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proofLocal (proofOraclePosition x s) := by
    intro x s
    simpa [proofLocal] using hencode x s
  obtain ⟨uLocal, hUDecode⟩ :=
    commonTwoIndex_mixedLocalView_repeated_decode
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      X (binaryExtractInput z) (binaryDecodedProofNearest z) R
  obtain ⟨cLocal, hCaccept, hCDecode⟩ :=
    commonTwoIndex_mixedCandidate_repeated_decode
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      X R c hc
  have hslotEquiv :
      commonTwoIndexSlotEquiv basis hBf hB direction pivot X R = e := by
    dsimp [commonTwoIndexSlotEquiv, e, inputPoint, hinj, hXf, rX]
  have hCaccept' := hCaccept
  rw [hslotEquiv] at hCaccept'
  have hCAlg :
      algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ rX (fun q => cLocal (e (Sum.inl q))) := by
    have hCAlgRaw := hCaccept'.1
    dsimp [D, hX, hXle, hXf, hlX, nodes, edgeRule₀, edgeRule₁,
      commonTwoIndexEdgeRule₁, rX, inputPoint]
    exact hCAlgRaw
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have hprod : 0 < N * factorialQueryRepeat M N := by
    rw [hRepeat]
    exact hQ
  have ht : 0 < factorialQueryRepeat M N :=
    Nat.pos_of_mul_pos_left hprod
  have hPcard : 0 < (Finset.univ.filter (fun i : Fin N =>
      localProofTag (e.symm i))).card := by
    let s : S := Sum.inl (Sum.inl (Sum.inl ⟨⟨0, hlX⟩, 0⟩))
    have hs : localProofTag s := by
      simp [s, localProofTag]
    have hPes : localProofTag (e.symm (e s)) := by
      rw [e.symm_apply_apply]
      exact hs
    apply Finset.card_pos.mpr
    exact ⟨e s, by simpa using hPes⟩
  have hP : ∀ q, mixedQueryTargetIsProof (symbolQueryTarget (QV.query X R q)) ↔
      localProofTag (e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) := by
    intro q
    have hqLocal :
        commonTwoIndexQuerySlot basis hBf hB direction pivot X R q =
          e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
      rfl
    have htag := commonTwoIndex_queryTarget_isProof_iff
      basis hBf hB direction pivot X R q
    rw [hqLocal] at htag
    change mixedQueryTargetIsProof
        (symbolQueryTarget (QV.query X R q)) ↔
      localProofTag (e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) at htag
    exact htag
  have hUCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (QV.query X R q))
      (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R q) := by
    intro q
    exact symbolQueryLift_localView_compatible QV hbits X
      (binaryExtractInput z) (binaryDecodedProofNearest z) R q
  have hc' : V.acceptLocal X R c ∧ V.queryCompatible X R c := by
    simpa [exactWeightedAcceptingBaseCandidates, V] using hc
  have hCCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (QV.query X R q)) (c q) := by
    intro q
    exact (hc'.1).1 q
  have hUDecode' : ∀ q, mixedSymbolAnswer hbits
      (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R q) =
        uLocal (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
    intro q
    simpa only [V, commonRepeatedView] using hUDecode q
  have hCDecode' : ∀ q, mixedSymbolAnswer hbits (c q) =
      cLocal (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
    intro q
    simpa [commonRepeatedView] using hCDecode q
  have hEq := weightedProofRelativeDistance_eq_local_repeated
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (V := V) (x := X) (R := R)
    (P := fun i : Fin N => localProofTag (e.symm i))
    (T := fun q => symbolQueryTarget (QV.query X R q))
    hRepeat (fun _ => rfl) hP ht hProof hbits
    (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) c
    uLocal cLocal hUCompat hCCompat hUDecode' hCDecode' hPcard
  have hUAlg : ∀ q : Aalg,
      fieldSymbolDecode (F := F) (uLocal (e (Sum.inl q))) = some (
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ rX q) := by
    intro q
    let s : S := Sum.inl q
    let j : Fin (factorialQueryRepeat M N) :=
      ⟨0, by exact ht⟩
    let query : Fin (factorialQueryCount M) :=
      Fin.cast hRepeat (finProdFinEquiv (e s, j))
    have hlocal := commonRepeatedView_local_decode_at hRepeat e uLocal
      (fun q => mixedSymbolAnswer hbits
        (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R q))
      hUDecode s j
    have hview := symbolQueryLift_localView_eq QV hbits X
      (binaryExtractInput z) (binaryDecodedProofNearest z) R
    let qLocal : S :=
      commonTwoIndexQuerySlot basis hBf hB direction pivot X R query
    have hqLocal :
        commonTwoIndexQuerySlot basis hBf hB direction pivot X R query = s := by
      change e.symm ((finProdFinEquiv.symm (Fin.cast hRepeat.symm query)).1) = s
      dsimp [query]
      have hfst :
          (finProdFinEquiv.symm (finProdFinEquiv (e s, j))).1 = e s := by
        simp
      rw [hfst, e.symm_apply_apply]
    have hquery :
        commonTwoIndexQueryPosition basis hBf hB direction pivot X R query =
          Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
            (shortQueryPositionOfRandom hlX inputPoint direction pivot
              nodes nextLayer gamma₀ gamma₁ rX s) := by
      have hquery' := commonTwoIndexQueryPosition_eq_local basis hBf hB direction pivot X R query
      rw [hqLocal] at hquery'
      simpa [D, hX, hXle, hXf, hlX, rX, inputPoint, hinj, N, M, hRepeat,
        e, query, s, nodes, nextLayer, gamma₀, gamma₁] using hquery'
    have hcanonical := shortQueryCanonicalReadback_algebraic_of_unbundled
      hcard hlX inputPoint direction pivot nodes nextLayer gamma₀ gamma₁
      assignment constraint inputLocal proofLocal hencodeLocal rX q
    have hsource :
        fieldSymbolDecode (F := F)
          (mixedSymbolAnswer hbits
            (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R query)) =
          some (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ rX q) := by
      calc
        fieldSymbolDecode (F := F)
            (mixedSymbolAnswer hbits
              (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R query)) =
            fieldSymbolDecode (F := F)
              (QV.localView X (commonTwoIndexDecodedFieldProof hbits z) R query) := by
          simpa [V, commonTwoIndexDecodedFieldProof, combineProof] using
            congrArg (fieldSymbolDecode (F := F)) (congrFun hview query)
        _ = fieldSymbolDecode (F := F)
            (commonTwoIndexDecodedFieldProof hbits z
              (commonTwoIndexQueryPosition basis hBf hB direction pivot X R query)) := by
          simp only [PCP.QueryPCPVerifier.localView, QV, commonTwoIndexQueryVerifier]
        _ = fieldSymbolDecode (F := F)
            (combineProof inputLocal proofLocal
              (shortQueryPositionOfRandom hlX inputPoint direction pivot
                nodes nextLayer gamma₀ gamma₁ rX (Sum.inl q))) := by
          rw [hquery]
          rw [commonTwoIndex_decodedFieldProof_restrict_eq_combineProof
            hbits z (inputPadded_proofOracleLength_le_common X hXle)]
          rfl
        _ = some (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ rX q) := hcanonical
    have hlocal' :
        mixedSymbolAnswer hbits
            (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R query) =
          uLocal (e s) := by
      simpa [commonRepeatedView] using hlocal
    rw [hlocal'] at hsource
    simpa [s] using hsource
  have hfieldCode :
      ({view : Aalg → F | algebraicTestFieldAccepts pivot assignmentDegree constraintDegree
        nodes edgeRule₀ edgeRule₁ rX view}).Nonempty := by
    rcases algebraicTestFieldAccepts_nonempty pivot assignmentDegree constraintDegree
        nodes edgeRule₀ edgeRule₁ rX with ⟨view, hview⟩
    exact ⟨view, hview⟩
  have hfieldBinary := algebraicTestBinaryDistance_ge_fieldDistance_of_valid
    pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ rX hcard
    (fun q => uLocal (e (Sum.inl q)))
    (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ rX q) hUAlg
    (by
      refine ⟨fun q => cLocal (e (Sum.inl q)), ?_⟩
      exact hCAlg)
  have hbinaryLe := distanceToCode_le (C :=
      {view : Aalg → Fin (2 ^ answerBits) |
        algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
          edgeRule₀ edgeRule₁ rX view})
    (r := fun q => uLocal (e (Sum.inl q)))
    (c := fun q => cLocal (e (Sum.inl q))) hCAlg
  let : Nonempty (lowDegreeQuerySlot F (5 * hX) 1) :=
    ⟨Sum.inl (⟨0, hlX⟩, 0)⟩
  let : Nonempty (edgeQuerySlot F (5 * hX) ⊕
      zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) ⊕
      identityQuerySlot F (5 * hX)) :=
    ⟨Sum.inl (⟨0, hlX⟩, 0, 0)⟩
  have hfieldSplit := algebraicTestFieldDistance_ge_lowDegree_add_tail
    pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ rX
    (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ rX q) hfieldCode
  have hfieldDecidableEq :
      (instDecidableEqSum : DecidableEq
        (algebraicQuerySlot F (5 * hX) 0 (Fintype.card (Fin hX → ZMod 2)))) =
        (inferInstance : DecidableEq
          (algebraicQuerySlot F (5 * hX) 0 (Fintype.card (Fin hX → ZMod 2)))) :=
    Subsingleton.elim _ _
  rw [hfieldDecidableEq] at hfieldSplit
  have htailNonneg : 0 ≤
      (Fintype.card (edgeQuerySlot F (5 * hX) ⊕
        zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) ⊕
        identityQuerySlot F (5 * hX)) : ℝ) *
        distanceToCode
          {view : edgeQuerySlot F (5 * hX) ⊕
              zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) ⊕
              identityQuerySlot F (5 * hX) → F |
            algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ rX view}
          (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ rX (Sum.inr q)) := by
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hfieldSplit' :
      (Fintype.card (lowDegreeQuerySlot F (5 * hX) 1) : ℝ) *
          distanceToCode
            {view : lowDegreeQuerySlot F (5 * hX) 1 → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q : lowDegreeQuerySlot F (5 * hX) 1 =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ rX (Sum.inl q)) +
        (Fintype.card (edgeQuerySlot F (5 * hX) ⊕
          zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) ⊕
          identityQuerySlot F (5 * hX)) : ℝ) *
          distanceToCode
            {view : edgeQuerySlot F (5 * hX) ⊕
                zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) ⊕
                identityQuerySlot F (5 * hX) → F |
              algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ rX view}
            (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ rX (Sum.inr q)) ≤
        (Fintype.card Aalg : ℝ) *
          distanceToCode
            {view : Aalg → F |
              algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
                edgeRule₀ edgeRule₁ rX view}
            (fun q => algebraicTestFieldView assignment constraint direction pivot nodes
              nextLayer gamma₀ gamma₁ rX q) := by
    simpa only [Nat.zero_add] using hfieldSplit
  have hlowField :
      (Fintype.card (lowDegreeQuerySlot F (5 * hX) 1) : ℝ) *
          distanceToCode
            {view : lowDegreeQuerySlot F (5 * hX) 1 → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q : lowDegreeQuerySlot F (5 * hX) 1 =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ rX (Sum.inl q)) ≤
        (Fintype.card Aalg : ℝ) *
          distanceToCode
            {view : Aalg → F |
              algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
                edgeRule₀ edgeRule₁ rX view}
            (fun q => algebraicTestFieldView assignment constraint direction pivot nodes
              nextLayer gamma₀ gamma₁ rX q) := by
    exact (le_add_of_nonneg_right htailNonneg).trans hfieldSplit'
  exact commonTwoIndex_fieldComponent_to_weightedProofRelativeDistance
    (e := e) (P := fun i : Fin N => localProofTag (e.symm i))
    (uLocal := uLocal) (cLocal := cLocal)
    (fieldMass :=
      (Fintype.card (lowDegreeQuerySlot F (5 * hX) 1) : ℝ) *
        distanceToCode
          {view : lowDegreeQuerySlot F (5 * hX) 1 → F |
            algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
          (fun q : lowDegreeQuerySlot F (5 * hX) 1 =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ rX (Sum.inl q)))
    (fieldCode :=
      {view : Aalg → F | algebraicTestFieldAccepts pivot assignmentDegree
        constraintDegree nodes edgeRule₀ edgeRule₁ rX view})
    (fieldView := fun q => algebraicTestFieldView assignment constraint direction pivot nodes
      nextLayer gamma₀ gamma₁ rX q)
    (binaryCode :=
      {view : Aalg → Fin (2 ^ answerBits) |
        algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
          edgeRule₀ edgeRule₁ rX view})
    (hfieldMass := hlowField) (hfieldBinary := hfieldBinary)
    (hbinaryLe := hbinaryLe)
    (hP := by
      intro q
      simp [localProofTag])
    (htagCard := localProofTag_reindexed_card e)
    (weighted := weightedProofRelativeDistance (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V X R
      (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) c)
    (hWeighted := hEq)


set_option maxHeartbeats 30000000 in
/-- Low-degree case of Lemma 8.8: if some assignment or constraint table is `8ε`-far from
polynomials of the allowed degree, the averaged weighted binary distance has the corresponding
lower bound. -/
theorem commonTwoIndex_lowDegree_to_exactWeightedBinaryDistance_avg_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {ε : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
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
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (R₀ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignment : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s))))
    (hbranch :
      (∃ i,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ assignmentDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (assignment i)) ∨
      (∃ i j b,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ constraintDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (constraint i j b))) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let Aalg : ℕ := Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)))
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
      rw [proofOracleLength_eq]
      have hBpos : 0 < B := by
        exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
      positivity
    spielmanRobustFactor answerBits *
        ((proofRepeat : ℝ) /
          ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
          (inputRepeat + proofRepeat : ℝ) *
          ((Fintype.card F : ℝ) * (8 * ε))) ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof)
        hA X z R) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
  let lowDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : lowDegreeQuerySlot F (5 * hX) 1 → F |
        algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
      (fun q : lowDegreeQuerySlot F (5 * hX) 1 =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (rX R) (Sum.inl q))
  let Aalg : ℕ := Fintype.card (algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2)))
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
    rw [proofOracleLength_eq]
    have hF : 0 < Fintype.card F := Fintype.card_pos
    have hBpos : 0 < B := by
      exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
    positivity
  let cardLow : ℝ := Fintype.card (lowDegreeQuerySlot F (5 * hX) 1)
  let cardProof : ℝ := ((Aalg + Fintype.card F : ℕ) : ℝ)
  let carrier : ℝ := ((Aalg + 2 * Fintype.card F : ℕ) : ℝ)
  let coeff : ℝ := (proofRepeat : ℝ) / carrier /
    (inputRepeat + proofRepeat : ℝ)
  let u := fun R =>
    V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have hC : ∀ R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot,
      (exactWeightedAcceptingBaseCandidates V X R).Nonempty := by
    intro R
    rcases commonTwoIndex_mixedAcceptingCode_nonempty
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        hcard X R with ⟨view, hview⟩
    exact ⟨view, by simpa [V, QV, exactWeightedAcceptingBaseCandidates] using hview⟩
  have hP : ∀ R, 0 < (weightedProofCarrier
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R).card := by
    intro R
    have hcarrier := commonTwoIndex_weightedProofCarrier_card
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits direction pivot X R
    rw [hcarrier]
    let N := Nat.card (shortQuerySlotOfRandom
      (commonTwoIndexInputPoint basis hBf hB X) direction pivot (rX R))
    have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
      dsimp [N, M, rX]
      exact shortQuerySlot_instance_repeat_to_common hXle
        (commonTwoIndexInputPoint basis hBf hB X)
        (commonTwoIndexInputPoint_injective basis hBf hB X) direction pivot (rX R)
    have hprod : 0 < N * factorialQueryRepeat M N := by
      rw [hRepeat]
      exact hQ
    have hrepeat : 0 < factorialQueryRepeat M N :=
      Nat.pos_of_mul_pos_left hprod
    have hAcard : 0 < Aalg + Fintype.card F := by
      dsimp [Aalg]
      positivity
    exact Nat.mul_pos (Nat.mul_pos hProof hrepeat) hAcard
  have hbase : ∀ R, ∀ c ∈ exactWeightedAcceptingBaseCandidates V X R,
      cardLow / cardProof * lowDistance R ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c := by
    intro R c hc
    have hfixed := commonTwoIndex_lowDegree_to_weightedProofRelativeDistance
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) hProof basis hh4 hBf hB
      hGateCardCommon hbits hcard direction pivot X z R assignment constraint hencode c hc
    have hfixed' : cardLow * lowDistance R ≤ cardProof *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c := by
      simpa only [cardLow, cardProof, lowDistance, u, V, QV, Aalg, rX, nodes,
        nextLayer, gamma₀, gamma₁, D, hX, hXle, hXf, hlX] using hfixed
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < cardProof)).2
    calc
      cardLow * lowDistance R ≤ cardProof *
          weightedProofRelativeDistance (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V X R (u R) c := hfixed'
      _ = weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R (u R) c * cardProof := by ring
  have hbin :=
    exactWeightedBinaryLocalDistToAccept_avg_ge_of_weightedProofRelativeDistance
      V hQ hn hProofLen hInput hProof hA X (fun _ => z)
      (fun R => cardLow / cardProof * lowDistance R) hC hP hbase
  have hL : 0 < 5 * B := by
    have hBpos : 0 < B := by
      exact (Nat.clog_pos (by omega) (by omega)).trans_le hB
    omega
  have hLow := lowDegreeAlternative_projected_lowDegreeFieldDistance_avg_ge
    hL hlX direction pivot hdir assignment constraint nodes nextLayer gamma₀ gamma₁
    (projectAlgebraicTestRandom pivot hlX R₀) (fun R => rX R) (by intro R; rfl) hbranch
  have hLow' : (Fintype.card F : ℝ) * (8 * ε) ≤
      Probability.avg (fun R => cardLow * lowDistance R) := by
    calc
      (Fintype.card F : ℝ) * (8 * ε) ≤ cardLow * Probability.avg lowDistance := by
        simpa [cardLow, lowDistance, rX] using hLow
      _ = Probability.avg (fun R => cardLow * lowDistance R) := by
        rw [Probability.avg_mul_left]
  have hcarrierPoint : ∀ R, coeff ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total * (1 / cardProof) := by
    intro R
    simpa [coeff, carrier, cardProof, total, M, V, QV, Aalg, D, hX] using
      (commonTwoIndex_weightedProofCarrier_pointwise_lower
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        hInput hProof X R)
  have hpoint : ∀ R, coeff * (cardLow * lowDistance R) ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total * (cardLow / cardProof * lowDistance R) := by
    intro R
    have hq : 0 ≤ cardLow * lowDistance R := by
      exact mul_nonneg (by positivity) (distanceToCode_nonneg _ _)
    have hmul := mul_le_mul_of_nonneg_right (hcarrierPoint R) hq
    calc
      coeff * (cardLow * lowDistance R) ≤
          (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V X R).card : ℝ) / total * (1 / cardProof)) *
            (cardLow * lowDistance R) := hmul
      _ = ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) / total * (cardLow / cardProof * lowDistance R) := by
        ring
  have havg : coeff * Probability.avg (fun R => cardLow * lowDistance R) ≤
      Probability.avg (fun R =>
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) / total * (cardLow / cardProof * lowDistance R)) := by
    calc
      coeff * Probability.avg (fun R => cardLow * lowDistance R) =
          coeff * (cardLow * Probability.avg lowDistance) := by
        rw [Probability.avg_mul_left]
      _ = (coeff * cardLow) * Probability.avg lowDistance := by
        ring
      _ = Probability.avg (fun R => coeff * (cardLow * lowDistance R)) := by
        simpa only [mul_assoc] using
          (Probability.avg_mul_left (coeff * cardLow) lowDistance).symm
      _ ≤ _ := Probability.avg_le_avg hpoint
  have hcoeff : 0 ≤ coeff := by
    dsimp [coeff, carrier]
    positivity
  have hscaled : coeff * ((Fintype.card F : ℝ) * (8 * ε)) ≤
      Probability.avg (fun R =>
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) / total * (cardLow / cardProof * lowDistance R)) := by
    exact (mul_le_mul_of_nonneg_left hLow' hcoeff).trans havg
  have hbinary : spielmanRobustFactor answerBits *
      Probability.avg (fun R =>
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) / total * (cardLow / cardProof * lowDistance R)) ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R) := by
    simpa only [V, QV, total] using hbin
  calc
    spielmanRobustFactor answerBits *
          (coeff * ((Fintype.card F : ℝ) * (8 * ε))) ≤
        spielmanRobustFactor answerBits *
          Probability.avg (fun R =>
            ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
              V X R).card : ℝ) / total * (cardLow / cardProof * lowDistance R)) :=
      mul_le_mul_of_nonneg_left hscaled spielmanRobustFactor_nonneg
    _ ≤ _ := hbinary

set_option maxHeartbeats 60000000 in
/-- The robustness bound of the weighted §8.3 verifier for a proof whose queried symbols all
decode: given the case split (a table far from low degree, or corrected tables violating the
terminal, zero-propagation, edge or input condition), the five-term threshold
`commonTwoIndexWeightedBinaryRobustThresholdValid` is at most
`commonTwoIndexWeightedBinaryDistance`. -/
theorem commonTwoIndex_weightedBinaryDistance_avg_ge_of_valid_sixWay
    {n B f answerBits assignmentDegree constraintDegree degreeBound repairDegree
      inputRepeat proofRepeat : ℕ}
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
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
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
    (hdecode : ∀ x s,
      fieldSymbolDecode (F := F)
        (commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE (inputPadded_proofOracleLength_le_common X
            (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s)))) =
        some (bundledFieldOracle assignment constraint x s))
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE (inputPadded_proofOracleLength_le_common X
            (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s))))
    (hinputZ : ∀ i, eccBoolToFinTwo (binaryExtractInput z i) = W i)
    (hdegree : degreeBound ≤ repairDegree)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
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
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤ degreeBound)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max (Fintype.card
                  (Fin (RouteDimension (StraightLineBridge.inputPaddedTranslatedCircuit
                    X.2.1 X.1.2)) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤ degreeBound)
    (hrootConstraint : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hrootDegreeBound : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hcase :
      let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
      let hX := RouteDimension D
      let hXf : hX ≤ f := (commonTwoIndexRouteDimension_le X hB).trans hBf
      let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
      let edgeTarget := commonTwoIndexEdgeTarget basis hh4 X hXf
        hGateCardCommon hlX
      ((∃ i : Fin (5 * hX),
          (8 * ε : ℝ) ≤
            distanceToCode
              {v : (Fin 1 → F) → F |
                ∃ Q : MvPolynomial (Fin 1) F,
                  Q.totalDegree ≤ assignmentDegree ∧
                    v = fun x => MvPolynomial.eval x Q} (assignment i)) ∨
        (∃ i j b,
          (8 * ε : ℝ) ≤
            distanceToCode
              {v : (Fin 1 → F) → F |
                ∃ Q : MvPolynomial (Fin 1) F,
                  Q.totalDegree ≤ constraintDegree ∧
                    v = fun x => MvPolynomial.eval x Q} (constraint i j b)) ∨
        ∃ A : Fin (5 * hX) → MvPolynomial (Fin 1) F,
        ∃ P : Fin (5 * hX) → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F,
          (∀ i, (A i).totalDegree ≤ assignmentDegree) ∧
          (∀ i, relativeDistance (assignment i)
            (fun x => MvPolynomial.eval x (A i)) < 8 * ε) ∧
          (∀ i j b, (P i j b).totalDegree ≤ constraintDegree ∧
            relativeDistance (constraint i j b)
              (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε) ∧
          (commonTwoIndexTerminalAlternative ε constraint P ∨
            commonTwoIndexZeroAlternative basis hXf ε constraint P ∨
            commonTwoIndexEdgeAlternative (F := F) (l := 5 * hX) (ε := ε) (hl := hlX)
              (assignment := assignment) (constraint := constraint) (A := A) (P := P)
              (edgeTarget := edgeTarget A) ∨
            commonTwoIndexInputFar basis hh4 X hXf W inputFarDelta hlX A))) :
    commonTwoIndexWeightedBinaryRobustThresholdValid
      (answerBits := answerBits)
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hBf hB X ≤
      commonTwoIndexWeightedBinaryDistance
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot
        hn hInput hProof X z := by
  classical
  dsimp at hcase
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
  let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) := fun _ x => x
  let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
  let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2)))
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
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
  have hBpos : 0 < B := by
    exact (Nat.clog_pos (by omega) (by omega)).trans_le hB
  have h5B : 0 < 5 * B := by omega
  let R₀ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot :=
    Classical.choice (algebraicTestRandom_zero_nonempty pivot h5B)
  let binaryDistance : ℝ := Probability.avg (fun R => binaryLocalDistToAccept
    (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R)
  let cardProof : ℝ := ((Aalg + Fintype.card F : ℕ) : ℝ)
  let cardPair : ℝ := Fintype.card (Fin (5 * hX) × Fin 2)
  let carrier : ℝ := ((Aalg + 2 * Fintype.card F : ℕ) : ℝ)
  let totalRepeats : ℝ := inputRepeat + proofRepeat
  let beta : ℝ := (proofRepeat : ℝ) / carrier / totalRepeats
  let theta : ℝ :=
    (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ))
  let factor : ℝ := spielmanRobustFactor answerBits
  let inputLower : ℝ := inputFarDelta - samplingDelta / 324
  let inputMargin : ℝ :=
    (inputFarDelta - samplingDelta / 648) *
      Probability.eventProb (inputLocationEvent (commonTwoIndexInputPoint basis hBf hB X))
  let lowThreshold : ℝ := factor * (beta * ((Fintype.card F : ℝ) * (8 * ε)))
  let terminalThreshold : ℝ :=
    factor * (beta * ((Fintype.card F : ℝ) * (1 - 9 * ε)))
  let zeroThreshold : ℝ :=
    factor * (beta * theta *
      ((Fintype.card (Fin 2 × F) : ℝ) / cardPair) * ((1 - 19 * ε) / 2))
  let edgeThreshold : ℝ :=
    factor * (beta *
      ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) /
        (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5))
  let inputThreshold : ℝ :=
    factor * ((Fintype.card F : ℝ) / carrier / totalRepeats *
      min ((proofRepeat : ℝ) / 2) ((inputRepeat : ℝ) * inputMargin * inputLower) *
        (1 - samplingDelta / 3))
  let rho : ℝ := min lowThreshold
    (min terminalThreshold (min zeroThreshold (min edgeThreshold inputThreshold)))
  have hρ_low : rho ≤ lowThreshold := by
    dsimp [rho]
    exact min_le_left _ _
  have hρ_terminal : rho ≤ terminalThreshold := by
    dsimp [rho]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ_zero : rho ≤ zeroThreshold := by
    dsimp [rho]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_edge : rho ≤ edgeThreshold := by
    dsimp [rho]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_input : rho ≤ inputThreshold := by
    dsimp [rho]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hcarrierPoint : ∀ R, beta ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total * (1 / cardProof) := by
    intro R
    simpa [beta, carrier, cardProof, total, M, V, QV, Aalg, D, hX] using
      (commonTwoIndex_weightedProofCarrier_pointwise_lower
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        hInput hProof X R)
  have hcarrier_mul_avg :
      ∀ (cardField : ℝ)
        (fieldDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ),
        (∀ R, 0 ≤ cardField * fieldDistance R) →
        cardField * beta * Probability.avg fieldDistance ≤
          Probability.avg (fun R =>
            ((weightedProofCarrier (inputRepeat := inputRepeat)
              (proofRepeat := proofRepeat) V X R).card : ℝ) / total *
              (cardField / cardProof * fieldDistance R)) := by
    intro cardField fieldDistance hnonneg
    have hpoint : ∀ R, beta * (cardField * fieldDistance R) ≤
        ((weightedProofCarrier (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V X R).card : ℝ) / total *
          (cardField / cardProof * fieldDistance R) := by
      intro R
      have hmul := mul_le_mul_of_nonneg_right (hcarrierPoint R) (hnonneg R)
      calc
        beta * (cardField * fieldDistance R) ≤
            (((weightedProofCarrier (inputRepeat := inputRepeat)
              (proofRepeat := proofRepeat) V X R).card : ℝ) / total *
              (1 / cardProof)) * (cardField * fieldDistance R) := hmul
        _ = ((weightedProofCarrier (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V X R).card : ℝ) / total *
              (cardField / cardProof * fieldDistance R) := by ring
    calc
      cardField * beta * Probability.avg fieldDistance =
          beta * (cardField * Probability.avg fieldDistance) := by ring
      _ = beta * Probability.avg (fun R => cardField * fieldDistance R) := by
        rw [Probability.avg_mul_left]
      _ = Probability.avg (fun R => beta * (cardField * fieldDistance R)) := by
        simpa only [mul_assoc] using
          (Probability.avg_mul_left beta (fun R => cardField * fieldDistance R)).symm
      _ ≤ _ := Probability.avg_le_avg hpoint
  change rho ≤ binaryDistance
  rcases hcase with hassignment | hconstraint | htables
  · have hlow := commonTwoIndex_lowDegree_to_exactWeightedBinaryDistance_avg_ge
      (ε := ε) (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat)
      hInput hProof basis hh4 hBf hB hGateCardCommon hbits hA hcard direction pivot hn X z
      R₀ hdir assignment constraint hencode
      (Or.inl hassignment)
    have hlow' : lowThreshold ≤ binaryDistance := by
      simpa [lowThreshold, factor, beta, carrier, totalRepeats, binaryDistance, V, QV, M,
        total, hProofLen, Aalg, D, hX] using hlow
    exact hρ_low.trans hlow'
  · have hlow := commonTwoIndex_lowDegree_to_exactWeightedBinaryDistance_avg_ge
      (ε := ε) (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat)
      hInput hProof basis hh4 hBf hB hGateCardCommon hbits hA hcard direction pivot hn X z
      R₀ hdir assignment constraint hencode
      (Or.inr hconstraint)
    have hlow' : lowThreshold ≤ binaryDistance := by
      simpa [lowThreshold, factor, beta, carrier, totalRepeats, binaryDistance, V, QV, M,
        total, hProofLen, Aalg, D, hX] using hlow
    exact hρ_low.trans hlow'
  · rcases htables with ⟨A, P, hdegreeA, hcloseA, hcloseP, halternative⟩
    have hdegreeP : ∀ i j b, (P i j b).totalDegree ≤ constraintDegree := by
      intro i j b
      exact (hcloseP i j b).1
    have hcloseP' : ∀ i j b,
        relativeDistance (constraint i j b)
          (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε := by
      intro i j b
      exact (hcloseP i j b).2
    rcases halternative with hterminal | hzero | hedge | hinput
    · let identityDistance :
          AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
        distanceToCode
          {view : identityQuerySlot F (5 * hX) → F | algebraicIdentityAccepts view}
          (fun q : identityQuerySlot F (5 * hX) =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inr (Sum.inr q))))
      let cardIdentity : ℝ := Fintype.card (identityQuerySlot F (5 * hX))
      have hfield := commonTwoIndex_terminalAlternative_identityDistance_avg_lower
        (ε := ε) basis hBf hB direction pivot X assignment constraint P hdegreeP hterminal
        hrootConstraint
      have hfield' : (1 / cardPair) * (1 - 9 * ε) ≤ Probability.avg identityDistance := by
        simpa [identityDistance, cardPair, rX, nodes, nextLayer, gamma₀, gamma₁, D, hX,
          hXle, hXf, hlX] using hfield
      have hcardPairPos : 0 < cardPair := by
        dsimp [cardPair]
        simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        exact mul_pos (by exact_mod_cast hlX) (by norm_num)
      have hcardIdentityRatio : cardIdentity / cardPair = (Fintype.card F : ℝ) := by
        dsimp [cardIdentity, cardPair]
        rw [identityQuerySlot_card]
        simp only [Fintype.card_prod, Fintype.card_fin]
        have hXpos : 0 < hX := by omega
        have hXreal : (0 : ℝ) < hX := by exact_mod_cast hXpos
        field_simp [ne_of_gt hcardPairPos, ne_of_gt hXreal] ;
          norm_num [Nat.cast_mul]
      have hfieldScaled : (Fintype.card F : ℝ) * (1 - 9 * ε) ≤
          cardIdentity * Probability.avg identityDistance := by
        have hmul := mul_le_mul_of_nonneg_left hfield'
          (by positivity : 0 ≤ cardIdentity)
        calc
          (Fintype.card F : ℝ) * (1 - 9 * ε) =
              cardIdentity * ((1 / cardPair) * (1 - 9 * ε)) := by
            rw [← hcardIdentityRatio]
            ring
          _ ≤ _ := hmul
      have hmass := hcarrier_mul_avg cardIdentity identityDistance (by
        intro R
        exact mul_nonneg (by positivity) (distanceToCode_nonneg _ _))
      have hlower : beta * ((Fintype.card F : ℝ) * (1 - 9 * ε)) ≤
          Probability.avg (fun R =>
            ((weightedProofCarrier (inputRepeat := inputRepeat)
              (proofRepeat := proofRepeat) V X R).card : ℝ) / total *
              (cardIdentity / cardProof * identityDistance R)) := by
        calc
          beta * ((Fintype.card F : ℝ) * (1 - 9 * ε)) =
              cardIdentity * beta * ((1 / cardPair) * (1 - 9 * ε)) := by
            rw [← hcardIdentityRatio]
            ring
          _ ≤ cardIdentity * beta * Probability.avg identityDistance := by
            exact mul_le_mul_of_nonneg_left hfield'
              (by positivity : 0 ≤ cardIdentity * beta)
          _ ≤ _ := hmass
      have hbinary := commonTwoIndex_terminal_identityField_to_exactWeightedBinaryDistance_avg_ge
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hA hcard
        direction pivot hn hInput hProof X z assignment constraint hencode
      have hbinary' : factor * Probability.avg (fun R =>
          ((weightedProofCarrier (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V X R).card : ℝ) / total *
            (cardIdentity / cardProof * identityDistance R)) ≤ binaryDistance := by
        simpa [factor, binaryDistance, identityDistance, cardIdentity, cardProof, rX, nodes,
          nextLayer, gamma₀, gamma₁, D, hX, hXle, hXf, hlX, V, QV, Aalg, M, total,
          hProofLen] using hbinary
      calc
        rho ≤ terminalThreshold := hρ_terminal
        _ = factor * (beta * ((Fintype.card F : ℝ) * (1 - 9 * ε))) := by
          rfl
        _ ≤ factor * Probability.avg (fun R =>
            ((weightedProofCarrier (inputRepeat := inputRepeat)
              (proofRepeat := proofRepeat) V X R).card : ℝ) / total *
              (cardIdentity / cardProof * identityDistance R)) :=
          mul_le_mul_of_nonneg_left hlower spielmanRobustFactor_nonneg
        _ ≤ binaryDistance := hbinary'
    · let zeroDistance :
          AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
        distanceToCode
          {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
            algebraicZeroPropagationAccepts constraintDegree nodes view}
          (fun q : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inr (Sum.inl q))))
      let cardZero : ℝ :=
        Fintype.card (zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)))
      have hfield := commonTwoIndex_zeroAlternative_zeroDistance_avg_lower
        (ε := ε) basis hBf hB direction pivot X assignment constraint P hdegreeP hzero
        hrootConstraint
      have hfield' :
          theta * (1 / cardPair) *
              ((Fintype.card (Fin 2 × F) : ℝ) / cardZero) * ((1 - 19 * ε) / 2) ≤
            Probability.avg zeroDistance := by
        simpa [zeroDistance, cardZero, cardPair, theta, rX, nodes, nextLayer, gamma₀,
          gamma₁, D, hX, hXle, hXf, hlX] using hfield
      have hcardPairPos : 0 < cardPair := by
        dsimp [cardPair]
        simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        exact mul_pos (by exact_mod_cast hlX) (by norm_num)
      have hcardZeroPos : 0 < cardZero := by
        dsimp [cardZero]
        exact_mod_cast (Fintype.card_pos : 0 <
          Fintype.card (zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2))))
      have h5Bpos : 0 < (5 * B : ℝ) := by
        have hBpos : 0 < B := (Nat.clog_pos (by omega) (by omega)).trans_le hB
        exact_mod_cast (show 0 < 5 * B by omega)
      have hfieldScaled :
          theta * ((Fintype.card (Fin 2 × F) : ℝ) / cardPair) *
              ((1 - 19 * ε) / 2) ≤ cardZero * Probability.avg zeroDistance := by
        have hmul := mul_le_mul_of_nonneg_left hfield'
          (by positivity : 0 ≤ cardZero)
        calc
          theta * ((Fintype.card (Fin 2 × F) : ℝ) / cardPair) *
              ((1 - 19 * ε) / 2) =
              cardZero * (theta * (1 / cardPair) *
                ((Fintype.card (Fin 2 × F) : ℝ) / cardZero) *
                ((1 - 19 * ε) / 2)) := by
            field_simp [ne_of_gt hcardZeroPos, ne_of_gt hcardPairPos,
              ne_of_gt h5Bpos]
          _ ≤ _ := hmul
      have hmass := hcarrier_mul_avg cardZero zeroDistance (by
        intro R
        exact mul_nonneg (by positivity) (distanceToCode_nonneg _ _))
      have hlower : beta * theta *
          ((Fintype.card (Fin 2 × F) : ℝ) / cardPair) * ((1 - 19 * ε) / 2) ≤
          Probability.avg (fun R =>
            ((weightedProofCarrier (inputRepeat := inputRepeat)
              (proofRepeat := proofRepeat) V X R).card : ℝ) / total *
              (cardZero / cardProof * zeroDistance R)) := by
        calc
          beta * theta * ((Fintype.card (Fin 2 × F) : ℝ) / cardPair) *
              ((1 - 19 * ε) / 2) =
              cardZero * beta *
                (theta * (1 / cardPair) *
                  ((Fintype.card (Fin 2 × F) : ℝ) / cardZero) *
                  ((1 - 19 * ε) / 2)) := by
            field_simp [ne_of_gt hcardZeroPos, ne_of_gt hcardPairPos,
              ne_of_gt h5Bpos]
          _ ≤ cardZero * beta * Probability.avg zeroDistance := by
            exact mul_le_mul_of_nonneg_left hfield'
              (by positivity : 0 ≤ cardZero * beta)
          _ ≤ _ := hmass
      have hbinary := commonTwoIndex_zeroPropagation_to_exactWeightedBinaryDistance_avg_ge
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hA hcard
        direction pivot hn hInput hProof X z assignment constraint hencode
      have hbinary' : factor * Probability.avg (fun R =>
          ((weightedProofCarrier (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V X R).card : ℝ) / total *
            (cardZero / cardProof * zeroDistance R)) ≤ binaryDistance := by
        simpa [factor, binaryDistance, zeroDistance, cardZero, cardProof, rX, nodes,
          nextLayer, gamma₀, gamma₁, D, hX, hXle, hXf, hlX, V, QV, Aalg, M, total,
          hProofLen] using hbinary
      calc
        rho ≤ zeroThreshold := hρ_zero
        _ = factor * (beta * theta *
            ((Fintype.card (Fin 2 × F) : ℝ) / cardPair) * ((1 - 19 * ε) / 2)) := by
          rfl
        _ ≤ factor * Probability.avg (fun R =>
            ((weightedProofCarrier (inputRepeat := inputRepeat)
              (proofRepeat := proofRepeat) V X R).card : ℝ) / total *
              (cardZero / cardProof * zeroDistance R)) :=
          mul_le_mul_of_nonneg_left hlower spielmanRobustFactor_nonneg
        _ ≤ binaryDistance := hbinary'
    · let edgeDistance :
          AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
        distanceToCode
          {view : edgeQuerySlot F (5 * hX) → F |
            algebraicEdgeAccepts pivot
              (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
              (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) (rX R) view}
          (fun q : edgeQuerySlot F (5 * hX) =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inl q)))
      let cardEdge : ℝ := Fintype.card (edgeQuerySlot F (5 * hX))
      have hfield := commonTwoIndex_edgeAlternative_edgeDistance_avg_lower
        (ε := ε) basis hh4 hBf hB hGateCardCommon direction pivot X assignment constraint A P
        hdegreeA hdegreeP hedge hresDegree₀ hresDegree₁ hrootDegreeBound
      have hfield' :
          (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5) ≤
            Probability.avg edgeDistance := by
        simpa [edgeDistance, cardEdge, rX, nodes, nextLayer, gamma₀, gamma₁, D, hX,
          hXle, hXf, hlX] using hfield
      have hmass := hcarrier_mul_avg cardEdge edgeDistance (by
        intro R
        exact mul_nonneg (by positivity) (distanceToCode_nonneg _ _))
      have hlower : beta *
          ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) /
            (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5) ≤
          Probability.avg (fun R =>
            ((weightedProofCarrier (inputRepeat := inputRepeat)
              (proofRepeat := proofRepeat) V X R).card : ℝ) / total *
              (cardEdge / cardProof * edgeDistance R)) := by
        have hmul := mul_le_mul_of_nonneg_left hfield'
          (by positivity : 0 ≤ cardEdge * beta)
        calc
          beta * ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) /
              (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5) =
              cardEdge * beta *
                ((1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5)) := by
            dsimp [cardEdge]
            ring
          _ ≤ cardEdge * beta * Probability.avg edgeDistance := hmul
          _ ≤ _ := hmass
      have hbinary := commonTwoIndex_edge_to_exactWeightedBinaryDistance_avg_ge
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hA hcard
        direction pivot hn hInput hProof X z assignment constraint hencode
      have hbinary' : factor * Probability.avg (fun R =>
          ((weightedProofCarrier (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V X R).card : ℝ) / total *
            (cardEdge / cardProof * edgeDistance R)) ≤ binaryDistance := by
        simpa [factor, binaryDistance, edgeDistance, cardEdge, cardProof, rX, nodes,
          nextLayer, gamma₀, gamma₁, D, hX, hXle, hXf, hlX, V, QV, Aalg, M, total,
          hProofLen] using hbinary
      calc
        rho ≤ edgeThreshold := hρ_edge
        _ = factor * (beta *
            ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) /
              (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5)) := by
          rfl
        _ ≤ factor * Probability.avg (fun R =>
            ((weightedProofCarrier (inputRepeat := inputRepeat)
              (proofRepeat := proofRepeat) V X R).card : ℝ) / total *
              (cardEdge / cardProof * edgeDistance R)) :=
          mul_le_mul_of_nonneg_left hlower spielmanRobustFactor_nonneg
        _ ≤ binaryDistance := hbinary'
    · have hdegreeA0 :
          (A ⟨0, hlX⟩).totalDegree ≤ repairDegree :=
        have hassignmentDegree : assignmentDegree ≤ degreeBound := by
          have hmul := (le_max_right constraintDegree
            (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree)).trans hresDegree₀
          have hcard : Fintype.card (Fin 4 → ZMod 2) = 16 := by simp
          rw [hcard] at hmul
          omega
        (hdegreeA ⟨0, hlX⟩).trans (hassignmentDegree.trans hdegree)
      have hinputBound := commonTwoIndex_goodLine_exactWeightedBinaryDistance_avg_ge_of_quantitativeInput
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (lambda := lambda) (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        (repairDegree := repairDegree) (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot
        hcard hcardRepair hn hInput hProof X W z assignment constraint A hdecode hinputZ hdegree
        hdir hinput hsmall hlambda hsamplingDelta hε hinput_lt hinput_le_one hdegree_param
        hdegreeA0 (hcloseA ⟨0, hlX⟩) hparam hproof_param
      have hinputBound' : inputThreshold ≤ binaryDistance := by
        simpa [commonTwoIndexGoodLineExactWeightedBinaryEndpoint, inputThreshold, factor,
          inputLower, inputMargin, carrier, totalRepeats,
          binaryDistance, V, QV, Aalg, M, total, hProofLen, D, hX, hXle, hXf, hlX] using
          hinputBound
      exact hρ_input.trans hinputBound'

set_option maxHeartbeats 60000000 in
/-- The robustness bound of the weighted §8.3 verifier: if `W` is `inputFarDelta`-far from the
Circuit Value language on `X` and `Fintype.card F = 2 ^ answerBits`, then for every binary oracle
`z` with input part `W` the five-term threshold
`commonTwoIndexWeightedBinaryRobustThresholdValid` is at most
`commonTwoIndexWeightedBinaryDistance`. -/
theorem commonTwoIndex_weightedBinaryDistance_avg_ge_of_sixWay
    {n B f answerBits assignmentDegree constraintDegree degreeBound repairDegree
      inputRepeat proofRepeat : ℕ}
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
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hcardEq : Fintype.card F = 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
    (hn : 0 < n)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W inputFarDelta)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (hinputZ : ∀ i, eccBoolToFinTwo (binaryExtractInput z i) = W i)
    (hdegree : degreeBound ≤ repairDegree)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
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
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤ degreeBound)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max (Fintype.card
                  (Fin (RouteDimension (StraightLineBridge.inputPaddedTranslatedCircuit
                    X.2.1 X.1.2)) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤ degreeBound)
    (hrootConstraint : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hrootDegreeBound : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    commonTwoIndexWeightedBinaryRobustThresholdValid
      (answerBits := answerBits) (ε := ε) (samplingDelta := samplingDelta)
      (inputFarDelta := inputFarDelta) (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) basis hBf hB X ≤
      commonTwoIndexWeightedBinaryDistance
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot
        hn hInput hProof X z := by
  classical
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let edgeTarget := commonTwoIndexEdgeTarget basis hh4 X hXf hGateCardCommon hlX
  let proofLocal : Fin (proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
    fun p => commonTwoIndexDecodedFieldProof hbits z
      (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
        (Fin.natAdd n p))
  rcases binaryProof_unbundle_or_invalid hcard proofLocal with hbad | hvalid
  · exact absurd hbad (by
      rintro ⟨p, hp⟩
      rcases fieldSymbolDecode_total_of_card_eq hcardEq (proofLocal p) with ⟨y, hy⟩
      rw [hy] at hp
      cases hp)
  · rcases hvalid with ⟨assignment, constraint, hdecodeLocal, hencodeLocal⟩
    have hdecode : ∀ x s,
        fieldSymbolDecode (F := F)
            (commonTwoIndexDecodedFieldProof hbits z
              (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
                (Fin.natAdd n (proofOraclePosition x s)))) =
          some (bundledFieldOracle assignment constraint x s) := by
      intro x s
      simpa [proofLocal, D, hX, hXle] using hdecodeLocal x s
    have hencode : ∀ x s,
        fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
          commonTwoIndexDecodedFieldProof hbits z
            (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
              (Fin.natAdd n (proofOraclePosition x s))) := by
      intro x s
      simpa [proofLocal, D, hX, hXle] using hencodeLocal x s
    have hsplit := lowDegreeAlternative_or_correctedTables
      (l := 5 * hX) (m := 1) (dA := assignmentDegree) (dP := constraintDegree)
      assignment constraint (ε := ε)
    refine commonTwoIndex_weightedBinaryDistance_avg_ge_of_valid_sixWay
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (repairDegree := repairDegree)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (lambda := lambda) (basis := basis) (hh4 := hh4) (hBf := hBf) (hB := hB)
      (hGateCardCommon := hGateCardCommon) (hbits := hbits) (hA := hA)
      (hcard := hcard) (direction := direction) (pivot := pivot)
      (hcardRepair := hcardRepair) (hn := hn) (hInput := hInput) (hProof := hProof)
      (X := X) (W := W) (z := z) (assignment := assignment) (constraint := constraint)
      (hdecode := hdecode) (hencode := hencode) (hinputZ := hinputZ)
      (hdegree := hdegree) (hdir := hdir) (hsmall := hsmall) (hlambda := hlambda)
      (hsamplingDelta := hsamplingDelta) (hε := hε) (hinput_lt := hinput_lt)
      (hinput_le_one := hinput_le_one) (hdegree_param := hdegree_param)
      (hparam := hparam) (hproof_param := hproof_param)
      (hresDegree₀ := hresDegree₀) (hresDegree₁ := hresDegree₁)
      (hrootConstraint := hrootConstraint) (hrootDegreeBound := hrootDegreeBound) (by
        dsimp
        rcases hsplit with hassignment | hconstraint | htables
        · exact Or.inl hassignment
        · exact Or.inr (Or.inl hconstraint)
        · rcases htables with ⟨A, P, hdegreeA, hcloseA, hcloseP⟩
          have hdegreeP : ∀ i j b, (P i j b).totalDegree ≤ constraintDegree := by
            intro i j b
            exact (hcloseP i j b).1
          have hcloseP' : ∀ i j b,
              relativeDistance (constraint i j b)
                (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε := by
            intro i j b
            exact (hcloseP i j b).2
          refine Or.inr (Or.inr ⟨A, P, hdegreeA, hcloseA, hcloseP, ?_⟩)
          by_cases hterminal : commonTwoIndexTerminalAlternative ε constraint P
          · exact Or.inl hterminal
          by_cases hzero : commonTwoIndexZeroAlternative basis hXf ε constraint P
          · exact Or.inr (Or.inl hzero)
          by_cases hedge : commonTwoIndexEdgeAlternative ε hlX assignment constraint A P
              (edgeTarget A)
          · exact Or.inr (Or.inr (Or.inl hedge))
          have hinput : commonTwoIndexInputFar basis hh4 X hXf W inputFarDelta hlX A := by
            by_contra hnot
            have hinput' : ¬ inputFarDelta ≤ relativeDistance W (fun i : Fin n =>
                if zmodTwoToBool
                    (basis.repr
                      (MvPolynomial.aeval
                        (fun q => structuredBinaryBlockNode basis hXf
                          (twoIndexInputGrid D (commonTwoIndexOneInputNodePerVar X) i q))
                        (A ⟨0, hlX⟩))
                      ⟨2, lt_of_lt_of_le (by decide) hh4⟩)
                then 1 else 0) := by
              simpa [commonTwoIndexInputFar, D, hX, hXf, hlX] using hnot
            have hinputLt : relativeDistance W (fun i : Fin n =>
                if zmodTwoToBool
                    (basis.repr
                      (MvPolynomial.aeval
                        (fun q => structuredBinaryBlockNode basis hXf
                          (twoIndexInputGrid D (commonTwoIndexOneInputNodePerVar X) i q))
                        (A ⟨0, hlX⟩))
                      ⟨2, lt_of_lt_of_le (by decide) hh4⟩)
                then 1 else 0) < inputFarDelta := lt_of_not_ge hinput'
            have hnotIdentity : ¬ ∃ i b,
                relativeDistance (constraint i (Fin.last 1) b)
                    (fun x => MvPolynomial.eval x (P i (Fin.last 1) b)) ≤ 8 * ε ∧
                  ∃ x, MvPolynomial.eval x (P i (Fin.last 1) b) ≠ 0 := by
              simpa [commonTwoIndexTerminalAlternative] using hterminal
            have hnotZero : ¬ ∃ i j b,
                relativeDistance (constraint i j.succ b)
                    (fun x => MvPolynomial.eval x (P i j.succ b)) ≤ 8 * ε ∧
                  relativeDistance (constraint i j.castSucc b)
                    (fun x => MvPolynomial.eval x (P i j.castSucc b)) ≤ 8 * ε ∧
                  ¬ zeroPropagationEquation (structuredHNodes basis hXf) j
                    (fun x => MvPolynomial.eval x (P i j.castSucc b))
                    (fun x => MvPolynomial.eval x (P i j.succ b)) := by
              simpa [commonTwoIndexZeroAlternative] using hzero
            have hnotEdge : ¬ ∃ i,
                relativeDistance (constraint i 0 0)
                    (fun x => MvPolynomial.eval x (P i 0 0)) ≤ 8 * ε ∧
                  relativeDistance (constraint i 0 1)
                    (fun x => MvPolynomial.eval x (P i 0 1)) ≤ 8 * ε ∧
                  relativeDistance (assignment i)
                    (fun x => MvPolynomial.eval x (A i)) ≤ 8 * ε ∧
                  relativeDistance (assignment (wrappedDeBruijnLayerSuccessor hlX i))
                    (fun x => MvPolynomial.eval x
                      (A (wrappedDeBruijnLayerSuccessor hlX i))) ≤ 8 * ε ∧
                  ¬ ∀ x,
                    (MvPolynomial.eval x (P i 0 0), MvPolynomial.eval x (P i 0 1)) =
                      structuredASConstraintValue basis hh4 hXf (by decide)
                        (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2)
                        hlX (commonTwoIndexGateRulePolynomial basis hh4 hGateCardCommon)
                        (commonTwoIndexGateInterpolants basis X hXf hGateCardCommon)
                        (fun j => A j) i x := by
              simpa only [commonTwoIndexEdgeAlternative, edgeTarget,
                commonTwoIndexEdgeTarget] using hedge
            have hfalse : False := commonTwoIndex_correctedTables_allGood_input_impossible
              (F := F) (Y := Y) (n := n) (f := f) (ε := ε)
              (basis := basis) (hh4 := hh4) (hBf := hBf) (hB := hB)
              (hGateCardCommon := hGateCardCommon) (X := X) (W := W)
              (δ := inputFarDelta) (hn := hn) (hfar := hfar)
              (assignment := assignment) (constraint := constraint) (A := A) (P := P)
              (hcloseA := hcloseA) (hcloseP := hcloseP')
              (hnotIdentity := hnotIdentity) (hnotZero := hnotZero)
              (hnotEdge := hnotEdge) (hinput := hinputLt)
            exact hfalse.elim
          exact Or.inr (Or.inr (Or.inr hinput))
      )


/-! ### Repeat-weighted transport of a base-view distance bound

These two facts are stated for an arbitrary `MixedQueryPCPVerifier`: the weighted relative
distance dominates `min inputRepeat proofRepeat / (inputRepeat + proofRepeat)` times the plain
relative distance, and consequently a pointwise distance-to-code bound on the *base* view
transports through `exactWeightedMixedQueryVerifier` at that same factor.  Compare
`exactWeightedBinaryLocalDistToAccept_avg_ge_of_distanceToCode`, which assumes the bound on the
*lifted* view and therefore pays no repeat factor. -/

/-- The repeat-weighted relative distance of two local views is at least
`min inputRepeat proofRepeat / (inputRepeat + proofRepeat)` times their plain relative distance. -/
theorem weightedRelativeDistance_ge_min_repeat_mul_relativeDistance
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand)
    (u v : Fin queryCount → MixedQueryAnswer a) :
    (min (inputRepeat : ℝ) (proofRepeat : ℝ) /
        (inputRepeat + proofRepeat : ℝ)) * RobustLTC.relativeDistance u v ≤
      weightedRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u v := by
  classical
  let P : Fin queryCount → Prop := fun q =>
    ∃ k, V.query x R q = Sum.inl k
  let T : Fin queryCount → MixedQueryTarget K proofLen := fun q => V.query x R q
  let I : Finset (Fin queryCount) :=
    Finset.univ.filter (fun q => P q ∧ u q ≠ v q)
  let J : Finset (Fin queryCount) :=
    Finset.univ.filter (fun q => ¬ P q ∧ u q ≠ v q)
  let N : Finset (Fin queryCount) :=
    Finset.univ.filter (fun q => u q ≠ v q)
  have hV : ∀ q, V.query x R q = T q := by
    intro q
    rfl
  have hPin : ∀ q, mixedQueryTargetIsInput (T q) ↔ P q := by
    intro q
    cases hq : V.query x R q with
    | inl k => simp [T, P, mixedQueryTargetIsInput, hq]
    | inr p => simp [T, P, mixedQueryTargetIsInput, hq]
  have hPproof : ∀ q, mixedQueryTargetIsProof (T q) ↔ ¬ P q := by
    intro q
    cases hq : V.query x R q with
    | inl k => simp [T, P, mixedQueryTargetIsProof, hq]
    | inr p => simp [T, P, mixedQueryTargetIsProof, hq]
  have hIcard :
      (weightedInputMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u v).card = inputRepeat * I.card := by
    simpa [I] using
      (weightedInputMismatchSet_card_eq_copy_mul
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R P T hV hPin u v)
  have hJcard :
      (weightedProofMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u v).card = proofRepeat * J.card := by
    simpa [J] using
      (weightedProofMismatchSet_card_eq_copy_mul
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R (fun q => ¬ P q) T
          hV hPproof u v)
  have hpart : I.card + J.card = N.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := N) P
    simpa [I, J, N, Finset.filter_filter, and_assoc, and_left_comm, and_comm] using h
  have hpartReal : (N.card : ℝ) = (I.card : ℝ) + (J.card : ℝ) := by
    exact_mod_cast hpart.symm
  have hcount :
      min (inputRepeat : ℝ) (proofRepeat : ℝ) * (N.card : ℝ) ≤
        (inputRepeat : ℝ) * (I.card : ℝ) + (proofRepeat : ℝ) * (J.card : ℝ) := by
    rw [hpartReal]
    calc
      min (inputRepeat : ℝ) (proofRepeat : ℝ) *
          ((I.card : ℝ) + (J.card : ℝ)) =
          min (inputRepeat : ℝ) (proofRepeat : ℝ) * (I.card : ℝ) +
            min (inputRepeat : ℝ) (proofRepeat : ℝ) * (J.card : ℝ) := by ring
      _ ≤ (inputRepeat : ℝ) * (I.card : ℝ) +
            (proofRepeat : ℝ) * (J.card : ℝ) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left _ _)
            (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (Nat.cast_nonneg _))
  have hq : (0 : ℝ) < (queryCount : ℝ) := by
    exact_mod_cast hQuery
  have hs : (0 : ℝ) < (inputRepeat + proofRepeat : ℝ) := by
    exact_mod_cast add_pos hInput hProof
  rw [weightedRelativeDistance_eq_add_contributions V x R u v]
  unfold weightedInputContribution weightedProofContribution
  rw [hIcard, hJcard]
  push_cast
  simp only [RobustLTC.relativeDistance, RobustLTC.hammingDistance]
  simp only [Fintype.card_fin]
  change
    (min (inputRepeat : ℝ) (proofRepeat : ℝ) /
        (inputRepeat + proofRepeat : ℝ)) * ((N.card : ℝ) / (queryCount : ℝ)) ≤
      ((inputRepeat : ℝ) * (I.card : ℝ)) /
          ((queryCount : ℝ) * (inputRepeat + proofRepeat : ℝ)) +
        ((proofRepeat : ℝ) * (J.card : ℝ)) /
          ((queryCount : ℝ) * (inputRepeat + proofRepeat : ℝ))
  calc
    (min (inputRepeat : ℝ) (proofRepeat : ℝ) /
        (inputRepeat + proofRepeat : ℝ)) * ((N.card : ℝ) / (queryCount : ℝ)) =
        (min (inputRepeat : ℝ) (proofRepeat : ℝ) * (N.card : ℝ)) /
          ((queryCount : ℝ) * (inputRepeat + proofRepeat : ℝ)) := by
      field_simp
    _ ≤ ((inputRepeat : ℝ) * (I.card : ℝ) +
          (proofRepeat : ℝ) * (J.card : ℝ)) /
        ((queryCount : ℝ) * (inputRepeat + proofRepeat : ℝ)) := by
      exact div_le_div_of_nonneg_right hcount
        (le_of_lt (mul_pos hq hs))
    _ = ((inputRepeat : ℝ) * (I.card : ℝ)) /
          ((queryCount : ℝ) * (inputRepeat + proofRepeat : ℝ)) +
        ((proofRepeat : ℝ) * (J.card : ℝ)) /
          ((queryCount : ℝ) * (inputRepeat + proofRepeat : ℝ)) := by
      rw [add_div]

/-- A pointwise lower bound `rho` on the base view's distance to the accepted set, with average
at least `rhoLower`, gives the averaged binary local distance bound
`spielmanRobustFactor a * (min inputRepeat proofRepeat / (inputRepeat + proofRepeat)) * rhoLower`
for `exactWeightedMixedQueryVerifier`. -/
theorem exactWeightedBinaryLocalDistToAccept_avg_ge_of_base_distance
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hA : 0 < a) (x : X)
    (z : Rand → Fin (K + binaryProofLength a proofLen) → Fin 2)
    {rho : Rand → ℝ} {rhoLower : ℝ}
    (hbase : ∀ R, rho R ≤
      RobustLTC.distanceToCode
        {w | V.acceptLocal x R w}
        (V.localView x (binaryExtractInput (z R))
          (binaryDecodedProofNearest (z R)) R))
    (hC : ∀ R, Set.Nonempty {c | V.acceptLocal x R c ∧ V.queryCompatible x R c})
    (hρ : rhoLower ≤ Probability.avg rho) :
    spielmanRobustFactor a *
        (min (inputRepeat : ℝ) (proofRepeat : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) * rhoLower ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x (z R) R) := by
  classical
  let κ : ℝ := min (inputRepeat : ℝ) (proofRepeat : ℝ) /
    (inputRepeat + proofRepeat : ℝ)
  have hκ : 0 ≤ κ := by
    dsimp [κ]
    positivity
  have hpoint : ∀ R,
      spielmanRobustFactor a * κ * rho R ≤
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x (z R) R := by
    intro R
    calc
      spielmanRobustFactor a * κ * rho R =
          spielmanRobustFactor a * (κ * rho R) := by ring
      _ ≤ binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x (z R) R := by
        apply exactWeightedBinaryLocalDistToAccept_ge_of_base_view
          V hQuery hK hProofLen hInput hProof hA x (z R) R
        · intro c hacc hcompatShape
          have hcompat : V.queryCompatible x R c := by
            intro j
            cases hq : V.query x R j with
            | inl k => simpa [MixedQueryPCPVerifier.queryCompatible, hq] using hcompatShape j
            | inr p => simpa [MixedQueryPCPVerifier.queryCompatible, hq] using hcompatShape j
          have hbaseRel : rho R ≤ RobustLTC.relativeDistance
              (V.localView x (binaryExtractInput (z R))
                (binaryDecodedProofNearest (z R)) R) c := by
            exact (hbase R).trans (RobustLTC.distanceToCode_le
              (C := {w | V.acceptLocal x R w})
              (r := V.localView x (binaryExtractInput (z R))
                (binaryDecodedProofNearest (z R)) R) hacc)
          have hview : exactWeightedBaseView V hInput hProof x R
                (binaryDecodedLocalViewNearest
                  (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x
                    (z R) R) =
              V.localView x (binaryExtractInput (z R))
                (binaryDecodedProofNearest (z R)) R := by
            rw [show binaryDecodedLocalViewNearest
                (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x (z R) R =
                (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof).localView x
                  (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R by
              simpa using binaryDecodedLocalViewNearest_eq_localView_extracted
                (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x (z R) R]
            exact exactWeightedBaseView_localView_eq V hK hProofLen hInput hProof x
              (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R
          have hweighted := weightedRelativeDistance_ge_min_repeat_mul_relativeDistance
            V hQuery hInput hProof x R
            (V.localView x (binaryExtractInput (z R))
              (binaryDecodedProofNearest (z R)) R) c
          rw [hview]
          calc
            κ * rho R ≤ κ * RobustLTC.relativeDistance
                (V.localView x (binaryExtractInput (z R))
                  (binaryDecodedProofNearest (z R)) R) c :=
              mul_le_mul_of_nonneg_left hbaseRel hκ
            _ ≤ weightedRelativeDistance (inputRepeat := inputRepeat)
                (proofRepeat := proofRepeat) V x R
                (V.localView x (binaryExtractInput (z R))
                  (binaryDecodedProofNearest (z R)) R) c := by
              simpa [κ] using hweighted
        · rcases hC R with ⟨c, hc⟩
          refine ⟨c, hc.1, ?_⟩
          intro j
          cases hq : V.query x R j with
          | inl k => simpa [MixedQueryPCPVerifier.queryCompatible, hq] using hc.2 j
          | inr p => simpa [MixedQueryPCPVerifier.queryCompatible, hq] using hc.2 j
  have hfactor : 0 ≤ spielmanRobustFactor a * κ :=
    mul_nonneg spielmanRobustFactor_nonneg hκ
  calc
    spielmanRobustFactor a * κ * rhoLower ≤
        spielmanRobustFactor a * κ * Probability.avg rho :=
      mul_le_mul_of_nonneg_left hρ hfactor
    _ = Probability.avg (fun R => spielmanRobustFactor a * κ * rho R) := by
      rw [Probability.avg_mul_left]
    _ ≤ Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x (z R) R) :=
      Probability.avg_le_avg hpoint

end
end PCP.BGHSV04
