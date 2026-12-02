import PCP.BGHSV04.Common.CaseSplit
import PCP.BGHSV04.Common.WeightedFullWord
import PCP.BGHSV04.Robustness.TailDistance
import PCP.BGHSV04.Common.LayerAverage
import PCP.BGHSV04.Common.Zero.FieldTransport
import PCP.BGHSV04.Common.Zero.BinaryTransfer

/-!
# Pointwise zero-propagation bound on the weighted distance

For each random string `R`, this file bounds the unnormalized zero-propagation distance of the
projected algebraic view by the unnormalized explicit weighted distance of the common two-index
verifier (`commonTwoIndex_zeroAlternative_pointwise_weightedDistance_lower`), for the zero
alternative of Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan (*Robust PCPs of Proximity*).
The proof combines the decoding of field symbols, the binary transfer
`zeroPropagationMass_le_carrier_mul_shortDistance_of_valid`, the identity
`explicitShortQueryDistance_eq_weighted`, and the bound `shortQuerySlotOfRandom_card_le` on the
size of the local query slot. The average over `R` is taken in
`commonTwoIndex_zeroAlternative_weightedDistance_lower_refactored`.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.MRLowDegree
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

set_option maxHeartbeats 12000000 in
/-- If `proof` encodes the bundled field oracle of `assignment` and `constraint`, then for every
random string `R`, `|Z| · zeroDistance R ≤ (|A| + 2|F|) · pointwiseDistance R`, where `Z` is the
zero-propagation query index, `zeroDistance` the zero-propagation distance of the projected
algebraic view and `pointwiseDistance` the explicit short-query weighted distance. -/
theorem commonTwoIndex_zeroAlternative_pointwise_weightedDistance_lower
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits) (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1) (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (X : CircuitValueInput n)
    (proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits))
    (assignment : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → Fin 2 → Fin 2 →
        (Fin 1 → F) → F)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proof (Fin.castLE
          (inputPadded_proofOracleLength_le_common X (commonTwoIndexRouteDimension_le X hB))
          (Fin.natAdd n (proofOraclePosition x s)))) :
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
      fun q => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) q)
    let inputLocal : Fin n → Fin (2 ^ answerBits) :=
      fun i => word (Fin.castAdd (proofOracleLength F (5 * hX) 1) i)
    let proofLocal : Fin (proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
      fun j => word (Fin.natAdd n j)

    let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F := structuredHNodes basis hXf
    let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
      fun j => wrappedDeBruijnLayerSuccessor hlX j
    let gamma₀ : (Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F)) :=
      fun _ x => x
    let gamma₁ : (Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F)) :=
      fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
    let zeroDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      distanceToCode
        {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
          algebraicZeroPropagationAccepts constraintDegree nodes view}
        (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (projectAlgebraicTestRandom pivot hlX R)
          (Sum.inr (Sum.inr (Sum.inl q))))
    let pointwiseDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      explicitShortQueryWeightedDistance (H := Fintype.card (Fin hX → ZMod 2))
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 inputPoint hinj hbits direction pivot
        edgeRule₀ edgeRule₁ hlX nodes nextLayer gamma₀ gamma₁
        (projectAlgebraicTestRandom pivot hlX R)
        inputLocal proofLocal
    ∀ R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot,
      (Fintype.card (zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2))) : ℝ) *
          zeroDistance R ≤
        ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
            (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
          pointwiseDistance R := by
  classical
  dsimp
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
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
    fun q => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) q)
  let inputLocal : Fin n → Fin (2 ^ answerBits) :=
    fun i => word (Fin.castAdd (proofOracleLength F (5 * hX) 1) i)
  let proofLocal : Fin (proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
    fun j => word (Fin.natAdd n j)
  let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F := structuredHNodes basis hXf
  let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
    fun j => wrappedDeBruijnLayerSuccessor hlX j
  let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) := fun _ x => x
  let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
  have hencodeLocal : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proofLocal (proofOraclePosition x s) := by
    intro x s
    simpa [proofLocal, word] using hencode x s
  let zeroDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
        algebraicZeroPropagationAccepts constraintDegree nodes view}
      (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ (projectAlgebraicTestRandom pivot hlX R)
        (Sum.inr (Sum.inr (Sum.inl q))))
  intro R
  let rX := projectAlgebraicTestRandom (h := Fintype.card (Fin hX → ZMod 2))
    pivot hlX R
  let fieldView : algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) → F := fun q =>
    algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ rX q
  let : DecidableEq (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))) := shortAlgebraicQueryDecidableEq
  let : DecidableEq (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
    shortProximityQueryDecidableEq direction pivot rX.lowLine inputPoint
  let : Fintype (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
    shortProximityQueryFintype direction pivot rX.lowLine inputPoint hinj
  let : Fintype (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) ⊕
      proximityQuerySlot direction pivot rX.lowLine inputPoint) := inferInstance
  let : DecidableEq (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) ⊕
      proximityQuerySlot direction pivot rX.lowLine inputPoint) := inferInstance
  let : Fintype (shortQuerySlotOfRandom inputPoint direction pivot rX) :=
    (inferInstance : Fintype (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) ⊕
      proximityQuerySlot direction pivot rX.lowLine inputPoint))
  let : DecidableEq (shortQuerySlotOfRandom inputPoint direction pivot rX) :=
    (inferInstance : DecidableEq (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) ⊕
      proximityQuerySlot direction pivot rX.lowLine inputPoint))
  let : Nonempty (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))) :=
    ⟨Sum.inl (Sum.inl (⟨0, hlX⟩, 0))⟩
  let : Nonempty (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
    ⟨Sum.inl 0⟩
  let localWord : shortQuerySlotOfRandom inputPoint direction pivot rX →
      Fin (2 ^ answerBits) := fun q => combineProof inputLocal proofLocal
    (Fin.cast (by simp)
      (shortQueryPositionOfRandom (F := F) (Y := Y) (K := n)
        (l := 5 * hX) (n := 0)
        (H := Fintype.card (Fin hX → ZMod 2)) hlX inputPoint direction pivot
        nodes nextLayer gamma₀ gamma₁ rX q))
  have hdecode : ∀ q, fieldSymbolDecode (F := F) (localWord (Sum.inl q)) =
      some (fieldView q) := by
    intro q
    have hcanonical := shortQueryCanonicalReadback_algebraic_of_unbundled
      hcard hlX inputPoint direction pivot nodes nextLayer gamma₀ gamma₁
      assignment constraint inputLocal proofLocal hencodeLocal rX q
    simpa [localWord, fieldView, combineProof, shortQueryPositionOfRandom] using hcanonical
  have haccepted : ∃ localView :
      (algebraicQuerySlot F (5 * hX) 0 (Fintype.card (Fin hX → ZMod 2)) ⊕
        proximityQuerySlot direction pivot rX.lowLine inputPoint) →
        Fin (2 ^ answerBits),
      shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree constraintDegree
        degreeBound nodes direction pivot edgeRule₀ edgeRule₁ rX localView := by
    rcases shortQueryAccepts_nonempty basis hh4 inputPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ rX hcard with
      ⟨localView, hlocal, _⟩
    exact ⟨localView, hlocal⟩
  have htransfer := zeroPropagationMass_le_carrier_mul_shortDistance_of_valid
    (assignmentDegree := assignmentDegree)
    (constraintDegree := constraintDegree)
    (degreeBound := degreeBound)
    basis hh4 inputPoint hbits direction pivot edgeRule₀ edgeRule₁ hlX nodes
    rX fieldView localWord hcard hdecode
  calc
    _ ≤ (Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) ⊕
        proximityQuerySlot direction pivot rX.lowLine inputPoint) : ℝ) *
        distanceToCode
          {view : shortQuerySlotOfRandom inputPoint direction pivot rX →
              Fin (2 ^ answerBits) |
            shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree constraintDegree
              degreeBound nodes direction pivot edgeRule₀ edgeRule₁ rX view}
          localWord := by
      change (Fintype.card (zeroPropagationQueryIndex F
          (Fintype.card (Fin hX → ZMod 2))) : ℝ) *
          distanceToCode
            {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
              algebraicZeroPropagationAccepts constraintDegree nodes view}
            (fun q => fieldView (Sum.inr (Sum.inr (Sum.inl q)))) ≤ _
      exact htransfer
    _ ≤ ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
        distanceToCode
          {view : shortQuerySlotOfRandom inputPoint direction pivot rX →
              Fin (2 ^ answerBits) |
            shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree constraintDegree
              degreeBound nodes direction pivot edgeRule₀ edgeRule₁ rX view}
          localWord := by
      have hcardCarrier := shortQuerySlotOfRandom_card_le inputPoint hinj
        direction pivot rX
      have hcardCarrier' :
          (Fintype.card (algebraicQuerySlot F (5 * hX) 0
            (Fintype.card (Fin hX → ZMod 2)) ⊕
            proximityQuerySlot direction pivot rX.lowLine inputPoint) : ℝ) ≤
            ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
              (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) := by
        have hnat : Nat.card (algebraicQuerySlot F (5 * hX) 0
            (Fintype.card (Fin hX → ZMod 2)) ⊕
            proximityQuerySlot direction pivot rX.lowLine inputPoint) ≤
            Fintype.card (algebraicQuerySlot F (5 * hX) 0
              (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F := by
          change Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX) ≤ _
          exact hcardCarrier
        have hnat' : Fintype.card (algebraicQuerySlot F (5 * hX) 0
            (Fintype.card (Fin hX → ZMod 2)) ⊕
            proximityQuerySlot direction pivot rX.lowLine inputPoint) ≤
            Fintype.card (algebraicQuerySlot F (5 * hX) 0
              (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F := by
          simpa only [Nat.card_eq_fintype_card] using hnat
        exact_mod_cast hnat'
      exact mul_le_mul_of_nonneg_right hcardCarrier'
        (distanceToCode_nonneg _ _)
    _ = ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
        explicitShortQueryWeightedDistance (H := Fintype.card (Fin hX → ZMod 2))
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 inputPoint hinj hbits direction pivot
          edgeRule₀ edgeRule₁ hlX nodes nextLayer gamma₀ gamma₁ rX
          inputLocal proofLocal := by
      change ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
          explicitShortQueryDistance (assignmentDegree := assignmentDegree)
            (constraintDegree := constraintDegree) (degreeBound := degreeBound)
            basis hh4 inputPoint hinj hbits direction pivot edgeRule₀ edgeRule₁ hlX nodes
            nextLayer gamma₀ gamma₁ rX inputLocal proofLocal = _
      rw [explicitShortQueryDistance_eq_weighted (hcard := hcard)]


end
end
end PCP.BGHSV04
