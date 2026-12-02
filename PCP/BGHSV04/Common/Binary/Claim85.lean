import PCP.BGHSV04.Common.Binary.QuantitativeCompact
import PCP.BGHSV04.Claim85.InputRepair
import PCP.BGHSV04.LowDegree.FarAlternative

/-!
# Claim 8.5 input robustness for the common binary verifier

This file proves the input-farness case of the soundness analysis of the common two-index
verifier (the two-index verifier run on one random carrier with `5 * B` layers and `2 ^ B` nodes,
projected to each instance), in the form of Claim 8.5 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan,
*Robust PCPs of Proximity*. On a canonical line on which the local repair event of Claim 8.5
holds, the distance of the proximity view to the accepting views is bounded below by
`commonTwoIndexClaim85LineMin`, the minimum of the scaled input-mismatch density and the scaled
constant `1 / 2` (`commonTwoIndex_claim85_line_min_bound`). The file also defines the margins and
the averaged statement `commonTwoIndexClaim85WeightedProximityAvgStatement` that the aggregation
over random strings proves.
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

/-- Averaging an event of the low line over the algebraic-test randomness gives the probability
of the event over canonical lines. -/
theorem algebraicTestRandom_eventProb_lowLine_eq
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] {L H : ℕ} (hL : 0 < L) (pivot : Y → Fin 1)
    (event : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → Prop) :
    Probability.eventProb (fun r : AlgebraicTestRandom F Y L 0 H pivot => event r.lowLine) =
      Probability.eventProb event := by
  classical
  simpa [Probability.eventProb] using
    (algebraicTestRandom_avg_comp_lowLine hL pivot
      (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
        if event line then (1 : ℝ) else 0))

/-- The proximity view of the common verifier: the local word that the binary proof `z` presents
at the proximity-query slots of the line chosen by the projected random string `R`. -/
noncomputable def commonTwoIndexProximityWord
    {n B f answerBits : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    proximityQuerySlot direction pivot
        (projectAlgebraicTestRandom
          (h := Fintype.card (Fin (RouteDimension
            (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
          pivot (commonTwoIndexLayerPos X) R).lowLine
        (commonTwoIndexInputPoint basis hBf hB X) → Fin (2 ^ answerBits) := by
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
    fun q => commonTwoIndexDecodedFieldProof hbits z
      (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) q)
  let inputLocal : Fin n → Fin (2 ^ answerBits) := fun i =>
    word (Fin.castAdd (proofOracleLength F (5 * hX) 1) i)
  let proofLocal : Fin (proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) := fun j =>
    word (Fin.natAdd n j)
  let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F :=
    structuredHNodes basis hXf
  let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
    fun j => wrappedDeBruijnLayerSuccessor hlX j
  let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun _ x => x
  let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  exact fun q => combineProof inputLocal proofLocal
    (shortQueryPositionOfRandom hlX inputPoint direction pivot nodes nextLayer
      gamma₀ gamma₁ rX (Sum.inr q))

/-- The proximity view read from an input `input` and a field proof `proofLocal` at the
proximity-query slots of the short query list for the random string `r`. -/
noncomputable def proximityWordOfShortQuery
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {l H K answerBits : ℕ}
    (assignmentPoint : Fin K → (Fin 1 → F))
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hl : 0 < l)
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 H pivot)
    (input : Fin K → Fin (2 ^ answerBits))
    (proofLocal : Fin (proofOracleLength F l 1) → Fin (2 ^ answerBits)) :
    proximityQuerySlot (K := K) (n := 0) direction pivot r.lowLine assignmentPoint →
      Fin (2 ^ answerBits) :=
  fun q => combineProof input proofLocal
    (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer
      gamma₀ gamma₁ r (Sum.inr q))

/-- The weighted distance of the full short-query view is at least the weighted distance of its
proximity part: the proximity share times the distance of the proximity view to the accepting
proximity views. -/
theorem explicitShortQueryWeightedDistance_ge_proximityDistance
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Y] [Algebra (ZMod 2) F]
    {l H K f answerBits : ℕ}
    {assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (hl : 0 < l)
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 H pivot)
    (input : Fin K → Fin (2 ^ answerBits))
    (proofLocal : Fin (proofOracleLength F l 1) → Fin (2 ^ answerBits)) :
    letI : Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
      shortProximityQueryFintype direction pivot r.lowLine assignmentPoint hinj
    letI : DecidableEq (algebraicQuerySlot F l 0 H) := shortAlgebraicQueryDecidableEq
    letI : DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
      shortProximityQueryDecidableEq direction pivot r.lowLine assignmentPoint
    letI : Fintype (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
    letI : DecidableEq (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
    letI : Nonempty (algebraicQuerySlot F l 0 H) :=
      ⟨Sum.inl (Sum.inl (⟨0, hl⟩, 0))⟩
    letI : Nonempty (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
      ⟨Sum.inl 0⟩
    (Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) /
        (Fintype.card (algebraicQuerySlot F l 0 H ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
      distanceToCode
        {view : proximityQuerySlot direction pivot r.lowLine assignmentPoint →
            Fin (2 ^ answerBits) |
          structuredProximityAccepts basis hh4 assignmentPoint hbits degreeBound
            direction pivot r.lowLine view}
        (fun q => combineProof input proofLocal
          (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer
            gamma₀ gamma₁ r (Sum.inr q))) ≤
      explicitShortQueryWeightedDistance
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 assignmentPoint hinj hbits direction pivot
        edgeRule₀ edgeRule₁ hl nodes nextLayer gamma₀ gamma₁ r
        input proofLocal := by
  classical
  let : Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    shortProximityQueryFintype direction pivot r.lowLine assignmentPoint hinj
  let : DecidableEq (algebraicQuerySlot F l 0 H) := shortAlgebraicQueryDecidableEq
  let : DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    shortProximityQueryDecidableEq direction pivot r.lowLine assignmentPoint
  let : Fintype (algebraicQuerySlot F l 0 H ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  let : DecidableEq (algebraicQuerySlot F l 0 H ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  let : Nonempty (algebraicQuerySlot F l 0 H) :=
    ⟨Sum.inl (Sum.inl (⟨0, hl⟩, 0))⟩
  let : Nonempty (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    ⟨Sum.inl 0⟩
  let localWord : (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint) → Fin (2 ^ answerBits) :=
    fun q => combineProof input proofLocal
      (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer
        gamma₀ gamma₁ r q)
  have hnonneg : 0 ≤
      (Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) /
        (Fintype.card (algebraicQuerySlot F l 0 H ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
        distanceToCode
          {view : algebraicQuerySlot F l 0 H → Fin (2 ^ answerBits) |
            algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
              edgeRule₀ edgeRule₁ r view}
          (fun q => localWord (Sum.inl q)) := by
    exact mul_nonneg (by positivity) (distanceToCode_nonneg _ _)
  calc
    (Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) /
          (Fintype.card (algebraicQuerySlot F l 0 H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
        distanceToCode
          {view : proximityQuerySlot direction pivot r.lowLine assignmentPoint →
              Fin (2 ^ answerBits) |
            structuredProximityAccepts basis hh4 assignmentPoint hbits degreeBound
              direction pivot r.lowLine view}
          (fun q => localWord (Sum.inr q)) ≤
        (Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) /
          (Fintype.card (algebraicQuerySlot F l 0 H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode
            {view : algebraicQuerySlot F l 0 H → Fin (2 ^ answerBits) |
              algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
                edgeRule₀ edgeRule₁ r view}
            (fun q => localWord (Sum.inl q)) +
        (Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) /
          (Fintype.card (algebraicQuerySlot F l 0 H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode
            {view : proximityQuerySlot direction pivot r.lowLine assignmentPoint →
                Fin (2 ^ answerBits) |
              structuredProximityAccepts basis hh4 assignmentPoint hbits degreeBound
                direction pivot r.lowLine view}
            (fun q => localWord (Sum.inr q)) := le_add_of_nonneg_left hnonneg
    _ = explicitShortQueryWeightedDistance
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 assignmentPoint hinj hbits direction pivot
        edgeRule₀ edgeRule₁ hl nodes nextLayer gamma₀ gamma₁ r
        input proofLocal := by
      rfl

/-- If every canonical line has a nonzero direction coordinate at its pivot, then every direction
is nonzero. -/
theorem commonTwoIndex_direction_ne_zero_of_pivot
    {F : Type*} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y]
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0) :
    ∀ y : Y, direction y ≠ 0 := by
  intro y hy
  let line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot :=
    ⟨y, ⟨0, by simp⟩⟩
  have hline := hdir line
  simp [line, hy] at hline

/-- In dimension one, the pivot computed from nonzero directions is the given pivot. -/
theorem commonTwoIndex_nonzeroDirectionPivot_eq_pivot
    {F : Type*} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y]
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ y : Y, direction y ≠ 0) :
    nonzeroDirectionPivot (F := F) direction hdir = pivot := by
  funext y
  exact Subsingleton.elim _ _

/-- The local repair event of Claim 8.5 on the low line of `R`: every univariate polynomial of
degree at most `repairDegree` either equals the corrected restriction of `A`, and then the input
repair fraction on the line is at least `inputFarDelta - samplingDelta / 324`, or differs from it
and is at relative distance at least `1 / 2` from the proof line. -/
def commonTwoIndexClaim85RepairEvent
    {n B f repairDegree : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (A : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → MvPolynomial (Fin 1) F)
    (assignment : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → Fin 2 → Fin 2 →
        (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (samplingDelta inputFarDelta : ℝ) : Prop :=
    claim85LocalRepairEvent
    (fun _ t => bundledFieldOracle assignment constraint
      (canonicalLinePoint direction pivot R.lowLine t)
      (assignmentSlot ⟨0, commonTwoIndexLayerPos X⟩))
    (fun _ => canonicalLineRestriction R.lowLine.2.1
      (direction R.lowLine.1) (A ⟨0, commonTwoIndexLayerPos X⟩))
    (fun s => claim85InputRepairDistance
      (fun s => finiteFieldLineEventDensity
        (inputLocationEvent (commonTwoIndexInputPoint basis hBf hB X)) direction
        (s.1, s.2.1))
      (fun s => finiteFieldLineEventDensity
        (inputMismatchEvent (commonTwoIndexInputPoint basis hBf hB X) W
          (commonTwoIndexCorrectedInputWord basis hh4 X
            ((commonTwoIndexRouteDimension_le X hB).trans hBf) A)) direction
        (s.1, s.2.1)) s)
      repairDegree (inputFarDelta - samplingDelta / 324) R.lowLine

/-- The distance of the common verifier's proximity view (`commonTwoIndexProximityWord`) to the
set of proximity views accepted by `structuredProximityAccepts`. -/
noncomputable def commonTwoIndexProximityDistance
    {n B f answerBits degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) : ℝ := by
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXf : hX ≤ f := (commonTwoIndexRouteDimension_le X hB).trans hBf
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom (h := Fintype.card (Fin hX → ZMod 2)) pivot
      (commonTwoIndexLayerPos X) R
  letI : Fintype (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
    shortProximityQueryFintype direction pivot rX.lowLine inputPoint hinj
  letI : DecidableEq (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
    shortProximityQueryDecidableEq direction pivot rX.lowLine inputPoint
  exact distanceToCode
    {view : proximityQuerySlot direction pivot rX.lowLine inputPoint →
        Fin (2 ^ answerBits) |
      structuredProximityAccepts basis hh4 inputPoint hbits degreeBound
        direction pivot rX.lowLine view}
    (commonTwoIndexProximityWord basis hBf hB hbits direction pivot X z R)

/-- The Claim 8.5 lower bound for the proximity distance on the line of `R`: the minimum of
`|F| / q` times the density of the input mismatch on the line and `|F| / q` times `1 / 2`, where
`q` is the number of proximity-query slots. The mismatch compares the input carried by `z` with
the input encoded by `A`. -/
noncomputable def commonTwoIndexClaim85ProximityThreshold
    {n B f answerBits : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (A : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → MvPolynomial (Fin 1) F)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) : ℝ := by
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXf : hX ≤ f := (commonTwoIndexRouteDimension_le X hB).trans hBf
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom (h := Fintype.card (Fin hX → ZMod 2)) pivot
      (commonTwoIndexLayerPos X) R
  letI : Fintype (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
    shortProximityQueryFintype direction pivot rX.lowLine inputPoint hinj
  exact min
      ((Fintype.card F : ℝ) /
        (Fintype.card (proximityQuerySlot direction pivot rX.lowLine inputPoint) : ℝ) *
        finiteFieldLineEventDensity
          (inputMismatchEvent inputPoint
            (fun i => eccBoolToFinTwo (binaryExtractInput z i))
            (commonTwoIndexCorrectedInputWord basis hh4 X hXf A)) direction
          (rX.lowLine.1, rX.lowLine.2.1))
      ((Fintype.card F : ℝ) /
        (Fintype.card (proximityQuerySlot direction pivot rX.lowLine inputPoint) : ℝ) *
        (1 / 2 : ℝ))

/-- On a line where the Claim 8.5 repair event holds, the proximity distance is at least
`commonTwoIndexClaim85ProximityThreshold`, provided `z` carries the input `W` and encodes the
field proof `(assignment, constraint)`. -/
theorem commonTwoIndex_proximityDistance_ge_claim85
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
    (hrepair : commonTwoIndexClaim85RepairEvent (repairDegree := repairDegree)
      basis hh4 hBf hB X W A
      assignment constraint direction pivot R samplingDelta inputFarDelta) :
    commonTwoIndexClaim85ProximityThreshold basis hh4 hBf hB direction pivot X z A R ≤
      commonTwoIndexProximityDistance (degreeBound := degreeBound)
        basis hh4 hBf hB hbits direction pivot X z R := by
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
    commonTwoIndexCorrectedInputWord basis hh4 X
      ((commonTwoIndexRouteDimension_le X hB).trans hBf) A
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
  let : Fintype (proximityInputSlot direction pivot rX.lowLine inputPoint) := by
    letI : Finite (proximityInputSlot direction pivot rX.lowLine inputPoint) :=
      Finite.of_injective
        (proximityInputWitness (direction := direction) (pivot := pivot)
          (line := rX.lowLine) (assignmentPoint := inputPoint))
        (proximityInputWitness_injective hinj)
    exact Fintype.ofFinite _
  let proxWord : proximityQuerySlot direction pivot rX.lowLine inputPoint →
      Fin (2 ^ answerBits) :=
    proximityWordOfShortQuery (l := 5 * hX)
      (H := Fintype.card (Fin hX → ZMod 2)) (K := n)
      inputPoint direction pivot hlX (structuredHNodes basis hXf)
      (fun j => wrappedDeBruijnLayerSuccessor hlX j)
      (fun _ x => x)
      (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x)
      rX inputLocal proofLocal
  let actualField : F → F := fun t =>
    bundledFieldOracle assignment constraint
      (canonicalLinePoint direction pivot rX.lowLine t) (assignmentSlot ⟨0, hlX⟩)
  have hencodeLocal : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proofLocal (proofOraclePosition x s) := by
    intro x s
    simpa [proofLocal] using hencode x s
  have hdecode : ∀ t : F, fieldSymbolDecode (proxWord (Sum.inl t)) =
      some (actualField t) := by
    intro t
    have hread := shortQueryCanonicalReadback_proximity_of_unbundled
      hcard hlX inputPoint direction pivot (structuredHNodes basis hXf)
      (fun j => wrappedDeBruijnLayerSuccessor hlX j) (fun _ x => x)
      (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x)
      assignment constraint inputLocal proofLocal hencodeLocal rX (Sum.inl t)
    rw [show proxWord (Sum.inl t) =
      combineProof inputLocal proofLocal
        (shortQueryPositionOfRandom hlX inputPoint direction pivot
          (structuredHNodes basis hXf)
          (fun j => wrappedDeBruijnLayerSuccessor hlX j)
          (fun _ x => x)
          (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
            (by omega) j.1 x)
          rX (Sum.inr (Sum.inl t))) by rfl]
    rw [hread]
    exact fieldSymbolDecode_encode hcard _
  have hinputWord : ∀ i : proximityInputSlot direction pivot rX.lowLine inputPoint,
      proxWord (Sum.inr i) = inputLocal i.1 := by
    intro i
    have hread := shortQueryCanonicalReadback_proximity_of_unbundled
      hcard hlX inputPoint direction pivot (structuredHNodes basis hXf)
      (fun j => wrappedDeBruijnLayerSuccessor hlX j) (fun _ x => x)
      (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x)
      assignment constraint inputLocal proofLocal hencodeLocal rX (Sum.inr i)
    rw [show proxWord (Sum.inr i) =
      combineProof inputLocal proofLocal
        (shortQueryPositionOfRandom hlX inputPoint direction pivot
          (structuredHNodes basis hXf)
          (fun j => wrappedDeBruijnLayerSuccessor hlX j)
          (fun _ x => x)
          (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
            (by omega) j.1 x)
          rX (Sum.inr (Sum.inr i))) by rfl]
    exact hread
  have hword : ∀ i : proximityInputSlot direction pivot rX.lowLine inputPoint,
      inputLocal i.1 = binarySymbolEncode hbits (actual i.1) := by
    intro i
    change commonTwoIndexDecodedFieldProof hbits z
        (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
          (Fin.castAdd (proofOracleLength F (5 * hX) 1) i.1)) =
      binarySymbolEncode hbits (eccBoolToFinTwo (binaryExtractInput z i.1))
    rw [show
      Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
          (Fin.castAdd (proofOracleLength F (5 * hX) 1) i.1) =
        Fin.castAdd (proofOracleLength F (5 * B) 1) i.1 by
      apply Fin.ext
      rfl]
    simpa [inputLocal, actual] using
      (commonTwoIndexDecodedFieldProof_input_eq_binarySymbolEncode hbits z i.1)
  have hcorrected : ∀ i : proximityInputSlot direction pivot rX.lowLine inputPoint,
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
  have hactual : actual = W := by
    funext i
    exact hinputZ i
  have hrepair' : claim85LocalRepairEvent (fun _ => actualField) (fun _ => correctedPoly)
      (fun s => claim85InputRepairDistance
        (fun s => finiteFieldLineEventDensity
          (inputLocationEvent inputPoint) direction (s.1, s.2.1))
        (fun s => finiteFieldLineEventDensity
          (inputMismatchEvent inputPoint actual correctedWord) direction
          (s.1, s.2.1)) s)
      repairDegree (inputFarDelta - samplingDelta / 324) rX.lowLine := by
    rw [hactual]
    simpa [commonTwoIndexClaim85RepairEvent, actualField, correctedWord,
      correctedPoly, rX, projectAlgebraicTestRandom, inputPoint, hXf, hlX] using hrepair
  have hline := distanceToCode_ge_min_of_claim85LocalRepair_mismatchDensity
    basis hh4 inputPoint hbits direction pivot rX.lowLine (hdir R.lowLine) hinj hcard
    inputLocal proxWord actual correctedWord actualField correctedPoly
    (codeDegree := degreeBound) (repairDegree := repairDegree)
    (τ := inputFarDelta - samplingDelta / 324) hdegree
    (by
      rcases structuredProximityAccepts_nonempty basis hh4 inputPoint hbits degreeBound
        direction pivot rX.lowLine hcard with ⟨view, hview, _⟩
      exact ⟨view, hview⟩)
    hdecode hword hinputWord hcorrected hrepair'
  have hprox : proxWord =
      commonTwoIndexProximityWord basis hBf hB hbits direction pivot X z R := by
    funext q
    rfl
  simp only [commonTwoIndexClaim85ProximityThreshold, commonTwoIndexProximityDistance]
  rw [← hprox]
  simpa [proxWord] using hline

/-- The number of algebraic-test query slots of the instance `X`. -/
noncomputable def commonTwoIndexClaim85AlgebraicCard
    {n : ℕ} {F : Type} [Fintype F]
    (X : CircuitValueInput n) : ℕ :=
  Fintype.card (algebraicQuerySlot F
    (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 0
    (Fintype.card
      (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2)))

/-- The number of proximity-query slots on the line chosen by the projected random string `R`. -/
noncomputable def commonTwoIndexClaim85QueryCard
    {n B f : ℕ} {F : Type} {Y : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (direction : Y → (Fin 1 → F)) (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) : ℕ :=
  Nat.card (proximityQuerySlot direction pivot
    (projectAlgebraicTestRandom
      (h := Fintype.card
        (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
      pivot (commonTwoIndexLayerPos X) R).lowLine
    (commonTwoIndexInputPoint basis hBf hB X))

/-- A canonical line `s` is good for Claim 8.5 if the local repair event holds on it and the
input mismatch density on `s` is at least the global mismatch probability minus
`samplingDelta / 648` times the input-location probability. -/
noncomputable def commonTwoIndexClaim85GoodLine
    {n B f repairDegree : ℕ}
    {samplingDelta inputFarDelta : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (A : commonTwoIndexLayerIndex X → MvPolynomial (Fin 1) F)
    (assignment : commonTwoIndexLayerIndex X → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (s : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) : Prop :=
  claim85LocalRepairEvent
      (fun _ t => assignment ⟨0, commonTwoIndexLayerPos X⟩
        (s.2.1 + subfieldLineMap (K := F) (F := F) 1 (direction s.1) t))
      (fun s' => canonicalLineRestriction s'.2.1 (direction s'.1)
        (A ⟨0, commonTwoIndexLayerPos X⟩))
      (claim85InputRepairDistance
        (fun s => finiteFieldLineEventDensity
          (inputLocationEvent (commonTwoIndexInputPoint basis hBf hB X)) direction
          (s.1, s.2.1))
        (fun s => finiteFieldLineEventDensity
          (commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A) direction
          (s.1, s.2.1)))
      repairDegree (inputFarDelta - samplingDelta / 324) s ∧
    ¬ (finiteFieldLineEventDensity
        (commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A) direction
        (s.1, s.2.1) <
      Probability.eventProb (commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A) -
        samplingDelta / 648 * Probability.eventProb
          (inputLocationEvent (commonTwoIndexInputPoint basis hBf hB X)))

/-- A random string is good for Claim 8.5 if its low line is good
(`commonTwoIndexClaim85GoodLine`). -/
noncomputable def commonTwoIndexClaim85Good
    {n B f repairDegree : ℕ}
    {samplingDelta inputFarDelta : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (A : commonTwoIndexLayerIndex X → MvPolynomial (Fin 1) F)
    (assignment : commonTwoIndexLayerIndex X → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1) :
    AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → Prop :=
  fun R => commonTwoIndexClaim85GoodLine
    (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
    (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot R.lowLine

/-- The density of the input mismatch event on the line chosen by the projected random string. -/
noncomputable def commonTwoIndexClaim85Density
    {n B f : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hh4 : 4 ≤ f)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (A : commonTwoIndexLayerIndex X → MvPolynomial (Fin 1) F) :
    AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ :=
  fun R => finiteFieldLineEventDensity
    (commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A) direction
    ((projectAlgebraicTestRandom
      (h := Fintype.card
        (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
      pivot (commonTwoIndexLayerPos X) R).lowLine.1,
      (projectAlgebraicTestRandom
        (h := Fintype.card
          (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
        pivot (commonTwoIndexLayerPos X) R).lowLine.2.1)

/-- The margin `P = Pr[mismatch] - (samplingDelta / 648) · Pr[input location]` bounding the
mismatch density on a good line from below. -/
noncomputable def commonTwoIndexClaim85MarginP
    {n B f : ℕ} {samplingDelta : ℝ}
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hh4 : 4 ≤ f)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (A : commonTwoIndexLayerIndex X → MvPolynomial (Fin 1) F) : ℝ :=
  Probability.eventProb (commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A) -
    samplingDelta / 648 * Probability.eventProb (inputLocationEvent
      (commonTwoIndexInputPoint basis hBf hB X))

/-- The margin `M = (inputFarDelta - samplingDelta / 648) · Pr[input location]`. -/
noncomputable def commonTwoIndexClaim85MarginM
    {n B f : ℕ} {inputFarDelta samplingDelta : ℝ}
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (X : CircuitValueInput n) : ℝ :=
  (inputFarDelta - samplingDelta / 648) * Probability.eventProb
    (inputLocationEvent (commonTwoIndexInputPoint basis hBf hB X))

theorem commonTwoIndex_claim85_good_line_probability_of_pivot
    {n B f repairDegree : ℕ}
    {samplingDelta inputFarDelta : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (A : commonTwoIndexLayerIndex X → MvPolynomial (Fin 1) F)
    (assignment : commonTwoIndexLayerIndex X → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdirY : ∀ y : Y, direction y ≠ 0)
    (hrepair :
      1 - samplingDelta / 3 ≤
        Probability.eventProb (fun s =>
          commonTwoIndexClaim85GoodLine (samplingDelta := samplingDelta)
            (inputFarDelta := inputFarDelta) (repairDegree := repairDegree)
            basis hh4 hBf hB X W A assignment direction
            (nonzeroDirectionPivot (F := F) direction hdirY) s)) :
    1 - samplingDelta / 3 ≤
      Probability.eventProb (fun s =>
        commonTwoIndexClaim85GoodLine (samplingDelta := samplingDelta)
          (inputFarDelta := inputFarDelta) (repairDegree := repairDegree)
          basis hh4 hBf hB X W A assignment direction pivot s) := by
  have hcanon := commonTwoIndex_nonzeroDirectionPivot_eq_pivot direction pivot hdirY
  rw [hcanon] at hrepair
  exact hrepair

theorem commonTwoIndex_claim85_good_random_probability
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] {L H : ℕ} {samplingDelta : ℝ}
    (hL : 0 < L) (pivot : Y → Fin 1)
    (event : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → Prop)
    (hline : 1 - samplingDelta / 3 ≤ Probability.eventProb event) :
    1 - samplingDelta / 3 ≤
      Probability.eventProb (fun R : AlgebraicTestRandom F Y L 0 H pivot => event R.lowLine) := by
  rw [algebraicTestRandom_eventProb_lowLine_eq hL pivot event]
  exact hline

/-- The averaged Claim 8.5 bound for the common verifier: `|F| (1 - samplingDelta / 3)` times
the margin `M` is at most `(a + 2|F|)` times the average over random strings of the
proximity-share-weighted proximity distance, where `a` is the number of algebraic query slots.
This is a proposition; `commonTwoIndex_claim85_weightedProximity_avg_lower` proves it under the
hypotheses of Claim 8.5. -/
noncomputable def commonTwoIndexClaim85WeightedProximityAvgStatement
    {n B f answerBits degreeBound : ℕ}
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
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2) : Prop :=
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let inputEvent := inputLocationEvent inputPoint
  let algebraicCard := commonTwoIndexClaim85AlgebraicCard (F := F) X
  let queryCard : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℕ :=
    fun R => commonTwoIndexClaim85QueryCard (F := F) basis hBf hB direction pivot X R
  (Fintype.card F : ℝ) * (1 - samplingDelta / 3) *
      ((inputFarDelta - samplingDelta / 648) * Probability.eventProb inputEvent) ≤
    ((algebraicCard + 2 * Fintype.card F : ℕ) : ℝ) *
      Probability.avg (fun R =>
        (queryCard R : ℝ) /
          ((algebraicCard + queryCard R : ℕ) : ℝ) *
          commonTwoIndexProximityDistance
            (degreeBound := degreeBound) basis hh4 hBf hB hbits direction pivot X z R)

/-- The line minimum `min (|F| / q · ρ) (|F| / q · 1/2)`, where `q` is the number of
proximity-query slots and `ρ` the input mismatch density on the line of `R`. -/
noncomputable def commonTwoIndexClaim85LineMin
    {n B f : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (A : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → MvPolynomial (Fin 1) F)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) : ℝ :=
  let queryCard :=
    commonTwoIndexClaim85QueryCard (F := F) basis hBf hB direction pivot X
  let density :=
    commonTwoIndexClaim85Density basis hBf hB hh4 direction pivot X W A
  min
      ((Fintype.card F : ℝ) /
        (queryCard R : ℝ) * density R)
      ((Fintype.card F : ℝ) /
        (queryCard R : ℝ) *
        (1 / 2 : ℝ))

/-- When `z` carries the input `W`, the proximity threshold equals the line minimum. -/
theorem commonTwoIndex_claim85_threshold_eq_queryCard_min
    {n B f answerBits : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (A : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → MvPolynomial (Fin 1) F)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hinputZ : ∀ i, eccBoolToFinTwo (binaryExtractInput z i) = W i) :
    commonTwoIndexClaim85ProximityThreshold basis hh4 hBf hB direction pivot X z A R =
      commonTwoIndexClaim85LineMin basis hh4 hBf hB direction pivot X W A R := by
  classical
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let rX := projectAlgebraicTestRandom
    (h := Fintype.card (Fin hX → ZMod 2)) pivot
    (commonTwoIndexLayerPos X) R
  let : Fintype (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
    shortProximityQueryFintype direction pivot rX.lowLine inputPoint hinj
  let : DecidableEq (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
    shortProximityQueryDecidableEq direction pivot rX.lowLine inputPoint
  have hactual : (fun i => eccBoolToFinTwo (binaryExtractInput z i)) = W := by
    funext i
    exact hinputZ i
  dsimp [commonTwoIndexClaim85ProximityThreshold, commonTwoIndexClaim85LineMin]
  rw [hactual]
  have hcommon :
      commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A =
        inputMismatchEvent (commonTwoIndexInputPoint basis hBf hB X) W
          (commonTwoIndexCorrectedInputWord basis hh4 X
            ((commonTwoIndexRouteDimension_le X hB).trans hBf) A) := by
    rfl
  rw [← hcommon]
  simp only [commonTwoIndexClaim85QueryCard, commonTwoIndexClaim85Density, rX, inputPoint,
    Nat.card_eq_fintype_card]

/-- On a line where the repair event holds, the line minimum is at most the proximity
distance. -/
theorem commonTwoIndex_claim85_line_min_bound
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
      fieldSymbolEncode hcardField (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s))))
    (hdegree : degreeBound ≤ repairDegree)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hrepair : commonTwoIndexClaim85RepairEvent (repairDegree := repairDegree)
      basis hh4 hBf hB X W A assignment constraint direction pivot R
      samplingDelta inputFarDelta) :
    commonTwoIndexClaim85LineMin basis hh4 hBf hB direction pivot X W A R ≤
      commonTwoIndexProximityDistance (degreeBound := degreeBound)
        basis hh4 hBf hB hbits direction pivot X z R := by
  have hline := commonTwoIndex_proximityDistance_ge_claim85
    (degreeBound := degreeBound) (repairDegree := repairDegree)
    (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
    basis hh4 hBf hB hbits direction pivot hcardField X W z assignment constraint A R
    hinputZ hencode hdegree hdir hrepair
  have hthreshold := commonTwoIndex_claim85_threshold_eq_queryCard_min
    basis hh4 hBf hB direction pivot X W z A R hinputZ
  rw [hthreshold] at hline
  exact hline

/-- On a good line, the line minimum is at most the proximity distance. -/
theorem commonTwoIndex_claim85_line_min_bound_of_good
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
    (constraint : commonTwoIndexLayerIndex X → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (A : commonTwoIndexLayerIndex X → MvPolynomial (Fin 1) F)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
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
    (hR : commonTwoIndexClaim85GoodLine (samplingDelta := samplingDelta)
      (inputFarDelta := inputFarDelta) (repairDegree := repairDegree)
      basis hh4 hBf hB X W A assignment direction pivot R.lowLine) :
    commonTwoIndexClaim85LineMin basis hh4 hBf hB direction pivot X W A R ≤
      commonTwoIndexProximityDistance (degreeBound := degreeBound)
        basis hh4 hBf hB hbits direction pivot X z R := by
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let hpoint : ∀ (s : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) (t : F),
      canonicalLinePoint direction pivot s t =
        s.2.1 + subfieldLineMap (K := F) (F := F) 1 (direction s.1) t := by
    intro s t
    ext i
    simp [canonicalLinePoint, subfieldLineMap, Pi.smul_apply, Algebra.algebraMap_self]
  have hcommon :
      commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A =
        inputMismatchEvent (commonTwoIndexInputPoint basis hBf hB X) W
          (commonTwoIndexCorrectedInputWord basis hh4 X
            ((commonTwoIndexRouteDimension_le X hB).trans hBf) A) := by
    rfl
  have hrepair : commonTwoIndexClaim85RepairEvent (repairDegree := repairDegree)
      basis hh4 hBf hB X W A assignment constraint direction pivot R
      samplingDelta inputFarDelta := by
    change claim85LocalRepairEvent _ _ _ _ _ _
    have hR' := hR.1
    change claim85LocalRepairEvent _ _ _ _ _ _ at hR'
    rw [hcommon] at hR'
    simpa [claim85LocalRepairEvent, commonTwoIndexClaim85RepairEvent, inputPoint, hinj, hpoint,
      commonTwoIndexInputMismatchEvent] using hR'
  exact commonTwoIndex_claim85_line_min_bound
    (degreeBound := degreeBound) (repairDegree := repairDegree)
    (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
    basis hh4 hBf hB hbits direction pivot hcardField X W z assignment constraint A R
    hinputZ hencode hdegree hdir hrepair

/-- The number of proximity-query slots is positive and at most `2 |F|`. -/
theorem commonTwoIndex_claim85_queryCard_bounds
    {n B f : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    0 < commonTwoIndexClaim85QueryCard (F := F) basis hBf hB direction pivot X R ∧
      commonTwoIndexClaim85QueryCard (F := F) basis hBf hB direction pivot X R ≤
        2 * Fintype.card F := by
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hX := RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)
  let rX := projectAlgebraicTestRandom
    (h := Fintype.card (Fin hX → ZMod 2)) pivot
    (commonTwoIndexLayerPos X) R
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let : Finite (proximityInputSlot direction pivot rX.lowLine inputPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := rX.lowLine) (assignmentPoint := inputPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
    shortProximityQueryFintype direction pivot rX.lowLine inputPoint hinj
  let : Nonempty (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
    ⟨Sum.inl 0⟩
  have hinput := proximityInputSlot_card_le (direction := direction)
    (pivot := pivot) (line := rX.lowLine) (assignmentPoint := inputPoint) hinj
  have hinput' : Nat.card (proximityInputSlot direction pivot rX.lowLine inputPoint) ≤
      Fintype.card F := by
    simpa only [Nat.card_eq_fintype_card] using hinput
  have hF : Nat.card F = Fintype.card F := by simp
  have hsum : Nat.card (F ⊕ proximityInputSlot direction pivot rX.lowLine inputPoint) ≤
      2 * Fintype.card F := by
    rw [Nat.card_sum, hF]
    omega
  constructor
  · simpa [commonTwoIndexClaim85QueryCard, proximityQuerySlot, rX, inputPoint] using
      (Nat.card_pos : 0 < Nat.card (F ⊕ proximityInputSlot direction pivot rX.lowLine inputPoint))
  · simpa [commonTwoIndexClaim85QueryCard, proximityQuerySlot, rX, inputPoint] using hsum

/-- Elementary bounds on the Claim 8.5 margins: from `δ' · Pr[input] ≤ Pr[mismatch] ≤ Pr[input]
≤ 1/2`, `Pr[good] ≥ 1 - δ/3` and `0 < δ < δ' ≤ 1`, the margin
`M = (δ' - δ/648) · Pr[input]` is nonnegative, at most `P = Pr[mismatch] - δ/648 · Pr[input]`,
at most `1/2`, and `P ≤ Pr[good]`. -/
theorem claim85_margin_bounds
    {InputLine GoodLine : Type*} [Fintype InputLine] [Fintype GoodLine]
    {inputFarDelta samplingDelta : ℝ}
    {inputEvent mismatchEvent : InputLine → Prop} {good : GoodLine → Prop}
    (hglobal : inputFarDelta * Probability.eventProb inputEvent ≤
      Probability.eventProb mismatchEvent)
    (hinput_nonneg : 0 ≤ Probability.eventProb inputEvent)
    (hinput_half : Probability.eventProb inputEvent ≤ (1 / 2 : ℝ))
    (hmis_le : Probability.eventProb mismatchEvent ≤ Probability.eventProb inputEvent)
    (hgood : 1 - samplingDelta / 3 ≤ Probability.eventProb good)
    (hsamplingDelta : 0 < samplingDelta)
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1) :
    0 ≤ (inputFarDelta - samplingDelta / 648) * Probability.eventProb inputEvent ∧
      (inputFarDelta - samplingDelta / 648) * Probability.eventProb inputEvent ≤
        Probability.eventProb mismatchEvent - samplingDelta / 648 * Probability.eventProb inputEvent ∧
      (inputFarDelta - samplingDelta / 648) * Probability.eventProb inputEvent ≤ (1 / 2 : ℝ) ∧
      Probability.eventProb mismatchEvent - samplingDelta / 648 * Probability.eventProb inputEvent ≤
        Probability.eventProb good := by
  have hm : 0 ≤ (inputFarDelta - samplingDelta / 648) * Probability.eventProb inputEvent := by
    have hcoef : 0 ≤ inputFarDelta - samplingDelta / 648 := by
      nlinarith [hsamplingDelta, hinput_lt]
    exact mul_nonneg hcoef hinput_nonneg
  have hmp : (inputFarDelta - samplingDelta / 648) * Probability.eventProb inputEvent ≤
      Probability.eventProb mismatchEvent - samplingDelta / 648 * Probability.eventProb inputEvent := by
    linarith
  have hmhalf : (inputFarDelta - samplingDelta / 648) * Probability.eventProb inputEvent ≤
      (1 / 2 : ℝ) := by
    have hprod : inputFarDelta * Probability.eventProb inputEvent ≤
        Probability.eventProb inputEvent := by
      have h := mul_le_mul_of_nonneg_right hinput_le_one hinput_nonneg
      simpa using h
    nlinarith [hprod, hinput_half,
      mul_nonneg (le_of_lt hsamplingDelta) hinput_nonneg]
  have hp_good : Probability.eventProb mismatchEvent -
      samplingDelta / 648 * Probability.eventProb inputEvent ≤ Probability.eventProb good := by
    have hp_half : Probability.eventProb mismatchEvent -
      samplingDelta / 648 * Probability.eventProb inputEvent ≤ (1 / 2 : ℝ) := by
      nlinarith [hmis_le, hinput_half,
        mul_nonneg (le_of_lt hsamplingDelta) hinput_nonneg]
    have hdelta_lt_one : samplingDelta < 1 :=
      lt_of_lt_of_le hinput_lt hinput_le_one
    nlinarith
  exact ⟨hm, hmp, hmhalf, hp_good⟩

/-- On a good random string, the input mismatch density on its line is at least the margin `P`. -/
theorem commonTwoIndex_claim85_density_ge_marginP_of_good
    {n B f repairDegree : ℕ}
    {samplingDelta inputFarDelta : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (A : commonTwoIndexLayerIndex X → MvPolynomial (Fin 1) F)
    (assignment : commonTwoIndexLayerIndex X → (Fin 1 → F) → F)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hR : commonTwoIndexClaim85Good
      (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (repairDegree := repairDegree) basis hh4 hBf hB X W A assignment direction pivot R) :
    commonTwoIndexClaim85MarginP (samplingDelta := samplingDelta)
        basis hBf hB hh4 X W A ≤
      commonTwoIndexClaim85Density basis hBf hB hh4 direction pivot X W A R := by
  let hX := RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)
  have hbad' := le_of_not_gt hR.2
  have hbad : commonTwoIndexClaim85MarginP (samplingDelta := samplingDelta)
      basis hBf hB hh4 X W A ≤
      finiteFieldLineEventDensity
        (commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A) direction
        (R.lowLine.fst, ↑R.lowLine.snd) := by
    change Probability.eventProb (commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A) -
        samplingDelta / 648 * Probability.eventProb
          (inputLocationEvent (commonTwoIndexInputPoint basis hBf hB X)) ≤
      finiteFieldLineEventDensity
        (commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A) direction
        (R.lowLine.fst, ↑R.lowLine.snd)
    linarith
  have hprojectLine :
      (projectAlgebraicTestRandom (h := Fintype.card (Fin hX → ZMod 2)) pivot
        (commonTwoIndexLayerPos X) R).lowLine = R.lowLine := by
    rfl
  change commonTwoIndexClaim85MarginP (samplingDelta := samplingDelta)
      basis hBf hB hh4 X W A ≤
    finiteFieldLineEventDensity
      (commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A) direction
      ((projectAlgebraicTestRandom (h := Fintype.card (Fin hX → ZMod 2)) pivot
        (commonTwoIndexLayerPos X) R).lowLine.fst,
        ↑(projectAlgebraicTestRandom (h := Fintype.card (Fin hX → ZMod 2)) pivot
          (commonTwoIndexLayerPos X) R).lowLine.snd)
  rw [hprojectLine]
  exact hbad

theorem algebraicTestRandom_zero_nonempty
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l H : ℕ} (pivot : Y → Fin 1) (hl : 0 < l) [Nonempty Y] :
    Nonempty (AlgebraicTestRandom F Y l 0 H pivot) := by
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨fun _ => 0, by simp⟩⟩⟩
  let i₀ : Fin l := ⟨0, hl⟩
  let zeroSample : zeroPropagationRandom F l 1 :=
    ⟨0, ⟨i₀, ⟨0, ⟨(fun _ => 0), by simp⟩⟩⟩⟩
  let line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot :=
    Classical.choice (inferInstance :
      Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot))
  let emptyPartition : partitionRandom F 0 := fun x => Fin.elim0 x
  exact ⟨{
    lowLine := line
    edgeFiber := emptyPartition
    zeroLine := zeroSample
    identityFiber := emptyPartition }⟩

end
end
end PCP.BGHSV04
