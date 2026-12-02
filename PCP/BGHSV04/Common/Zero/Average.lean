import PCP.BGHSV04.Common.CaseSplit
import PCP.BGHSV04.Common.WeightedFullWord
import PCP.BGHSV04.Robustness.TailDistance
import PCP.BGHSV04.Common.LayerAverage
import PCP.BGHSV04.Common.Zero.FieldTransport
import PCP.BGHSV04.Common.Zero.BinaryTransfer
import PCP.BGHSV04.Common.Zero.Pointwise

/-!
# Averaged zero-propagation alternative for the common two-index verifier

This file averages the zero-propagation case (Claim 8.4) of the proof of Lemma 8.8 of
Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan (*Robust PCPs of Proximity*) over the random line of
the common two-index verifier. In the zero alternative, the expected zero-propagation distance of
the projected algebraic view is at least `κ · (1/|Fin (5h) × Fin 2|) · (|Fin 2 × F| / |Z|) ·
(1 - 19ε)/2`, where `κ = ⌊5B/5h⌋ · 5h / 5B` is the loss from the layer projection and `Z` is the
zero-propagation query index (`commonTwoIndex_zeroAlternative_zeroDistance_avg_lower`). Transferring
to binary symbols gives the corresponding bound on the expected weighted distance of the explicit
short-query verifier (`commonTwoIndex_zeroAlternative_weightedDistance_lower_refactored`). The node
answers are kept explicit throughout.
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
/-- In the zero alternative, with `constraintDegree / |F| ≤ ε`, the expected zero-propagation
distance of the projected algebraic view is at least
`κ · (1 / |Fin (5h) × Fin 2|) · (|Fin 2 × F| / |Z|) · (1 - 19ε)/2`, with `κ = ⌊5B/5h⌋ · 5h / 5B`
and `Z` the zero-propagation query index. -/
theorem commonTwoIndex_zeroAlternative_zeroDistance_avg_lower
    {n B f constraintDegree : ℕ}
    {ε : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (assignment : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → Fin 2 → Fin 2 →
        (Fin 1 → F) → F)
    (P : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → Fin (1 + 1) → Fin 2 →
        MvPolynomial (Fin 1) F)
    (hdegree : ∀ i j b, (P i j b).totalDegree ≤ constraintDegree)
    (hzero : commonTwoIndexZeroAlternative basis
      (commonTwoIndexRouteDimension_le X hB |>.trans hBf) ε constraint P)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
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
    let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) := fun _ x => x
    let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
      fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
    let zeroDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      distanceToCode
        {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
          algebraicZeroPropagationAccepts constraintDegree nodes view}
        (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inr (Sum.inl q))))
    (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ)) *
        (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
        ((Fintype.card (Fin 2 × F) : ℝ) /
          (Fintype.card (zeroPropagationQueryIndex F
            (Fintype.card (Fin hX → ZMod 2))) : ℝ)) * ((1 - 19 * ε) / 2) ≤
      Probability.avg zeroDistance := by
  classical
  dsimp
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F := structuredHNodes basis hXf
  let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
    fun j => wrappedDeBruijnLayerSuccessor hlX j
  let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) := fun _ x => x
  let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
  let zeroDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
        algebraicZeroPropagationAccepts constraintDegree nodes view}
      (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ (projectAlgebraicTestRandom pivot hlX R)
        (Sum.inr (Sum.inr (Sum.inl q))))
  rcases hzero with ⟨i, j, b, hcurr, hprev, hfail⟩
  have hj : j = (0 : Fin 1) := Fin.eq_zero j
  subst j
  have hnonidentity : ∃ t : F,
      (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
        (P i (1 : Fin (1 + 1)) b)).eval t ≠
      (zeroPropagationInterpolant
        (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
          (P i (0 : Fin (1 + 1)) b)) nodes).eval t := by
    by_contra hnone
    push Not at hnone
    apply hfail
    intro x
    have hx : x = (fun _ : Fin 1 => x 0) := by
      funext k
      fin_cases k
      rfl
    rw [hx]
    have heq := hnone (x 0)
    rw [canonicalLineRestriction_eval] at heq
    have heval := eval_zeroPropagationInterpolant
      (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
        (P i (0 : Fin (1 + 1)) b)) nodes (x 0)
    rw [heval] at heq
    have hnode : ∀ k : Fin (Fintype.card (Fin hX → ZMod 2)),
        (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
          (P i (0 : Fin (1 + 1)) b)).eval (nodes k) =
          MvPolynomial.eval (fun _ : Fin 1 => nodes k) (P i (0 : Fin (1 + 1)) b) := by
      intro k
      rw [canonicalLineRestriction_eval]
      simp
    have hsum :
        (∑ k : Fin (Fintype.card (Fin hX → ZMod 2)),
          (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
            (P i (0 : Fin (1 + 1)) b)).eval (nodes k) * (x 0) ^ (k : ℕ)) =
        ∑ k : Fin (Fintype.card (Fin hX → ZMod 2)),
          (MvPolynomial.eval (fun _ : Fin 1 => nodes k) (P i (0 : Fin (1 + 1)) b)) *
            (x 0) ^ (k : ℕ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hnode k]
    have hupdate : ∀ k : Fin (Fintype.card (Fin hX → ZMod 2)),
        (fun _ : Fin 1 => nodes k) = Function.update (fun _ : Fin 1 => x 0) 0 (nodes k) := by
      intro k
      funext z
      fin_cases z
      simp [Function.update]
    rw [hsum] at heq
    simpa [hupdate, zeroPropagationEquation] using heq
  have hzeroField := algebraicTestFieldView_zeroPropagationDistance_avg_ge_claim84_at_correctedConstraint
    (l := 5 * hX) (h := Fintype.card (Fin hX → ZMod 2))
    hlX assignment constraint direction pivot nodes nextLayer gamma₀ gamma₁ i b P
    (fun j b => hdegree i j b)
    (by simpa using hprev)
    (by simpa using hcurr)
    hnonidentity hroot
  let zeroFieldDistance : zeroPropagationRandom F (5 * hX) 1 → ℝ := fun z =>
    distanceToCode
      {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
        algebraicZeroPropagationAccepts constraintDegree nodes view}
      (zeroPropagationFieldViewOfRandom assignment constraint nodes z)
  let fieldDistance : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot → ℝ := fun r =>
    distanceToCode
      {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
        algebraicZeroPropagationAccepts constraintDegree nodes view}
      (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inl q))))
  have hzeroField' :
      (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
          ((Fintype.card (Fin 2 × F) : ℝ) /
            (Fintype.card (zeroPropagationQueryIndex F
              (Fintype.card (Fin hX → ZMod 2))) : ℝ)) * ((1 - 19 * ε) / 2) ≤
        Probability.avg fieldDistance := by
    simpa [fieldDistance] using hzeroField
  have hBpos : 0 < 5 * B := by
    exact lt_of_lt_of_le hlX (Nat.mul_le_mul_left 5 hXle)
  have htransport := algebraicTestFieldView_zeroPropagationDistance_avg_projected_ge
    (l := 5 * hX) (L := 5 * B)
    (h := Fintype.card (Fin hX → ZMod 2)) (H := 2 ^ B)
    hlX (Nat.mul_le_mul_left 5 hXle) assignment constraint direction pivot nodes nextLayer
    gamma₀ gamma₁
    {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
      algebraicZeroPropagationAccepts constraintDegree nodes view}
  have htheta : (0 : ℝ) ≤
      ((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ) := by
    positivity
  have hcore :
      (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ)) *
          ((1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
            ((Fintype.card (Fin 2 × F) : ℝ) /
              (Fintype.card (zeroPropagationQueryIndex F
                (Fintype.card (Fin hX → ZMod 2))) : ℝ)) * ((1 - 19 * ε) / 2)) ≤
        Probability.avg zeroDistance := by
    calc
      _ ≤ (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ)) *
          Probability.avg fieldDistance :=
        mul_le_mul_of_nonneg_left hzeroField' htheta
      _ ≤ Probability.avg zeroDistance := by
        simpa [fieldDistance, zeroDistance] using htransport
  have hcardZeroPos : (0 : ℝ) < Fintype.card (zeroPropagationQueryIndex F
      (Fintype.card (Fin hX → ZMod 2))) := by
    exact_mod_cast (Fintype.card_pos : 0 <
      Fintype.card (zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2))))
  have hcardPairPos : (0 : ℝ) < Fintype.card (Fin (5 * hX) × Fin 2) := by
    let : Nonempty (Fin (5 * hX) × Fin 2) := ⟨(⟨0, hlX⟩, 0)⟩
    exact_mod_cast Fintype.card_pos
  have hcardBPos : (0 : ℝ) < 5 * B := by exact_mod_cast hBpos
  calc
    _ = (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ)) *
        ((1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
          ((Fintype.card (Fin 2 × F) : ℝ) /
            (Fintype.card (zeroPropagationQueryIndex F
              (Fintype.card (Fin hX → ZMod 2))) : ℝ)) * ((1 - 19 * ε) / 2)) := by
      ring
    _ ≤ _ := hcore

set_option maxHeartbeats 12000000 in
/-- In the zero alternative, with `constraintDegree / |F| ≤ ε`, if `proof` encodes the bundled
field oracle of `assignment` and `constraint`, then
`κ · (1 / |Fin (5h) × Fin 2|) · |Fin 2 × F| · (1 - 19ε)/2 ≤ (|A| + 2|F|) · E_R[weightedDistance R]`,
with `κ = ⌊5B/5h⌋ · 5h / 5B`. -/
theorem commonTwoIndex_zeroAlternative_weightedDistance_lower_refactored
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {ε : ℝ}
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
    (P : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → Fin (1 + 1) → Fin 2 →
        MvPolynomial (Fin 1) F)
    (hdegree : ∀ i j b, (P i j b).totalDegree ≤ constraintDegree)
    (hzero : commonTwoIndexZeroAlternative basis
      (commonTwoIndexRouteDimension_le X hB |>.trans hBf) ε constraint P)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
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
    let weightedDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      explicitShortQueryWeightedDistance
        (H := Fintype.card (Fin hX → ZMod 2))
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 inputPoint hinj hbits direction pivot
        edgeRule₀ edgeRule₁ hlX (structuredHNodes basis hXf)
        (fun j => wrappedDeBruijnLayerSuccessor hlX j) (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x)
        (projectAlgebraicTestRandom pivot hlX R)
        inputLocal proofLocal
    (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ)) *
        (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
        (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2) ≤
      ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
        Probability.avg weightedDistance := by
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
  rcases hzero with ⟨i, j, b, hcurr, hprev, hfail⟩
  have hj : j = (0 : Fin 1) := Fin.eq_zero j
  subst j
  have hnonidentity : ∃ t : F,
      (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
        (P i (1 : Fin (1 + 1)) b)).eval t ≠
      (zeroPropagationInterpolant
        (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
          (P i (0 : Fin (1 + 1)) b)) nodes).eval t := by
    by_contra hnone
    push Not at hnone
    apply hfail
    intro x
    have hx : x = (fun _ : Fin 1 => x 0) := by
      funext k
      fin_cases k
      rfl
    rw [hx]
    have heq := hnone (x 0)
    rw [canonicalLineRestriction_eval] at heq
    have heval := eval_zeroPropagationInterpolant
      (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
        (P i (0 : Fin (1 + 1)) b)) nodes (x 0)
    rw [heval] at heq
    have hnode : ∀ k : Fin (Fintype.card (Fin hX → ZMod 2)),
        (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
          (P i (0 : Fin (1 + 1)) b)).eval (nodes k) =
          MvPolynomial.eval (fun _ : Fin 1 => nodes k) (P i (0 : Fin (1 + 1)) b) := by
      intro k
      rw [canonicalLineRestriction_eval]
      simp
    have hsum :
        (∑ k : Fin (Fintype.card (Fin hX → ZMod 2)),
          (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
            (P i (0 : Fin (1 + 1)) b)).eval (nodes k) * (x 0) ^ (k : ℕ)) =
        ∑ k : Fin (Fintype.card (Fin hX → ZMod 2)),
          (MvPolynomial.eval (fun _ : Fin 1 => nodes k) (P i (0 : Fin (1 + 1)) b)) *
            (x 0) ^ (k : ℕ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hnode k]
    have hupdate : ∀ k : Fin (Fintype.card (Fin hX → ZMod 2)),
        (fun _ : Fin 1 => nodes k) = Function.update (fun _ : Fin 1 => x 0) 0 (nodes k) := by
      intro k
      funext z
      fin_cases z
      simp [Function.update]
    rw [hsum] at heq
    simpa [hupdate, zeroPropagationEquation] using heq
  let zeroDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
        algebraicZeroPropagationAccepts constraintDegree nodes view}
      (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ (projectAlgebraicTestRandom pivot hlX R)
        (Sum.inr (Sum.inr (Sum.inl q))))
  have hpoint : ∀ R, (Fintype.card (zeroPropagationQueryIndex F
      (Fintype.card (Fin hX → ZMod 2))) : ℝ) * zeroDistance R ≤
      ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
        explicitShortQueryWeightedDistance
          (H := Fintype.card (Fin hX → ZMod 2))
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 inputPoint hinj hbits direction pivot
          edgeRule₀ edgeRule₁ hlX nodes nextLayer gamma₀ gamma₁
          (projectAlgebraicTestRandom pivot hlX R) inputLocal proofLocal := by
    simpa [zeroDistance] using
      (commonTwoIndex_zeroAlternative_pointwise_weightedDistance_lower
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard X proof
        assignment constraint hencode)
  have hzeroField := algebraicTestFieldView_zeroPropagationDistance_avg_ge_claim84_at_correctedConstraint
    (l := 5 * hX) (h := Fintype.card (Fin hX → ZMod 2))
    hlX assignment constraint direction pivot nodes nextLayer gamma₀ gamma₁ i b P
    (fun j b => hdegree i j b)
    (by simpa using hprev)
    (by simpa using hcurr)
    hnonidentity hroot
  let zeroFieldDistance : zeroPropagationRandom F (5 * hX) 1 → ℝ := fun z =>
    distanceToCode
      {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
        algebraicZeroPropagationAccepts constraintDegree nodes view}
      (zeroPropagationFieldViewOfRandom assignment constraint nodes z)
  let fieldDistance : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot → ℝ := fun r =>
    distanceToCode
      {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
        algebraicZeroPropagationAccepts constraintDegree nodes view}
      (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inl q))))
  have hzeroField' :
      (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
          ((Fintype.card (Fin 2 × F) : ℝ) /
            (Fintype.card (zeroPropagationQueryIndex F
              (Fintype.card (Fin hX → ZMod 2))) : ℝ)) * ((1 - 19 * ε) / 2) ≤
        Probability.avg fieldDistance := by
    simpa [fieldDistance] using hzeroField
  have hBpos : 0 < 5 * B := by
    exact lt_of_lt_of_le hlX (Nat.mul_le_mul_left 5 hXle)
  have htransport := algebraicTestFieldView_zeroPropagationDistance_avg_projected_ge
    (l := 5 * hX) (L := 5 * B)
    (h := Fintype.card (Fin hX → ZMod 2)) (H := 2 ^ B)
    hlX (Nat.mul_le_mul_left 5 hXle) assignment constraint direction pivot nodes nextLayer
    gamma₀ gamma₁
    {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
      algebraicZeroPropagationAccepts constraintDegree nodes view}
  have htheta : (0 : ℝ) ≤
      ((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ) := by
    positivity
  have hcore :
      (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ)) *
          ((1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
            ((Fintype.card (Fin 2 × F) : ℝ) /
              (Fintype.card (zeroPropagationQueryIndex F
                (Fintype.card (Fin hX → ZMod 2))) : ℝ)) * ((1 - 19 * ε) / 2)) ≤
        Probability.avg zeroDistance := by
    calc
      _ ≤ (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ)) *
          Probability.avg fieldDistance :=
        mul_le_mul_of_nonneg_left hzeroField' htheta
      _ ≤ Probability.avg zeroDistance := by
        simpa [fieldDistance, zeroDistance] using htransport
  have hcardZeroPos : (0 : ℝ) < Fintype.card (zeroPropagationQueryIndex F
      (Fintype.card (Fin hX → ZMod 2))) := by
    exact_mod_cast (Fintype.card_pos : 0 <
      Fintype.card (zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2))))
  have havg := Probability.avg_le_avg hpoint
  calc
    _ = (Fintype.card (zeroPropagationQueryIndex F
        (Fintype.card (Fin hX → ZMod 2))) : ℝ) *
        (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ)) *
          ((1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
            ((Fintype.card (Fin 2 × F) : ℝ) /
              (Fintype.card (zeroPropagationQueryIndex F
                (Fintype.card (Fin hX → ZMod 2))) : ℝ)) * ((1 - 19 * ε) / 2)) := by
      dsimp only [hX, D]
      field_simp [ne_of_gt hcardZeroPos,
        ne_of_gt (show (0 : ℝ) < Fintype.card (Fin (5 * hX) × Fin 2) by
          let : Nonempty (Fin (5 * hX) × Fin 2) :=
            ⟨(⟨0, hlX⟩, 0)⟩
          exact_mod_cast Fintype.card_pos),
        ne_of_gt (show (0 : ℝ) < 5 * B by exact_mod_cast hBpos)]
    _ ≤ (Fintype.card (zeroPropagationQueryIndex F
        (Fintype.card (Fin hX → ZMod 2))) : ℝ) * Probability.avg zeroDistance := by
      simpa [mul_assoc] using
        (mul_le_mul_of_nonneg_left hcore (le_of_lt hcardZeroPos))
    _ = Probability.avg (fun R =>
        (Fintype.card (zeroPropagationQueryIndex F
          (Fintype.card (Fin hX → ZMod 2))) : ℝ) * zeroDistance R) := by
      rw [Probability.avg_mul_left]
    _ ≤ Probability.avg (fun R =>
        ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
            (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
          explicitShortQueryWeightedDistance
            (H := Fintype.card (Fin hX → ZMod 2))
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 inputPoint hinj hbits direction pivot
            edgeRule₀ edgeRule₁ hlX nodes nextLayer gamma₀ gamma₁
            (projectAlgebraicTestRandom pivot hlX R) inputLocal proofLocal) := havg
    _ = _ := by rw [Probability.avg_mul_left]

end

end
end PCP.BGHSV04
