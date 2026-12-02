import PCP.BGHSV04.Common.CaseSplit
import PCP.BGHSV04.Common.Edge.Polynomial
import PCP.BGHSV04.Common.Edge.Pointwise
import PCP.BGHSV04.Common.Edge.FieldAverage

/-!
# Lemma 8.8, edge alternative: the weighted distance bound

This file proves the lower bound on the expected weighted local distance for the edge
alternative of Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of
Proximity*, for the common two-index verifier
(`commonTwoIndex_edgeAlternative_weightedDistance_lower`). The Claim 8.3 field-distance bound
(`commonTwoIndex_edgeAlternative_fieldDistance_lower`) is moved to the full randomness through
the edge fibre and combined with the pointwise comparison of field and weighted distances
(`commonTwoIndex_edge_pointwise_weightedDistance_lower`).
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

set_option maxHeartbeats 15000000 in
/-- Edge alternative of Lemma 8.8: if the tables encoded in the proof are close to low-degree `A`
and `P` and `(P i 0 0, P i 0 1)` differs from the edge target for some layer `i`
(`commonTwoIndexEdgeAlternative`), then
`|edge slots| · (1 / 5h) · (1 - 41ε) / 5 ≤ (query slot count) · E_R[weighted local distance]`,
where `5h` is the number of layers. -/
theorem commonTwoIndex_edgeAlternative_weightedDistance_lower
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {ε : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    [Algebra (ZMod 2) F]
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
    (proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits))
    (assignment : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → Fin 2 → Fin 2 →
        (Fin 1 → F) → F)
    (A : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → MvPolynomial (Fin 1) F)
    (P : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → Fin (1 + 1) → Fin 2 →
        MvPolynomial (Fin 1) F)
    (hdegreeA : ∀ i, (A i).totalDegree ≤ assignmentDegree)
    (hdegreeP : ∀ i j b, (P i j b).totalDegree ≤ constraintDegree)
    (hedge : commonTwoIndexEdgeAlternative ε
      (commonTwoIndexLayerPos X) assignment constraint A P
      (commonTwoIndexEdgeTarget basis hh4 X
        ((commonTwoIndexRouteDimension_le X hB).trans hBf)
        hGateCardCommon (commonTwoIndexLayerPos X) A))
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤ degreeBound)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max
                (Fintype.card (Fin (RouteDimension
                    (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤
        degreeBound)
    (hroot : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proof (Fin.castLE
          (inputPadded_proofOracleLength_le_common X
            (commonTwoIndexRouteDimension_le X hB))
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
        (fun j => wrappedDeBruijnLayerSuccessor hlX j)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
          (by omega) j.1 x)
        (projectAlgebraicTestRandom pivot hlX R)
        inputLocal proofLocal
    (Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) *
        (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5) ≤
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
  let weightedDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    explicitShortQueryWeightedDistance
      (H := Fintype.card (Fin hX → ZMod 2))
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 inputPoint hinj hbits direction pivot
      edgeRule₀ edgeRule₁ hlX nodes nextLayer gamma₀ gamma₁
      (projectAlgebraicTestRandom pivot hlX R)
      inputLocal proofLocal
  let fieldDistance : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot → ℝ := fun r =>
    distanceToCode
      {view : edgeQuerySlot F (5 * hX) → F |
        algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
      (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r (Sum.inr (Sum.inl q)))
  let bigDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    fieldDistance (projectAlgebraicTestRandom (h := Fintype.card (Fin hX → ZMod 2))
      pivot hlX R)
  let edgeDist : (Fin (5 * hX) × (Fin 1 → F)) → ℝ := fun z =>
    edgeConsistencyDistance edgeRule₀ edgeRule₁
      (fun x : Fin (5 * hX) × (Fin 1 → F) =>
        bundledFieldOracle assignment constraint x.2
          (constraintSlot x.1 (0 : Fin (1 + 1)) 0))
      (fun x : Fin (5 * hX) × (Fin 1 → F) =>
        bundledFieldOracle assignment constraint x.2
          (constraintSlot x.1 (0 : Fin (1 + 1)) 1))
      (fun x : Fin (5 * hX) × (Fin 1 → F) =>
        bundledFieldOracle assignment constraint x.2 (assignmentSlot x.1))
      (fun x : Fin (5 * hX) × (Fin 1 → F) =>
        bundledFieldOracle assignment constraint (gamma₀ x.1 x.2)
          (assignmentSlot (nextLayer x.1)))
      (fun x : Fin (5 * hX) × (Fin 1 → F) =>
        bundledFieldOracle assignment constraint (gamma₁ x.1 x.2)
          (assignmentSlot (nextLayer x.1))) z
  let g : partitionRandom F 0 → ℝ := fun edge =>
    Probability.avg (fun a : Fin (5 * hX) × F =>
      edgeDist (a.1, lastCoordinateFiberPoint edge a.2))
  let : Nonempty (edgeQuerySlot F (5 * hX)) := ⟨(⟨0, hlX⟩, 0, 0)⟩
  have hlocalFixed (r : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot) : fieldDistance r = g r.edgeFiber := by
    simpa [fieldDistance, g, edgeDist] using
      (algebraicTestFieldView_edgeDistance_eq_avg assignment constraint direction pivot nodes
        nextLayer gamma₀ gamma₁ edgeRule₀ edgeRule₁ r)
  have hbigFixed (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
      bigDistance R = g R.edgeFiber := by
    simpa [bigDistance, fieldDistance, g, edgeDist, projectAlgebraicTestRandom] using
      (algebraicTestFieldView_edgeDistance_eq_avg assignment constraint direction pivot nodes
        nextLayer gamma₀ gamma₁ edgeRule₀ edgeRule₁
        (projectAlgebraicTestRandom (h := Fintype.card (Fin hX → ZMod 2)) pivot hlX R))
  have hcomp : ∀ {L H : ℕ}, 0 < L →
      Probability.avg (fun r : AlgebraicTestRandom F Y L 0 H pivot => g r.edgeFiber) = Probability.avg g := by
    intro L H hL
    exact algebraicTestRandom_edgeFiber_avg_eq pivot hL g
  have hfield := commonTwoIndex_edgeAlternative_fieldDistance_lower
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon direction pivot X
    assignment constraint A P hdegreeA hdegreeP hedge hresDegree₀ hresDegree₁ hroot
  have hfield' : (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5) ≤
      Probability.avg fieldDistance := by
    simpa [fieldDistance, D, hX, hXf, hlX, edgeRule₀, edgeRule₁, nodes, nextLayer,
      gamma₀, gamma₁, commonTwoIndexEdgeRule₁] using hfield
  have hlocalAvg : Probability.avg fieldDistance = Probability.avg g := by
    calc
      _ = Probability.avg (fun r : AlgebraicTestRandom F Y (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2)) pivot => g r.edgeFiber) := by
        apply congrArg Probability.avg
        funext r
        exact hlocalFixed r
      _ = Probability.avg g := hcomp hlX
  have hbigAvg : Probability.avg bigDistance = Probability.avg g := by
    calc
      _ = Probability.avg (fun R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot =>
          g R.edgeFiber) := by
        apply congrArg Probability.avg
        funext R
        exact hbigFixed R
      _ = Probability.avg g := hcomp (L := 5 * B) (H := 2 ^ B) (by omega)
  have htransport : Probability.avg fieldDistance = Probability.avg bigDistance :=
    hlocalAvg.trans hbigAvg.symm
  have hpoint : ∀ R, (Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) *
      bigDistance R ≤
        ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
            (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
          weightedDistance R := by
    intro R
    simpa [bigDistance, fieldDistance, weightedDistance, nodes, nextLayer, gamma₀, gamma₁,
      edgeRule₀, edgeRule₁] using
      (commonTwoIndex_edge_pointwise_weightedDistance_lower
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        hcard X proof assignment constraint hencode R)
  have havg := Probability.avg_le_avg hpoint
  calc
    (Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) *
        (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5) ≤
        (Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) * Probability.avg fieldDistance := by
      calc
        _ = (Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) *
            ((1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hfield'
          (Nat.cast_nonneg (Fintype.card (edgeQuerySlot F (5 * hX))))
    _ = (Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) * Probability.avg bigDistance := by
      rw [htransport]
    _ = Probability.avg (fun R => (Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) *
        bigDistance R) := by rw [Probability.avg_mul_left]
    _ ≤ Probability.avg (fun R =>
        ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
            (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
          weightedDistance R) := havg
    _ = _ := by rw [Probability.avg_mul_left]

end

end
end PCP.BGHSV04
