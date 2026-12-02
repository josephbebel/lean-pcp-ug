import PCP.BGHSV04.Common.CaseSplit
import PCP.BGHSV04.Common.Identity.Average
import PCP.BGHSV04.Common.Zero.Average
import PCP.BGHSV04.Common.Edge.Average

/-!
# Quantitative case split of Lemma 8.8 for the common two-index verifier

This file states the case split in the proof of Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–
Vadhan (*Robust PCPs of Proximity*) with each qualitative alternative replaced by the robust
distance bound it yields (`commonTwoIndex_binaryProof_invalid_or_quantitative`): an invalid proof
symbol, the low-degree test, the identity test, the zero-propagation test, the edge test, or input
farness. The decoded tables and the fact that the proof encodes them remain in the conclusion. The
edge alternative keeps the factor `1 / (5h)` of a single selected layer from Claim 8.3 rather than
an estimate over all layers.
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

set_option maxHeartbeats 24000000 in
/-- Quantitative case split of Lemma 8.8. Let `W` be `δ`-far from the circuit-value language for
`X`, let the degree bounds and `constraintDegree / |F| ≤ ε`, `degreeBound / |F| ≤ ε` hold, and
write `carrier = |A| + 2|F|` and `E = E_R[weightedDistance R]`. Then either some proof symbol is
invalid and `carrier⁻¹ ≤ E`, or the proof encodes the bundled oracle of field tables `assignment`,
`constraint` and one of the following holds:

* `|F| · 8ε ≤ carrier · E` (low-degree test);
* the tables are `8ε`-close to polynomials `A`, `P` of the prescribed degrees, and
  - `|F| (1 - 9ε) ≤ carrier · E` (identity test), or
  - `(⌊5B/5h⌋ · 5h / 5B) · |Fin 2 × F| / |Fin (5h) × Fin 2| · (1 - 19ε)/2 ≤ carrier · E`
    (zero-propagation test), or
  - `|edge slot| / (5h) · (1 - 41ε)/5 ≤ carrier · E` (edge test), or
  - `commonTwoIndexInputFar` holds: `W` is `δ`-far from the input word read off `A`. -/
theorem commonTwoIndex_binaryProof_invalid_or_quantitative
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {ε : ℝ}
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
    (W : ImplicitInput n 1) (δ : ℝ)
    (hn : 0 < n)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W δ)
    (proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits))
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
    (hrootDegreeBound : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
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
    let weightedDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ :=
      fun R => explicitShortQueryWeightedDistance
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
    let carrier : ℝ :=
      ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ)
    ((∃ p : Fin (proofOracleLength F (5 * hX) 1),
        fieldSymbolDecode (F := F)
            (proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
              (Fin.natAdd n p))) = none ∧
        (Fintype.card (algebraicQuerySlot F (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℝ)⁻¹ ≤
          Probability.avg weightedDistance) ∨
      ∃ assignment : Fin (5 * hX) → (Fin 1 → F) → F,
        ∃ constraint : Fin (5 * hX) → Fin 2 → Fin 2 → (Fin 1 → F) → F,
          (∀ x s,
            fieldSymbolDecode (F := F)
              (proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
                (Fin.natAdd n (proofOraclePosition x s)))) =
              some (bundledFieldOracle assignment constraint x s)) ∧
          (∀ x s,
            fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
              proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
                (Fin.natAdd n (proofOraclePosition x s)))) ∧
          ((Fintype.card F : ℝ) * (8 * ε) ≤ carrier * Probability.avg weightedDistance ∨
            ∃ A : Fin (5 * hX) → MvPolynomial (Fin 1) F,
              ∃ P : Fin (5 * hX) → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F,
                (∀ i, (A i).totalDegree ≤ assignmentDegree) ∧
                (∀ i, relativeDistance (assignment i)
                  (fun x => MvPolynomial.eval x (A i)) < 8 * ε) ∧
                (∀ i j b, (P i j b).totalDegree ≤ constraintDegree ∧
                  relativeDistance (constraint i j b)
                    (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε) ∧
                ((Fintype.card F : ℝ) * (1 - 9 * ε) ≤
                    carrier * Probability.avg weightedDistance ∨
                  (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) /
                      (5 * B : ℝ)) *
                      (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
                      (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2) ≤
                    carrier * Probability.avg weightedDistance ∨
                    (Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) *
                        (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) *
                        ((1 - 41 * ε) / 5) ≤
                          carrier * Probability.avg weightedDistance ∨
                    commonTwoIndexInputFar basis hh4 X hXf W δ hlX A))) := by
  classical
  dsimp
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
  let weightedDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ :=
    fun R => explicitShortQueryWeightedDistance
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
  let carrier : ℝ :=
    ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ)
  have hsplit := commonTwoIndex_binaryProof_invalid_or_fiveWay
    (ε := ε) (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard
    X W δ hn hfar proof R₀ hdir
  rcases hsplit with hbad | hvalid
  · left
    simpa [weightedDistance, carrier, D, hX, hXle, hXf, hlX, inputPoint, hinj,
      edgeRule₀, edgeRule₁, word] using hbad
  · rcases hvalid with ⟨assignment, constraint, hdecode, hencode, hlow | htables⟩
    · right
      refine ⟨assignment, constraint, hdecode, hencode, Or.inl ?_⟩
      simpa [weightedDistance, carrier, D, hX, hXle, hXf, hlX, inputPoint, hinj,
        edgeRule₀, edgeRule₁, word] using hlow
    · rcases htables with ⟨A, P, hdegreeA, hcloseA, hcloseP, halternative⟩
      right
      refine ⟨assignment, constraint, hdecode, hencode, Or.inr ?_⟩
      refine ⟨A, P, hdegreeA, hcloseA, hcloseP, ?_⟩
      rcases halternative with hterminal | hzero | hedge | hinput
      · left
        simpa [weightedDistance, carrier, D, hX, hXle, hXf, hlX, inputPoint, hinj,
          edgeRule₀, edgeRule₁, word] using
          (commonTwoIndex_terminalAlternative_weightedDistance_lower
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
            hcard X proof assignment constraint P
            (fun i j b => (hcloseP i j b).1) hterminal hrootConstraint hencode)
      · right
        left
        simpa [weightedDistance, carrier, D, hX, hXle, hXf, hlX, inputPoint, hinj,
          edgeRule₀, edgeRule₁, word] using
          (commonTwoIndex_zeroAlternative_weightedDistance_lower_refactored
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
            hcard X proof assignment constraint P
            (fun i j b => (hcloseP i j b).1) hzero hrootConstraint hencode)
      · right
        right
        left
        simpa [weightedDistance, carrier, D, hX, hXle, hXf, hlX, inputPoint, hinj,
          edgeRule₀, edgeRule₁, word] using
          (commonTwoIndex_edgeAlternative_weightedDistance_lower
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
            hcard X proof assignment constraint A P hdegreeA
            (fun i j b => (hcloseP i j b).1) hedge hresDegree₀ hresDegree₁
            hrootDegreeBound hencode)
      · right
        right
        right
        exact hinput

end

end
end PCP.BGHSV04
