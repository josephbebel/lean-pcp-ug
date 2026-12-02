import PCP.BGHSV04.Common.QuantitativeCaseSplit
import PCP.BGHSV04.Common.Binary.Boundary

/-!
# The case split of Lemma 8.8 for a binary proof oracle

This file states the case split of Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan,
*Robust PCPs of Proximity*, for the common two-index verifier read through a binary proof `z`,
with each alternative given as a lower bound on the expected binary local distance to acceptance.
`commonTwoIndex_binaryOracle_invalid_or_quantitative_compact` lists the alternatives (a
malformed field symbol, a table far from low degree, or, with low-degree polynomials `A` and `P`
at hand, a failing terminal, zero-propagation or edge test, or an input far from the input encoded
by `A`). `commonTwoIndex_binaryOracle_robustOrInputFar_compact` combines the five distance bounds
into a single threshold `ρ`: either the expected distance is at least `ρ`, or the input is far
from the input encoded by some `A`.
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

set_option maxHeartbeats 30000000 in
/-- The alternatives of Lemma 8.8 for a binary proof `z` of a `δ`-far input, each with a lower
bound on the expected binary local distance to acceptance `binaryDistance`: either some decoded
proof symbol is not a valid field symbol, with `binaryDistance ≥ carrier⁻¹ · spielmanRobustFactor`
(`carrier` is the number of query slots); or the proof decodes to assignment and constraint
tables and either a table is far from low degree, or there are low-degree `A`, `P` close to the tables and one of the terminal,
zero-propagation and edge bounds holds or `commonTwoIndexInputFar` holds for `A`. -/
theorem commonTwoIndex_binaryOracle_invalid_or_quantitative_compact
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
    (hrootDegreeBound : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    let proofDecoded : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits) :=
      Fin.append (fun i => boolSymbol hbits (binaryExtractInput z i))
        (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
    let hX := RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)
    let carrier : ℝ :=
      ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ)
    let V := commonTwoIndexQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    let MV := symbolQueryLift V hbits
    let binaryDistance : ℝ := Probability.avg (fun R => binaryLocalDistToAccept MV hA X z R)
    ((∃ p : Fin (proofOracleLength F (5 * hX) 1),
        fieldSymbolDecode (F := F)
          (proofDecoded (Fin.castLE
            (inputPadded_proofOracleLength_le_common X (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n p))) = none ∧
        carrier⁻¹ * spielmanRobustFactor answerBits ≤ binaryDistance) ∨
      ∃ assignment : Fin (5 * hX) → (Fin 1 → F) → F,
        ∃ constraint : Fin (5 * hX) → Fin 2 → Fin 2 → (Fin 1 → F) → F,
          (∀ x s,
            fieldSymbolDecode (F := F)
              (proofDecoded (Fin.castLE
                (inputPadded_proofOracleLength_le_common X (commonTwoIndexRouteDimension_le X hB))
                (Fin.natAdd n (proofOraclePosition x s)))) =
              some (bundledFieldOracle assignment constraint x s)) ∧
          (∀ x s,
            fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
              proofDecoded (Fin.castLE
                (inputPadded_proofOracleLength_le_common X (commonTwoIndexRouteDimension_le X hB))
                (Fin.natAdd n (proofOraclePosition x s)))) ∧
          (spielmanRobustFactor answerBits * ((Fintype.card F : ℝ) * (8 * ε)) ≤
              carrier * binaryDistance ∨
            ∃ A : Fin (5 * hX) → MvPolynomial (Fin 1) F,
              ∃ P : Fin (5 * hX) → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F,
                (∀ i, (A i).totalDegree ≤ assignmentDegree) ∧
                (∀ i, relativeDistance (assignment i)
                  (fun x => MvPolynomial.eval x (A i)) < 8 * ε) ∧
                (∀ i j b, (P i j b).totalDegree ≤ constraintDegree ∧
                  relativeDistance (constraint i j b)
                    (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε) ∧
                (spielmanRobustFactor answerBits * ((Fintype.card F : ℝ) * (1 - 9 * ε)) ≤
                    carrier * binaryDistance ∨
                  spielmanRobustFactor answerBits *
                      (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) /
                        (5 * B : ℝ) *
                        (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
                        (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2)) ≤
                      carrier * binaryDistance ∨
                    spielmanRobustFactor answerBits *
                      ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) *
                        (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5)) ≤
                      carrier * binaryDistance ∨
                    commonTwoIndexInputFar basis hh4 X
                      ((commonTwoIndexRouteDimension_le X hB).trans hBf) W δ
                      (commonTwoIndexLayerPos X) A))) := by
  classical
  dsimp
  let proofDecoded : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits) :=
    Fin.append (fun i => boolSymbol hbits (binaryExtractInput z i))
      (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
  let hX := RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)
  let carrier : ℝ :=
    ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ)
  let V := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let MV := symbolQueryLift V hbits
  let binaryDistance : ℝ := Probability.avg (fun R => binaryLocalDistToAccept MV hA X z R)
  have hsplit := commonTwoIndex_binaryProof_invalid_or_quantitative
    (ε := ε) (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard
    X W δ hn hfar proofDecoded R₀ hdir hresDegree₀ hresDegree₁ hrootConstraint hrootDegreeBound
  rcases hsplit with hbad | hvalid
  · left
    rcases hbad with ⟨p, hp, _⟩
    refine ⟨p, ?_, ?_⟩
    · exact hp
    · simpa [proofDecoded, carrier, binaryDistance, V, MV] using
        (commonTwoIndex_binaryInvalid_avg_ge_inv_carrier_mul_factor
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot
          hcard X z R₀ hdir p hp)
  · rcases hvalid with ⟨assignment, constraint, hdecode, hencode, hlow | htables⟩
    · right
      refine ⟨assignment, constraint, hdecode, hencode, Or.inl ?_⟩
      simpa [proofDecoded, carrier, binaryDistance, hX, V, MV] using
        (commonTwoIndex_binaryWeightedLower_of_lowerBound
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot
          hcard X z ((Fintype.card F : ℝ) * (8 * ε)) hlow)
    · rcases htables with ⟨A, P, hdegreeA, hcloseA, hcloseP, halternative⟩
      right
      refine ⟨assignment, constraint, hdecode, hencode, Or.inr ?_⟩
      refine ⟨A, P, hdegreeA, hcloseA, hcloseP, ?_⟩
      rcases halternative with hterminal | hzero | hedge | hinput
      · left
        simpa [proofDecoded, carrier, binaryDistance, hX, V, MV] using
          (commonTwoIndex_binaryWeightedLower_of_lowerBound
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot
            hcard X z ((Fintype.card F : ℝ) * (1 - 9 * ε)) hterminal)
      · right
        left
        simpa [proofDecoded, carrier, binaryDistance, hX, V, MV] using
          (commonTwoIndex_binaryWeightedLower_of_lowerBound
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot
            hcard X z
            (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) /
              (5 * B : ℝ) * (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
              (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2)) hzero)
      · right
        right
        left
        simpa [proofDecoded, carrier, binaryDistance, hX, V, MV] using
          (commonTwoIndex_binaryWeightedLower_of_lowerBound
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot
            hcard X z
            ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) *
              (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5)) hedge)
      · right
        right
        right
        exact hinput

set_option maxHeartbeats 30000000 in
/-- For a binary proof `z` of a `δ`-far input, either the expected binary local distance to
acceptance is at least `ρ`, the minimum of the five thresholds of
`commonTwoIndex_binaryOracle_invalid_or_quantitative_compact`, or the input is far from the
input encoded by some assignment polynomial family `A` (`commonTwoIndexInputFar`). -/
theorem commonTwoIndex_binaryOracle_robustOrInputFar_compact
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
    (hrootDegreeBound : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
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
    let rho : ℝ :=
      min badThreshold (min lowThreshold
        (min terminalThreshold (min zeroThreshold edgeThreshold)))
    rho ≤ binaryDistance ∨
      ∃ A : Fin (5 * hX) → MvPolynomial (Fin 1) F,
        commonTwoIndexInputFar basis hh4 X
          ((commonTwoIndexRouteDimension_le X hB).trans hBf) W δ
          (commonTwoIndexLayerPos X) A := by
  classical
  dsimp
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
  let rho : ℝ :=
    min badThreshold (min lowThreshold
      (min terminalThreshold (min zeroThreshold edgeThreshold)))
  change rho ≤ binaryDistance ∨ ∃ A : Fin (5 * hX) → MvPolynomial (Fin 1) F,
    commonTwoIndexInputFar basis hh4 X ((commonTwoIndexRouteDimension_le X hB).trans hBf)
      W δ (commonTwoIndexLayerPos X) A
  have hsplit := commonTwoIndex_binaryOracle_invalid_or_quantitative_compact
    (ε := ε) (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits hA direction pivot hcard
    X W δ hn hfar z R₀ hdir hresDegree₀ hresDegree₁ hrootConstraint hrootDegreeBound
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
      ((min_le_right _ _).trans (min_le_right _ _)))
  rcases hsplit with hbadSplit | hvalid
  · left
    rcases hbadSplit with ⟨p, hp, hdist⟩
    exact hbad.trans (by simpa [badThreshold, binaryDistance, carrier, hX, V, MV] using hdist)
  · rcases hvalid with ⟨assignment, constraint, hdecode, hencode, hlowSplit | htables⟩
    · left
      exact hlow.trans ((by
        apply (div_le_iff₀ hcarrier).2
        simpa [lowThreshold, carrier, binaryDistance, hX, V, MV, mul_comm] using hlowSplit))
    · rcases htables with ⟨A, P, hdegreeA, hcloseA, hcloseP, halternative⟩
      rcases halternative with hterminalSplit | hzeroSplit | hedgeSplit | hinput
      · left
        exact hterminal.trans ((by
          apply (div_le_iff₀ hcarrier).2
          simpa [terminalThreshold, carrier, binaryDistance, hX, V, MV, mul_comm] using hterminalSplit))
      · left
        exact hzero.trans ((by
          apply (div_le_iff₀ hcarrier).2
          simpa [zeroThreshold, carrier, binaryDistance, hX, V, MV, mul_comm] using hzeroSplit))
      · left
        exact hedge.trans ((by
          apply (div_le_iff₀ hcarrier).2
          simpa [edgeThreshold, carrier, binaryDistance, hX, V, MV, mul_comm] using hedgeSplit))
      · right
        exact ⟨A, hinput⟩

end

end
end PCP.BGHSV04
