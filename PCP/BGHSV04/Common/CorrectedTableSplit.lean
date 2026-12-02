import PCP.BGHSV04.Common.WeightedFullWord
import PCP.BGHSV04.Common.AllGood.TableSelection

/-!
# Lemma 8.8: the low-degree alternative

This file treats the first alternative of Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan,
*Robust PCPs of Proximity*, for the common two-index verifier. If some assignment or constraint
table encoded in the proof is `8ε`-far from low degree, the expected weighted local distance is
bounded below (`commonTwoIndex_valid_lowDegree_avg_ge_explicitWeighted`); otherwise there are
low-degree polynomials `A` and `P` close to all tables, which the remaining alternatives
(terminal identity, zero-propagation, edge, input) then examine.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

set_option maxHeartbeats 16000000 in
/-- For a proof that encodes assignment and constraint tables, either
`|F| · 8ε ≤ (query slot count) · E_R[weighted local distance]`, or there are polynomial families
`A` of total degree `≤ assignmentDegree` and `P` of total degree `≤ constraintDegree` with every
assignment and constraint table `8ε`-close to its polynomial. -/
theorem commonTwoIndex_valid_lowDegree_or_correctedTables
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
    (R₀ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignment : Fin (5 * RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proof (Fin.castLE
          (inputPadded_proofOracleLength_le_common X
            (commonTwoIndexRouteDimension_le X hB))
          (Fin.natAdd n (proofOraclePosition x s)))) :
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
    let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
      fun q => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) q)
    ((Fintype.card F : ℝ) * (8 * ε) ≤
      ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
        Probability.avg (fun R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot =>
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
            (fun j => word (Fin.natAdd n j)))) ∨
      ∃ A : Fin (5 * hX) → MvPolynomial (Fin 1) F,
        ∃ P : Fin (5 * hX) → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F,
          (∀ i, (A i).totalDegree ≤ assignmentDegree) ∧
          (∀ i, relativeDistance (assignment i)
            (fun x => MvPolynomial.eval x (A i)) < 8 * ε) ∧
          (∀ i j b,
            (P i j b).totalDegree ≤ constraintDegree ∧
            relativeDistance (constraint i j b)
              (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε) := by
  classical
  dsimp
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
  let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
    fun q => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) q)
  have hsplit := lowDegreeAlternative_or_correctedTables
    (l := 5 * hX) (m := 1) (dA := assignmentDegree) (dP := constraintDegree)
    assignment constraint (ε := ε)
  rcases hsplit with hA | hP | htables
  · left
    exact commonTwoIndex_valid_lowDegree_avg_ge_explicitWeighted
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      hcard X proof R₀ hdir assignment constraint hencode (Or.inl hA)
  · left
    exact commonTwoIndex_valid_lowDegree_avg_ge_explicitWeighted
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      hcard X proof R₀ hdir assignment constraint hencode (Or.inr hP)
  · right
    exact htables

end

end
end PCP.BGHSV04
