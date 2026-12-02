import PCP.BGHSV04.Bundle.Paper.PaddedCarrier

/-!
# Fixed-width bundled query verifier

This file defines the bundled two-index Circuit Value verifier in which every proof symbol lies in
the bundle alphabet for the maximal number `5 * B` of layers, independent of the circuit. The local
algebraic test still uses the circuit's own layer count, reading the embedded slots
(`paperBundledOneDimensionalPaddedRepeatedAccepts`). The file proves its completeness.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- The fixed-width bundled two-index verifier for Circuit Value as a query verifier. For a circuit
input `X` it projects the randomness from `5 * B` layers to the circuit's own layer count, queries
every slot of the local carrier of the sampled line equally often among the `(2|F|)!` queries, and
accepts by `paperBundledOneDimensionalPaddedRepeatedAccepts` in the `5 * B`-layer alphabet with
the structured de Bruijn layer data of the circuit. Every proof is valid. -/
noncomputable def commonTwoIndexPaperBundledPaddedQueryVerifier
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1) :
    QueryPCPVerifier (CircuitValueInput n)
      (n + paperBundledProofLength F 1) answerBits
      (factorialQueryCount (2 * Fintype.card F))
      (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) where
  query := fun X R q => by
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    let inputPoint : Fin n → (Fin 1 → F) := commonTwoIndexInputPoint basis hBf hB X
    have hinj : Function.Injective inputPoint :=
      commonTwoIndexInputPoint_injective basis hBf hB X
    let N := Fintype.card
      (paperBundledOneDimensionalLocalSlot direction pivot rX.lowLine inputPoint)
    have hRepeat : N * factorialQueryRepeat (2 * Fintype.card F) N =
        factorialQueryCount (2 * Fintype.card F) := by
      dsimp [N]
      exact paperBundledOneDimensionalLocalSlot_repeat_spec direction pivot rX.lowLine
        inputPoint hinj
    exact paperBundledOneDimensionalLocalSlotPosition direction rX.lowLine inputPoint
      (paperBundledOneDimensionalRepeatedSlot direction rX.lowLine inputPoint hRepeat q)
  acceptLocal := fun X R view => by
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    have hslot : 5 * hX ≤ 5 * B := Nat.mul_le_mul_left 5 hXle
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    let inputPoint : Fin n → (Fin 1 → F) := commonTwoIndexInputPoint basis hBf hB X
    have hinj : Function.Injective inputPoint :=
      commonTwoIndexInputPoint_injective basis hBf hB X
    let N := Fintype.card
      (paperBundledOneDimensionalLocalSlot direction pivot rX.lowLine inputPoint)
    have hRepeat : N * factorialQueryRepeat (2 * Fintype.card F) N =
        factorialQueryCount (2 * Fintype.card F) := by
      dsimp [N]
      exact paperBundledOneDimensionalLocalSlot_repeat_spec direction pivot rX.lowLine
        inputPoint hinj
    have hXpos : 0 < hX := by
      exact inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2
    exact paperBundledOneDimensionalPaddedRepeatedAccepts hslot basis hh4 inputPoint hbits
      assignmentDegree constraintDegree degreeBound (structuredHNodes basis hXf)
      direction pivot (wrappedDeBruijnLayerSuccessor hlX) (fun _ x => x)
      (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) hXpos j.1 x)
      (structuredEdgeRule₀ basis hh4)
      (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon)
      rX hlX hRepeat view
  validProof := fun _ _ => True

/-- Completeness of the fixed-width bundled verifier: for every satisfying assignment `y` of the
circuit `X`, with input symbols `input` encoding `y`, there is a proof that is accepted together
with `input` on every random string. -/
theorem commonTwoIndexPaperBundledPaddedQueryVerifier_completeness
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Inhabited F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hmax : Fintype.card (paperBundleAlphabet F (5 * B) 1) ≤ 2 ^ answerBits)
    (hassignment : ∀ X : CircuitValueInput n,
      1 * Fintype.card (Fin (RouteDimension
        (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        assignmentDegree)
    (hdegree : ∀ X : CircuitValueInput n,
      1 * Fintype.card (Fin (RouteDimension
        (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        degreeBound)
    (hconstraint : ∀ X : CircuitValueInput n,
      commonTwoIndexConstraintBound (constraintDegree := constraintDegree) X)
    (X : CircuitValueInput n)
    (y : ImplicitInput n 1)
    (hy : circuitValueLanguage n X y)
    (input : ImplicitInput n answerBits)
    (hinput : ∀ i, input i = Fin.castLE hbits (y i)) :
    ∃ proof : Fin (paperBundledProofLength F 1) → Fin (2 ^ answerBits),
      ∀ R, (commonTwoIndexPaperBundledPaddedQueryVerifier
        (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot).accepts X
        (combineProof input proof) R := by
  let D := PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  have hXf : hX ≤ f := hXle.trans hBf
  have hslot : 5 * hX ≤ 5 * B := Nat.mul_le_mul_left 5 hXle
  let hNF := commonTwoIndexOneInputNodePerVar X
  let hN : 5 ≤ hX := commonTwoIndexRouteDimension_ge_five X
  have hXpos : 0 < hX := by
    exact PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit_routeDimension_pos
      X.2.1 X.1.2
  have hfreqpos : 0 < Fintype.card (Fin hX → ZMod 2) := by
    simp
  let hLpos : 0 < 5 * hX := commonTwoIndexLayerPos X
  let σ : Fin n → Bool := fun i => decide (y i = 1)
  change X.2.1.satByInput
    (fun i => decide (y (Fin.castLE X.1.2 i) = 1)) at hy
  have hD : D.eval σ D.output = true := by
    calc
      D.eval σ D.output = X.2.1.value
          (fun i => σ (Fin.castLE X.1.2 i)) X.2.1.output := by
        simpa [D] using
          (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit_eval_of_input
            X.2.1 X.1.2 σ)
      _ = true := by
        simpa [σ, PCP.Circuit.satByInput] using hy
  have houtput : (fanoutCircuit D).eval σ (fanoutCircuit D).output = true := by
    rw [fanoutCircuit_preserves_function]
    exact hD
  have hGateCardX : Fintype.card ConstantGateType ≤ Fintype.card F :=
    (constantGateType_card_le_common (n := n)).trans hGateCardCommon
  let edge := canonicalFullEdge D hN
  let assignmentTable : Fin (5 * hX) → (Fin (1 * hX) → ZMod 2) →
      (Fin 4 → ZMod 2) := fullAssignmentTableBlock D σ hN edge
  let gateNodes : ConstantGateType → F := canonicalConstantGateNodesOf hGateCardX
  let gateTable : Fin (5 * hX) → (Fin (1 * hX) → ZMod 2) → ConstantGateType :=
    canonicalConstantGateTable D hN
  let rule : ConstantGateType → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) → F := constantGateRule
  let assignment : Fin (5 * hX) → (Fin 1 → F) → F := fun j x =>
    MvPolynomial.aeval x
      (structuredAssignmentInterpolants basis hh4 hXf assignmentTable j)
  let constraint : Fin (5 * hX) → Fin 2 → Fin 2 → (Fin 1 → F) → F :=
    fun j' k b x => structuredConstraintFamily (structuredHNodes basis hXf)
      (structuredCanonicalConstraint₀ basis hh4 hXf hXpos hLpos gateNodes rule gateTable
        assignmentTable)
      (structuredCanonicalConstraint₁ basis hh4 hXf hXpos hLpos gateNodes rule gateTable
        assignmentTable) j' k b x
  have hgate : Set.InjOn gateNodes (Set.univ : Set ConstantGateType) := by
    exact canonicalConstantGateNodesOf_injective hGateCardX
  have hlegal : structuredCktSatLegal (m := 1) (by decide) hXpos hLpos rule gateTable
      assignmentTable := by
    simpa [rule, assignmentTable, edge] using
      (canonicalFullGateTable_constantGateLegal (F := F) D hN σ houtput)
  have hconstraintX : ∀ (_i : Fin (5 * hX)) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            (1 * Fintype.card (Fin hX → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card (Fin hX → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin hX → ZMod 2) - 1) ≤ constraintDegree := by
    intro i j b
    simpa [commonTwoIndexConstraintBound, D, hX] using hconstraint X i j b
  let inputPoint : Fin n → (Fin 1 → F) := commonTwoIndexInputPoint basis hBf hB X
  have hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let proof : Fin (paperBundledProofLength F 1) → Fin (2 ^ answerBits) :=
    paperBundledPaddedBinaryProof (Fintype.card (Fin hX → ZMod 2)) hfreqpos hslot hmax
      assignment constraint
  refine ⟨proof, ?_⟩
  intro R
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hLpos R
  have hfield₀ := structuredCanonical_algebraicTestFieldAccepts_of_legal
    (F := F) (Y := Y) (Gate := ConstantGateType) (n := 0) (l := 5 * hX)
    basis hh4 hXf hXpos hLpos gateNodes hgate rule gateTable assignmentTable hlegal
    direction pivot rX (hassignment X) hconstraintX
  have hfield : algebraicTestFieldAccepts pivot assignmentDegree constraintDegree
      (structuredHNodes basis hXf) (structuredEdgeRule₀ basis hh4)
      (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) rX
      (algebraicTestFieldView assignment constraint direction pivot
        (structuredHNodes basis hXf) (wrappedDeBruijnLayerSuccessor hLpos)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
          hXpos j.1 x) rX) := by
    simpa [rX, assignment, constraint, rule, gateNodes, gateTable, assignmentTable,
      edge, commonTwoIndexEdgeRule₁, commonTwoIndexGateRulePolynomial,
      commonTwoIndexGateInterpolants, D, hX] using hfield₀
  have hinputσ : ∀ i : Fin n,
      input i = binarySymbolEncode hbits (if σ i then 1 else 0) := by
    intro i
    calc
      input i = Fin.castLE hbits (y i) := hinput i
      _ = binarySymbolEncode hbits (if σ i then 1 else 0) := by
        have hyval : (y i).val = 0 ∨ (y i).val = 1 := by omega
        rcases hyval with hzero | hone
        · have hzero' : y i = 0 := Fin.ext hzero
          simp [binarySymbolEncode, σ, hzero']
        · have hone' : y i = 1 := Fin.ext hone
          simp [binarySymbolEncode, σ, hone']
  rcases canonicalFullRoute_spec D hN with ⟨hdisj, hsource, hzeroSource, _⟩
  have hprox₀ := twoIndex_structuredProximityAccepts D basis hh4 hXf hNF σ hN edge
    hdisj hsource hzeroSource hbits hcard input hinputσ direction pivot rX.lowLine
    (by simpa [D, hX] using hdegree X)
  rcases hprox₀ with ⟨p, hpdeg, hpline, hpinput⟩
  have hproximity :
      ∃ p : Polynomial F,
        p.natDegree ≤ degreeBound ∧
          (∀ t : F,
            assignment ⟨0, hLpos⟩ (canonicalLinePoint direction pivot rX.lowLine t) = p.eval t) ∧
          (∀ (i : proximityInputSlot direction pivot rX.lowLine
              (commonTwoIndexInputPoint basis hBf hB X)) (t : F),
            commonTwoIndexInputPoint basis hBf hB X i.1 =
                canonicalLinePoint direction pivot rX.lowLine t →
              ∃ b : Fin 2,
                structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) =
                    binaryFieldValue b ∧
                  input i.1 = binarySymbolEncode hbits b) := by
    refine ⟨p, hpdeg, ?_, ?_⟩
    · intro t
      simpa [twoIndexProximityView, assignment, assignmentTable, edge,
        fieldSymbolDecode_encode] using hpline t
    · intro i t hi
      simpa [twoIndexProximityView, assignmentTable, edge] using hpinput i t hi
  let N := Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot rX.lowLine inputPoint)
  have hRepeat : N * factorialQueryRepeat (2 * Fintype.card F) N =
      factorialQueryCount (2 * Fintype.card F) := by
    dsimp [N, inputPoint]
    exact paperBundledOneDimensionalLocalSlot_repeat_spec direction pivot rX.lowLine
      inputPoint hinj
  have haccept := paperBundledOneDimensionalPaddedAccepts_canonical hslot basis hh4 inputPoint
    hbits assignmentDegree constraintDegree degreeBound (structuredHNodes basis hXf)
    direction pivot (wrappedDeBruijnLayerSuccessor hLpos) (fun _ x => x)
    (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
      hXpos j.1 x)
    (structuredEdgeRule₀ basis hh4) (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon)
    rX hLpos hfreqpos hmax assignment constraint input hfield hproximity
  have hcanonical := paperBundledOneDimensionalPaddedRepeatedAccepts_canonical hslot basis hh4
    inputPoint hbits assignmentDegree constraintDegree degreeBound (structuredHNodes basis hXf)
    direction pivot (wrappedDeBruijnLayerSuccessor hLpos) (fun _ x => x)
    (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
      hXpos j.1 x)
    (structuredEdgeRule₀ basis hh4) (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon)
    rX hLpos hRepeat (Fintype.card (Fin hX → ZMod 2)) hfreqpos hmax assignment constraint
      input haccept
  change (commonTwoIndexPaperBundledPaddedQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot).acceptLocal
      X R
      ((commonTwoIndexPaperBundledPaddedQueryVerifier
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot).localView
        X (combineProof input proof) R)
  change paperBundledOneDimensionalPaddedRepeatedAccepts hslot basis hh4 inputPoint hbits
      assignmentDegree constraintDegree degreeBound (structuredHNodes basis hXf)
      direction pivot (wrappedDeBruijnLayerSuccessor hLpos) (fun _ x => x)
      (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) hXpos j.1 x)
      (structuredEdgeRule₀ basis hh4) (commonTwoIndexEdgeRule₁ basis hh4 X hXf
        hGateCardCommon) rX hLpos hRepeat
      (fun q => combineProof input proof
        (paperBundledOneDimensionalLocalSlotPosition direction rX.lowLine inputPoint
          (paperBundledOneDimensionalRepeatedSlot direction rX.lowLine inputPoint hRepeat q)))
  exact hcanonical

end

end
end PCP.BGHSV04
