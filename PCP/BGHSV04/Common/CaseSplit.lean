import PCP.BGHSV04.Common.ProofCaseSplit
import PCP.BGHSV04.Common.AllGood.InputContradiction
import PCP.BGHSV04.Common.Edge.Residuals

/-!
# The five-way soundness case split for the common two-index verifier

This file derives the alternatives of Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan,
*Robust PCPs of Proximity*, for an arbitrary proof oracle of the common two-index verifier
(`commonTwoIndex_binaryProof_invalid_or_fiveWay`). Either some proof symbol is malformed, or the
decoded tables are far from low degree, or they are close to low-degree polynomials `A` and `P`
and one of four alternatives holds: the terminal test fails, a zero-propagation equation fails,
an edge constraint fails, or the input is far from the input encoded by `A`. The four
alternatives are stated with the same table expressions that the contradiction from all tests
passing uses.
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

/-- The terminal alternative: some last-row constraint polynomial `P i (Fin.last 1) b`, within
relative distance `8ε` of its table, is not identically zero. -/
def commonTwoIndexTerminalAlternative
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {l : ℕ} (ε : ℝ)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F) : Prop :=
  ∃ i b,
    relativeDistance (constraint i (Fin.last 1) b)
      (fun x => MvPolynomial.eval x (P i (Fin.last 1) b)) ≤ 8 * ε ∧
    ∃ x, MvPolynomial.eval x (P i (Fin.last 1) b) ≠ 0

/-- The zero-propagation alternative: for some layer `i`, row `j` and bit `b`, both constraint
tables `j.castSucc` and `j.succ` are within `8ε` of their polynomials, and these polynomials
violate the zero-propagation equation over the nodes `structuredHNodes basis hh`. -/
def commonTwoIndexZeroAlternative
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f) (ε : ℝ)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F) : Prop :=
  ∃ i j b,
    relativeDistance (constraint i j.succ b)
      (fun x => MvPolynomial.eval x (P i j.succ b)) ≤ 8 * ε ∧
    relativeDistance (constraint i j.castSucc b)
      (fun x => MvPolynomial.eval x (P i j.castSucc b)) ≤ 8 * ε ∧
    ¬ zeroPropagationEquation (structuredHNodes basis hh) j
      (fun x => MvPolynomial.eval x (P i j.castSucc b))
      (fun x => MvPolynomial.eval x (P i j.succ b))

/-- The edge alternative: for some layer `i`, the two first-row constraint tables and the
assignment tables of layers `i` and its successor are within `8ε` of their polynomials, and the
pair `(P i 0 0, P i 0 1)` differs somewhere from `edgeTarget i`. -/
def commonTwoIndexEdgeAlternative
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {l : ℕ}
    (ε : ℝ) (hl : 0 < l)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (A : Fin l → MvPolynomial (Fin 1) F)
    (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (edgeTarget : Fin l → (Fin 1 → F) → F × F) : Prop :=
  ∃ i,
    relativeDistance (constraint i 0 0)
      (fun x => MvPolynomial.eval x (P i 0 0)) ≤ 8 * ε ∧
    relativeDistance (constraint i 0 1)
      (fun x => MvPolynomial.eval x (P i 0 1)) ≤ 8 * ε ∧
    relativeDistance (assignment i)
      (fun x => MvPolynomial.eval x (A i)) ≤ 8 * ε ∧
    relativeDistance (assignment (wrappedDeBruijnLayerSuccessor hl i))
      (fun x => MvPolynomial.eval x
        (A (wrappedDeBruijnLayerSuccessor hl i))) ≤ 8 * ε ∧
    ¬ ∀ x,
      (MvPolynomial.eval x (P i 0 0), MvPolynomial.eval x (P i 0 1)) = edgeTarget i x

/-- The pair of edge-constraint values that the polynomials `A` determine on layer `i` at `x`,
through the gate rule and gate interpolants of the instance `X`. The definition is irreducible;
`commonTwoIndexEdgeTarget_eq_structuredRules` unfolds it. -/
@[irreducible] def commonTwoIndexEdgeTarget
    {n f : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (X : CircuitValueInput n)
    (hXf : RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤ f)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hlX : 0 < 5 * RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2))
    (A : Fin (5 * RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      MvPolynomial (Fin 1) F) :
    Fin (5 * RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F × F :=
  fun i x =>
    structuredASConstraintValue basis hh4 hXf (by decide)
      (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2)
      hlX
      (commonTwoIndexGateRulePolynomial basis hh4 hGateCardCommon)
      (commonTwoIndexGateInterpolants basis X hXf hGateCardCommon)
      (fun j => A j) i x

/-- `commonTwoIndexEdgeTarget` evaluated through the two structured edge rules. -/
theorem commonTwoIndexEdgeTarget_eq_structuredRules
    {n f : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (X : CircuitValueInput n)
    (hXf : RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤ f)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hlX : 0 < 5 * RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2))
    (A : Fin (5 * RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      MvPolynomial (Fin 1) F)
    (i : Fin (5 * RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)))
    (x : Fin 1 → F) :
    commonTwoIndexEdgeTarget basis hh4 X hXf hGateCardCommon hlX A i x =
      ((structuredEdgeRule₀ (l := 5 * RouteDimension
          (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2))
          (m := 0 + 1) basis hh4)
          (i, x) (MvPolynomial.eval x (A i))
          (MvPolynomial.eval x
            (A (wrappedDeBruijnLayerSuccessor hlX i)))
          (MvPolynomial.aeval
            (structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) i.1 x)
            (A (wrappedDeBruijnLayerSuccessor hlX i))),
        (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon)
          (i, x) (MvPolynomial.eval x (A i))
          (MvPolynomial.eval x
            (A (wrappedDeBruijnLayerSuccessor hlX i)))
          (MvPolynomial.aeval
            (structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) i.1 x)
            (A (wrappedDeBruijnLayerSuccessor hlX i)))) := by
  unfold commonTwoIndexEdgeTarget
  apply structuredASConstraintValue_eq_structuredEdgeRules

/-- The input alternative: the implicit input `W` has relative distance at least `δ` from the
Boolean word read off the first assignment polynomial `A ⟨0, hl⟩` at the input nodes of the
instance `X`. -/
def commonTwoIndexInputFar
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {n f l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (X : CircuitValueInput n)
    (hh : RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤ f)
    (W : ImplicitInput n 1) (δ : ℝ) (hl : 0 < l)
    (A : Fin l → MvPolynomial (Fin 1) F) : Prop :=
  δ ≤ relativeDistance W (fun i : Fin n =>
    if zmodTwoToBool
        (basis.repr
          (MvPolynomial.aeval
            (fun q => structuredBinaryBlockNode basis hh
              (twoIndexInputGrid
                (inputPaddedTranslatedCircuit X.2.1 X.1.2)
                (commonTwoIndexOneInputNodePerVar X) i q))
            (A ⟨0, hl⟩))
          ⟨2, lt_of_lt_of_le (by decide) hh4⟩)
    then 1 else 0)

set_option maxHeartbeats 20000000 in
/-- Lemma 8.8 for the common two-index verifier: for an input `W` that is `δ`-far from the Circuit
Value language of `X` and any proof oracle, either some proof symbol is malformed and the average
weighted distance is at least the inverse query count, or the proof decodes to tables
`(assignment, constraint)` and either the average weighted distance is at least
`|F| · 8ε` over the query count, or the tables are `8ε`-close to low-degree polynomials `A`, `P`
and one of the terminal, zero-propagation, edge and input alternatives holds. -/
theorem commonTwoIndex_binaryProof_invalid_or_fiveWay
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
    (W : ImplicitInput n 1) (δ : ℝ)
    (hn : 0 < n)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W δ)
    (proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits))
    (R₀ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0) :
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
    let edgeTarget := commonTwoIndexEdgeTarget basis hh4 X hXf hGateCardCommon hlX
    let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
      fun q => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) q)
    ((∃ p : Fin (proofOracleLength F (5 * hX) 1),
        fieldSymbolDecode (F := F)
            (proof (Fin.castLE
              (inputPadded_proofOracleLength_le_common X hXle)
              (Fin.natAdd n p))) = none ∧
        (Fintype.card (algebraicQuerySlot F (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℝ)⁻¹ ≤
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
      ∃ assignment : Fin (5 * hX) → (Fin 1 → F) → F,
        ∃ constraint : Fin (5 * hX) → Fin 2 → Fin 2 → (Fin 1 → F) → F,
          let commonDistanceValid :
              AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ :=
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
          (∀ x s,
            fieldSymbolDecode (F := F)
              (proof (Fin.castLE
                (inputPadded_proofOracleLength_le_common X hXle)
                (Fin.natAdd n (proofOraclePosition x s)))) =
              some (bundledFieldOracle assignment constraint x s)) ∧
          (∀ x s,
            fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
              proof (Fin.castLE
                (inputPadded_proofOracleLength_le_common X hXle)
                (Fin.natAdd n (proofOraclePosition x s)))) ∧
          (((Fintype.card F : ℝ) * (8 * ε) ≤
              ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
                (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
                Probability.avg commonDistanceValid) ∨
            ∃ A : Fin (5 * hX) → MvPolynomial (Fin 1) F,
              ∃ P : Fin (5 * hX) → Fin (1 + 1) → Fin 2 →
                MvPolynomial (Fin 1) F,
                (∀ i, (A i).totalDegree ≤ assignmentDegree) ∧
                (∀ i, relativeDistance (assignment i)
                  (fun x => MvPolynomial.eval x (A i)) < 8 * ε) ∧
                (∀ i j b, (P i j b).totalDegree ≤ constraintDegree ∧
                  relativeDistance (constraint i j b)
                    (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε) ∧
                (commonTwoIndexTerminalAlternative ε constraint P ∨
                 commonTwoIndexZeroAlternative basis hXf ε constraint P ∨
                 commonTwoIndexEdgeAlternative ε hlX assignment constraint A P (edgeTarget A) ∨
                 commonTwoIndexInputFar basis hh4 X hXf W δ hlX A))) := by
  classical
  dsimp only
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
  let edgeTarget := commonTwoIndexEdgeTarget basis hh4 X hXf hGateCardCommon hlX
  let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
    fun q => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) q)
  have hsplit := commonTwoIndex_binaryProof_invalid_or_corrected_case
    (ε := ε) (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard
    X proof R₀ hdir
  rcases hsplit with hbad | hvalid
  · exact Or.inl hbad
  · rcases hvalid with ⟨assignment, constraint, hdecode, hencode, hlow | htables⟩
    · exact Or.inr ⟨assignment, constraint, hdecode, hencode, Or.inl hlow⟩
    · rcases htables with ⟨A, P, hdegreeA, hcloseA, hcloseP⟩
      refine Or.inr ⟨assignment, constraint, hdecode, hencode, Or.inr ?_⟩
      refine ⟨A, P, hdegreeA, hcloseA, hcloseP, ?_⟩
      by_cases hidentity : commonTwoIndexTerminalAlternative ε constraint P
      · exact Or.inl hidentity
      · by_cases hzero : commonTwoIndexZeroAlternative basis hXf ε constraint P
        · exact Or.inr (Or.inl hzero)
        · by_cases hedge :
              commonTwoIndexEdgeAlternative ε hlX assignment constraint A P (edgeTarget A)
          · exact Or.inr (Or.inr (Or.inl hedge))
          · have hinput : commonTwoIndexInputFar basis hh4 X hXf W δ hlX A := by
              by_contra hnot
              have hinput' : ¬ δ ≤ relativeDistance W (fun i : Fin n =>
                  if zmodTwoToBool
                      (basis.repr
                        (MvPolynomial.aeval
                          (fun q => structuredBinaryBlockNode basis hXf
                            (twoIndexInputGrid
                              (inputPaddedTranslatedCircuit X.2.1 X.1.2)
                              (commonTwoIndexOneInputNodePerVar X) i q))
                          (A ⟨0, by
                            have hDpos := inputPaddedTranslatedCircuit_routeDimension_pos
                              X.2.1 X.1.2
                            omega⟩))
                        ⟨2, lt_of_lt_of_le (by decide) hh4⟩)
                  then 1 else 0) := by
                simpa [commonTwoIndexInputFar] using hnot
              have hinput'' : relativeDistance W (fun i : Fin n =>
                  if zmodTwoToBool
                      (basis.repr
                        (MvPolynomial.aeval
                          (fun q => structuredBinaryBlockNode basis hXf
                            (twoIndexInputGrid
                              (inputPaddedTranslatedCircuit X.2.1 X.1.2)
                              (commonTwoIndexOneInputNodePerVar X) i q))
                          (A ⟨0, by
                            have hDpos := inputPaddedTranslatedCircuit_routeDimension_pos
                              X.2.1 X.1.2
                            omega⟩))
                        ⟨2, lt_of_lt_of_le (by decide) hh4⟩)
                  then 1 else 0) < δ := by
                exact lt_of_not_ge hinput'
              have hnotIdentity : ¬ ∃ i b,
                  relativeDistance (constraint i (Fin.last 1) b)
                    (fun x => MvPolynomial.eval x (P i (Fin.last 1) b)) ≤ 8 * ε ∧
                  ∃ x, MvPolynomial.eval x (P i (Fin.last 1) b) ≠ 0 := by
                simpa [commonTwoIndexTerminalAlternative] using hidentity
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
                        hlX
                        (commonTwoIndexGateRulePolynomial basis hh4 hGateCardCommon)
                        (commonTwoIndexGateInterpolants basis X hXf hGateCardCommon)
                        (fun j => A j) i x := by
                simpa only [commonTwoIndexEdgeAlternative, edgeTarget,
                  commonTwoIndexEdgeTarget] using hedge
              have hcloseP' : ∀ i j b,
                  relativeDistance (constraint i j b)
                    (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε := by
                intro i j b
                exact (hcloseP i j b).2
              exact commonTwoIndex_correctedTables_allGood_input_impossible
                (F := F) (Y := Y) (n := n) (f := f) (ε := ε)
                basis hh4 hBf hB hGateCardCommon X W δ hn hfar assignment constraint A P
                hcloseA hcloseP' hnotIdentity hnotZero hnotEdge hinput''
            exact Or.inr (Or.inr (Or.inr hinput))

end
end
end PCP.BGHSV04
