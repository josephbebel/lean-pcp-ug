import PCP.BGHSV05.MainConstruct.BundledCaseSplit
import PCP.BGHSV04.Common.CaseSplit
import PCP.BGHSV04.Common.ProofCaseSplit
import PCP.BGHSV04.Common.UniformCarrier
import PCP.BGHSV04.Bundle.Paper.Carrier

/-!
# The soundness case split for bundled proofs whose symbols all decode

This file specializes the case split in the proof of Lemma 8.8 of Ben-Sasson, Goldreich, Harsha,
Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*, to the
verifier over the one-dimensional space `Fin 1 → F`.  The general split
(`commonTwoIndex_binaryProof_invalid_or_corrected_case`) has a first alternative in which some
proof symbol does not decode; when every symbol is known to decode, that alternative is
impossible and only the case of well-formed tables remains.

## Main results

* `commonTwoIndex_binaryProof_valid_corrected_of_all_valid`: a flat binary proof whose symbols all
  decode is the encoding of field tables `assignment`, `constraint`, and either the expected
  weighted distance is large or the tables are `8ε`-close to low-degree polynomials.
* `commonTwoIndex_correctedTables_fiveWay`: for an input far from the Circuit Value language,
  tables close to polynomials `A`, `P` satisfy one of the terminal, zero-propagation, edge, or
  input-far alternatives.
* `paperBundled_valid_corrected_of_valid_source`, `paperBundled_valid_fiveWay_of_valid_source`:
  the same two statements for a bundled proof (one Equation (5) bundle per point), when every
  bundle symbol decodes.
* `paperBundled_binaryProof_invalid_or_corrected`, `paperBundled_binaryProof_invalid_or_fiveWay`:
  for an arbitrary bundled proof, either some symbol does not decode or the conclusions above
  hold.
* `paperBundled_nearest_hencode_of_valid_source`: when the nearest-codeword decoding of a binary
  word decodes everywhere, it is the encoding of the bundled oracle of some field tables.
-/

namespace PCP.BGHSV05
section

open PCP.BGHSV04
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-- The case split of Lemma 8.8 when every proof symbol decodes to a field element.  Then there
are field tables `assignment` and `constraint` such that the proof symbols at the oracle positions
decode to, and are the encodings of, `bundledFieldOracle assignment constraint`, and either
`|F| · 8ε ≤ (|A| + 2|F|) · E[commonDistanceValid]`, or every assignment table is `8ε`-close to a
polynomial of degree at most `assignmentDegree` and every constraint table is `8ε`-close to a
polynomial of degree at most `constraintDegree`.  The malformed alternative of
`commonTwoIndex_binaryProof_invalid_or_corrected_case` is excluded by `hproofValid`. -/
theorem commonTwoIndex_binaryProof_valid_corrected_of_all_valid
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
    (proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits))
    (R₀ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hproofValid : ∀ p : Fin (proofOracleLength F (5 * B) 1),
      ∃ v : F,
        fieldSymbolDecode (F := F) (proof (Fin.natAdd n p)) = some v) :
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
                  (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε)) := by
  classical
  dsimp only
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
  let edgeTarget := commonTwoIndexEdgeTarget basis hh4 X hXf hGateCardCommon hlX
  let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
    fun q => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) q)
  have hlen : proofOracleLength F (5 * hX) 1 ≤ proofOracleLength F (5 * B) 1 :=
    proofOracleLength_one_mono (Nat.mul_le_mul_left 5 hXle)
  have hnatAdd (i : Fin (proofOracleLength F (5 * hX) 1)) :
      Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) (Fin.natAdd n i) =
        Fin.natAdd n (Fin.castLE hlen i) := by
    apply Fin.ext
    simp
  have hsplit := commonTwoIndex_binaryProof_invalid_or_corrected_case
    (ε := ε) (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard
    X proof R₀ hdir
  rcases hsplit with hbad | hvalid
  · rcases hbad with ⟨p, hp, _⟩
    obtain ⟨v, hv⟩ := hproofValid
      (Fin.castLE hlen p)
    rw [hnatAdd p, hv] at hp
    cases hp
  · exact hvalid

/-- The four alternatives for tables close to polynomials.  If `0 < n`, `(X, W)` is `δ`-far from
the Circuit Value language and the tables `assignment`, `constraint` are `8ε`-close to the
polynomials `A`, `P`, then the terminal alternative, the zero-propagation alternative, the edge
alternative, or the input-far alternative holds.  If all four failed,
`commonTwoIndex_correctedTables_allGood_input_impossible` would contradict farness. -/
theorem commonTwoIndex_correctedTables_fiveWay
    {n B f : ℕ}
    {ε : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1) (δ : ℝ)
    (hn : 0 < n)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W δ)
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
    (hcloseA : ∀ i, relativeDistance (assignment i)
      (fun x => MvPolynomial.eval x (A i)) < 8 * ε)
    (hcloseP : ∀ i j b, relativeDistance (constraint i j b)
      (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε) :
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let edgeTarget := commonTwoIndexEdgeTarget basis hh4 X hXf hGateCardCommon hlX
    commonTwoIndexTerminalAlternative ε constraint P ∨
      commonTwoIndexZeroAlternative basis hXf ε constraint P ∨
      commonTwoIndexEdgeAlternative ε hlX assignment constraint A P (edgeTarget A) ∨
      commonTwoIndexInputFar basis hh4 X hXf W δ hlX A := by
  classical
  dsimp only
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let edgeTarget := commonTwoIndexEdgeTarget basis hh4 X hXf hGateCardCommon hlX
  by_cases hidentity : commonTwoIndexTerminalAlternative ε constraint P
  · exact Or.inl hidentity
  · by_cases hzero : commonTwoIndexZeroAlternative basis hXf ε constraint P
    · exact Or.inr (Or.inl hzero)
    · by_cases hedge : commonTwoIndexEdgeAlternative ε hlX assignment constraint A P
          (edgeTarget A)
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
              then 1 else 0) < δ := lt_of_not_ge hinput'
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
          exact commonTwoIndex_correctedTables_allGood_input_impossible
            (F := F) (Y := Y) (n := n) (f := f) (ε := ε)
            basis hh4 hBf hB hGateCardCommon X W δ hn hfar assignment constraint A P
            hcloseA hcloseP hnotIdentity hnotZero hnotEdge hinput''
        exact Or.inr (Or.inr (Or.inr hinput))

/-- The bundled form of `commonTwoIndex_binaryProof_valid_corrected_of_all_valid`.  If every
symbol of the bundled proof `source` decodes to a bundle, then `source` decodes pointwise to some
`bundle`, and there are field tables `assignment`, `constraint` such that `source` decodes to and
is the encoding of `paperBundledFieldOracle assignment constraint` at every point, and, for the
flattened proof `combineProof input (paperBundledFlatProof … bundle)`, either the expected
weighted distance is large or all tables are `8ε`-close to polynomials of the prescribed
degrees. -/
theorem paperBundled_valid_corrected_of_valid_source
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
    (input : ImplicitInput n answerBits)
    (source : Fin (paperBundledProofLength F 1) → Fin (2 ^ answerBits))
    (R₀ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsourceValid : ∀ p,
      ∃ bundle : paperBundleAlphabet F
          (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1,
        paperBundleDecode (A := paperBundleAlphabet F
            (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1)
            (source p) = some bundle)
    (hbundle : Fintype.card (paperBundleAlphabet F
        (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) ≤
      2 ^ answerBits) :
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let hlen : proofOracleLength F (5 * hX) 1 ≤ proofOracleLength F (5 * B) 1 :=
      proofOracleLength_one_mono (Nat.mul_le_mul_left 5 hXle)
    ∃ bundle : Fin (paperBundledProofLength F 1) → paperBundleAlphabet F (5 * hX) 1,
      (∀ p,
        paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1) (source p) =
          some (bundle p)) ∧
      let proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits) :=
        combineProof input (paperBundledFlatProof hcard hbits hlen bundle)
      ∃ assignment : Fin (5 * hX) → (Fin 1 → F) → F,
        ∃ constraint : Fin (5 * hX) → Fin 2 → Fin 2 → (Fin 1 → F) → F,
          (∀ x,
            paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1)
                (source (Fintype.equivFin (Fin 1 → F) x)) =
              some (paperBundledFieldOracle assignment constraint (5 * hX) hlX x)) ∧
          (∀ x,
            paperBundleEncode hbundle
                (paperBundledFieldOracle assignment constraint (5 * hX) hlX x) =
              source (Fintype.equivFin (Fin 1 → F) x)) ∧
          (let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
              fun q => proof (Fin.castLE
                (inputPadded_proofOracleLength_le_common X hXle) q)
            let commonDistanceValid :
                AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ :=
            fun R => explicitShortQueryWeightedDistance
              (H := Fintype.card (Fin hX → ZMod 2))
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4
              (commonTwoIndexInputPoint basis hBf hB X)
              (commonTwoIndexInputPoint_injective basis hBf hB X) hbits direction pivot
              (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
              (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) hlX
              (structuredHNodes basis hXf)
              (fun j => wrappedDeBruijnLayerSuccessor hlX j)
              (fun _ x => x)
              (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
                (by omega) j.1 x)
              (projectAlgebraicTestRandom pivot hlX R)
              (fun i => word (Fin.castAdd (proofOracleLength F (5 * hX) 1) i))
              (fun j => word (Fin.natAdd n j))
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
                      (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε))) := by
  classical
  dsimp only
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let hlen : proofOracleLength F (5 * hX) 1 ≤ proofOracleLength F (5 * B) 1 :=
    proofOracleLength_one_mono (Nat.mul_le_mul_left 5 hXle)
  let bundle : Fin (paperBundledProofLength F 1) → paperBundleAlphabet F (5 * hX) 1 :=
    fun p => Classical.choose (hsourceValid p)
  have hsource : ∀ p,
      paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1) (source p) =
        some (bundle p) := by
    intro p
    exact Classical.choose_spec (hsourceValid p)
  let flatMax : Fin (proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits) :=
    paperBundledFlatProof hcard hbits hlen bundle
  let proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits) :=
    combineProof input flatMax
  have hproofValid : ∀ p : Fin (proofOracleLength F (5 * B) 1),
      ∃ v : F, fieldSymbolDecode (F := F) (proof (Fin.natAdd n p)) = some v := by
    intro p
    obtain ⟨v, hv⟩ := paperBundledFlatProof_decode_some hcard hbits hlen bundle p
    refine ⟨v, ?_⟩
    simpa [proof, flatMax, combineProof] using hv
  have hvalid := commonTwoIndex_binaryProof_valid_corrected_of_all_valid
    (ε := ε) (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard
    X proof R₀ hdir hproofValid
  dsimp only at hvalid
  rcases hvalid with ⟨assignment, constraint, hdecode, hencode, hcase⟩
  have hnatAdd (i : Fin (proofOracleLength F (5 * hX) 1)) :
      Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) (Fin.natAdd n i) =
        Fin.natAdd n (Fin.castLE hlen i) := by
    apply Fin.ext
    simp
  let flatSource : Fin (paperBundledProofLength F 1) → proofOracleSlot (5 * hX) 1 →
      Fin (2 ^ answerBits) := fun p s =>
    flatMax (Fin.castLE hlen
      (proofOraclePosition ((Fintype.equivFin (Fin 1 → F)).symm p) s))
  have hflat : ∀ (x : Fin 1 → F) (s : proofOracleSlot (5 * hX) 1),
      flatSource (Fintype.equivFin (Fin 1 → F) x) s =
        fieldSymbolEncode hcard (bundle (Fintype.equivFin (Fin 1 → F) x) s) := by
    intro x s
    simpa [flatSource, flatMax] using
      (paperBundledFlatProof_active hcard hbits hlen bundle x s)
  have hdecodeFlat : ∀ (x : Fin 1 → F) (s : proofOracleSlot (5 * hX) 1),
      fieldSymbolDecode (F := F)
          (flatSource (Fintype.equivFin (Fin 1 → F) x) s) =
        some (paperBundledFieldOracle assignment constraint (5 * hX) hlX x s) := by
    intro x s
    have hx := hdecode x s
    rw [hnatAdd (proofOraclePosition x s)] at hx
    simpa [flatSource, flatMax, proof, combineProof,
      paperBundledFieldOracle_one_eq_bundledFieldOracle] using hx
  have hsource' : ∀ x,
      paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1)
          (source (Fintype.equivFin (Fin 1 → F) x)) =
        some (bundle (Fintype.equivFin (Fin 1 → F) x)) := by
    intro x
    exact hsource (Fintype.equivFin (Fin 1 → F) x)
  have hpaper := commonTwoIndexPaperBundled_hdecode_hencode_of_flat_source
    hlX hcard hbundle source bundle flatSource assignment constraint hsource' hflat hdecodeFlat
  refine ⟨bundle, hsource, ?_⟩
  refine ⟨assignment, constraint, hpaper.1, hpaper.2, ?_⟩
  simpa [proof, flatMax, D, hX, hXle, hXf, hlX, hlen] using hcase

/-- The bundled case split when every bundle symbol decodes and `(X, W)` is `δ`-far from the
Circuit Value language: the conclusion of `paperBundled_valid_corrected_of_valid_source`, with
the low-degree alternative refined by `commonTwoIndex_correctedTables_fiveWay` into the terminal,
zero-propagation, edge and input-far alternatives. -/
theorem paperBundled_valid_fiveWay_of_valid_source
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
    (input : ImplicitInput n answerBits)
    (source : Fin (paperBundledProofLength F 1) → Fin (2 ^ answerBits))
    (R₀ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsourceValid : ∀ p,
      ∃ bundle : paperBundleAlphabet F
          (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1,
        paperBundleDecode (A := paperBundleAlphabet F
            (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1)
            (source p) = some bundle)
    (hbundle : Fintype.card (paperBundleAlphabet F
        (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) ≤
      2 ^ answerBits) :
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let hlen : proofOracleLength F (5 * hX) 1 ≤ proofOracleLength F (5 * B) 1 :=
      proofOracleLength_one_mono (Nat.mul_le_mul_left 5 hXle)
    ∃ bundle : Fin (paperBundledProofLength F 1) → paperBundleAlphabet F (5 * hX) 1,
      (∀ p,
        paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1) (source p) =
          some (bundle p)) ∧
      let proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits) :=
        combineProof input (paperBundledFlatProof hcard hbits hlen bundle)
      ∃ assignment : Fin (5 * hX) → (Fin 1 → F) → F,
        ∃ constraint : Fin (5 * hX) → Fin 2 → Fin 2 → (Fin 1 → F) → F,
          (∀ x,
            paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1)
                (source (Fintype.equivFin (Fin 1 → F) x)) =
              some (paperBundledFieldOracle assignment constraint (5 * hX) hlX x)) ∧
          (∀ x,
            paperBundleEncode hbundle
                (paperBundledFieldOracle assignment constraint (5 * hX) hlX x) =
              source (Fintype.equivFin (Fin 1 → F) x)) ∧
          (let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
              fun q => proof (Fin.castLE
                (inputPadded_proofOracleLength_le_common X hXle) q)
            let commonDistanceValid :
                AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ :=
              fun R => explicitShortQueryWeightedDistance
                (H := Fintype.card (Fin hX → ZMod 2))
                (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
                (degreeBound := degreeBound) basis hh4
                (commonTwoIndexInputPoint basis hBf hB X)
                (commonTwoIndexInputPoint_injective basis hBf hB X) hbits direction pivot
                (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
                (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) hlX
                (structuredHNodes basis hXf)
                (fun j => wrappedDeBruijnLayerSuccessor hlX j)
                (fun _ x => x)
                (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
                  (by omega) j.1 x)
                (projectAlgebraicTestRandom pivot hlX R)
                (fun i => word (Fin.castAdd (proofOracleLength F (5 * hX) 1) i))
                (fun j => word (Fin.natAdd n j))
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
                   commonTwoIndexEdgeAlternative ε hlX assignment constraint A P
                     (commonTwoIndexEdgeTarget basis hh4 X hXf hGateCardCommon hlX A) ∨
                   commonTwoIndexInputFar basis hh4 X hXf W δ hlX A))) := by
  classical
  dsimp only
  have h := paperBundled_valid_corrected_of_valid_source
    (ε := ε) (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard
    X input source R₀ hdir hsourceValid hbundle
  dsimp only at h
  rcases h with ⟨bundle, hsource, assignment, constraint, hpaperDecode, hpaperEncode, hcase⟩
  refine ⟨bundle, hsource, assignment, constraint, hpaperDecode, hpaperEncode, ?_⟩
  rcases hcase with hlow | htables
  · exact Or.inl hlow
  · rcases htables with ⟨A, P, hdegreeA, hcloseA, hcloseP⟩
    have hfive := commonTwoIndex_correctedTables_fiveWay (F := F) (Y := Y)
      (ε := ε) basis hh4 hBf hB hGateCardCommon X W δ hn hfar assignment constraint A P
      hcloseA (fun i j b => (hcloseP i j b).2)
    dsimp only at hfive
    exact Or.inr ⟨A, P, hdegreeA, hcloseA, hcloseP, hfive⟩

/-- For an arbitrary bundled proof `source`: either some symbol of `source` does not decode, or
the conclusion of `paperBundled_valid_corrected_of_valid_source` holds. -/
theorem paperBundled_binaryProof_invalid_or_corrected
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
    (input : ImplicitInput n answerBits)
    (source : Fin (paperBundledProofLength F 1) → Fin (2 ^ answerBits))
    (R₀ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hbundle : Fintype.card (paperBundleAlphabet F
        (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) ≤
      2 ^ answerBits) :
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let hlen : proofOracleLength F (5 * hX) 1 ≤ proofOracleLength F (5 * B) 1 :=
      proofOracleLength_one_mono (Nat.mul_le_mul_left 5 hXle)
    (∃ p : Fin (paperBundledProofLength F 1),
        paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1) (source p) = none) ∨
      ∃ bundle : Fin (paperBundledProofLength F 1) → paperBundleAlphabet F (5 * hX) 1,
        (∀ p,
          paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1) (source p) =
            some (bundle p)) ∧
        let proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits) :=
          combineProof input (paperBundledFlatProof hcard hbits hlen bundle)
        ∃ assignment : Fin (5 * hX) → (Fin 1 → F) → F,
          ∃ constraint : Fin (5 * hX) → Fin 2 → Fin 2 → (Fin 1 → F) → F,
            (∀ x,
              paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1)
                  (source (Fintype.equivFin (Fin 1 → F) x)) =
                some (paperBundledFieldOracle assignment constraint (5 * hX) hlX x)) ∧
            (∀ x,
              paperBundleEncode hbundle
                  (paperBundledFieldOracle assignment constraint (5 * hX) hlX x) =
                source (Fintype.equivFin (Fin 1 → F) x)) ∧
            (let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
                fun q => proof (Fin.castLE
                  (inputPadded_proofOracleLength_le_common X hXle) q)
              let commonDistanceValid :
                  AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ :=
                fun R => explicitShortQueryWeightedDistance
                  (H := Fintype.card (Fin hX → ZMod 2))
                  (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
                  (degreeBound := degreeBound) basis hh4
                  (commonTwoIndexInputPoint basis hBf hB X)
                  (commonTwoIndexInputPoint_injective basis hBf hB X) hbits direction pivot
                  (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
                  (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) hlX
                  (structuredHNodes basis hXf)
                  (fun j => wrappedDeBruijnLayerSuccessor hlX j)
                  (fun _ x => x)
                  (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
                    (by omega) j.1 x)
                  (projectAlgebraicTestRandom pivot hlX R)
                  (fun i => word (Fin.castAdd (proofOracleLength F (5 * hX) 1) i))
                  (fun j => word (Fin.natAdd n j))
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
                        (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε))) := by
  classical
  dsimp only
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let hlen : proofOracleLength F (5 * hX) 1 ≤ proofOracleLength F (5 * B) 1 :=
    proofOracleLength_one_mono (Nat.mul_le_mul_left 5 hXle)
  by_cases hvalid : ∀ p,
      ∃ bundle : paperBundleAlphabet F (5 * hX) 1,
        paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1) (source p) =
          some bundle
  · right
    have h := paperBundled_valid_corrected_of_valid_source
      (ε := ε) (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard
      X input source R₀ hdir hvalid hbundle
    dsimp only at h
    exact h
  · left
    obtain ⟨p, hp⟩ := Classical.not_forall.mp hvalid
    refine ⟨p, ?_⟩
    let decoded :=
      paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1) (source p)
    have hp' : ¬ ∃ bundle, decoded = some bundle := by
      simpa [decoded] using hp
    cases hd : decoded with
    | none => simpa [decoded] using hd
    | some bundle => exact (hp' ⟨bundle, hd⟩).elim

/-- For an arbitrary bundled proof `source` and `(X, W)` `δ`-far from the Circuit Value language:
either some symbol of `source` does not decode, or the conclusion of
`paperBundled_valid_fiveWay_of_valid_source` holds.  Together with the large-distance
alternative this is the five-way case split of Lemma 8.8 for bundled proofs. -/
theorem paperBundled_binaryProof_invalid_or_fiveWay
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
    (input : ImplicitInput n answerBits)
    (source : Fin (paperBundledProofLength F 1) → Fin (2 ^ answerBits))
    (R₀ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hbundle : Fintype.card (paperBundleAlphabet F
        (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) ≤
      2 ^ answerBits) :
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let hlen : proofOracleLength F (5 * hX) 1 ≤ proofOracleLength F (5 * B) 1 :=
      proofOracleLength_one_mono (Nat.mul_le_mul_left 5 hXle)
    (∃ p : Fin (paperBundledProofLength F 1),
        paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1) (source p) = none) ∨
      ∃ bundle : Fin (paperBundledProofLength F 1) → paperBundleAlphabet F (5 * hX) 1,
        (∀ p,
          paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1) (source p) =
            some (bundle p)) ∧
        let proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits) :=
          combineProof input (paperBundledFlatProof hcard hbits hlen bundle)
        ∃ assignment : Fin (5 * hX) → (Fin 1 → F) → F,
          ∃ constraint : Fin (5 * hX) → Fin 2 → Fin 2 → (Fin 1 → F) → F,
            (∀ x,
              paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1)
                  (source (Fintype.equivFin (Fin 1 → F) x)) =
                some (paperBundledFieldOracle assignment constraint (5 * hX) hlX x)) ∧
            (∀ x,
              paperBundleEncode hbundle
                  (paperBundledFieldOracle assignment constraint (5 * hX) hlX x) =
              source (Fintype.equivFin (Fin 1 → F) x)) ∧
            (let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
                fun q => proof (Fin.castLE
                  (inputPadded_proofOracleLength_le_common X hXle) q)
              let commonDistanceValid :
                  AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ :=
                fun R => explicitShortQueryWeightedDistance
                  (H := Fintype.card (Fin hX → ZMod 2))
                  (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
                  (degreeBound := degreeBound) basis hh4
                  (commonTwoIndexInputPoint basis hBf hB X)
                  (commonTwoIndexInputPoint_injective basis hBf hB X) hbits direction pivot
                  (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
                  (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) hlX
                  (structuredHNodes basis hXf)
                  (fun j => wrappedDeBruijnLayerSuccessor hlX j)
                  (fun _ x => x)
                  (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
                    (by omega) j.1 x)
                  (projectAlgebraicTestRandom pivot hlX R)
                  (fun i => word (Fin.castAdd (proofOracleLength F (5 * hX) 1) i))
                  (fun j => word (Fin.natAdd n j))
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
                     commonTwoIndexEdgeAlternative ε hlX assignment constraint A P
                       (commonTwoIndexEdgeTarget basis hh4 X hXf hGateCardCommon hlX A) ∨
                     commonTwoIndexInputFar basis hh4 X hXf W δ hlX A))) := by
  classical
  dsimp only
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let hlen : proofOracleLength F (5 * hX) 1 ≤ proofOracleLength F (5 * B) 1 :=
    proofOracleLength_one_mono (Nat.mul_le_mul_left 5 hXle)
  by_cases hvalid : ∀ p,
      ∃ bundle : paperBundleAlphabet F (5 * hX) 1,
        paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1) (source p) =
          some bundle
  · right
    have h := paperBundled_valid_fiveWay_of_valid_source
      (ε := ε) (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard
      X W δ hn hfar input source R₀ hdir hvalid hbundle
    dsimp only at h
    exact h
  · left
    obtain ⟨p, hp⟩ := Classical.not_forall.mp hvalid
    refine ⟨p, ?_⟩
    let decoded :=
      paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1) (source p)
    have hp' : ¬ ∃ bundle, decoded = some bundle := by
      simpa [decoded] using hp
    cases hd : decoded with
    | none => simpa [decoded] using hd
    | some bundle => exact (hp' ⟨bundle, hd⟩).elim

/-- If the nearest-codeword decoding `binaryDecodedProofNearest z` of a binary word `z` decodes to
a bundle at every position, then it is the encoding (`paperBundleEncode`) of the bundled oracle
`paperBundledFieldOracle assignment constraint` of some field tables. -/
theorem paperBundled_nearest_hencode_of_valid_source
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
    (input : ImplicitInput n answerBits)
    (z : Fin (n + binaryProofLength answerBits
      (paperBundledProofLength F 1)) → Fin 2)
    (R₀ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsourceValid : ∀ p,
      ∃ bundle : paperBundleAlphabet F
          (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1,
        paperBundleDecode (A := paperBundleAlphabet F
            (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1)
            (Fin.ofBits (binaryDecodedProofNearest z p)) = some bundle)
    (hbundle : Fintype.card (paperBundleAlphabet F
        (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) ≤
      2 ^ answerBits) :
    ∃ assignment : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → (Fin 1 → F) → F,
      ∃ constraint : Fin (5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → Fin 2 → Fin 2 →
          (Fin 1 → F) → F,
        ∀ p : paperBundledOneDimensionalSlot (F := F),
          paperBundleEncode hbundle
              (paperBundledFieldOracle assignment constraint
                (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2))
                (commonTwoIndexLayerPos X)
                ((Fintype.equivFin (Fin 1 → F)).symm p.1)) =
            Fin.ofBits (binaryDecodedProofNearest z p.1) := by
  classical
  have h := paperBundled_valid_corrected_of_valid_source
    (ε := ε) (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard
    X input (fun p => Fin.ofBits (binaryDecodedProofNearest z p)) R₀ hdir hsourceValid hbundle
  dsimp only at h
  rcases h with ⟨bundle, hsource, assignment, constraint, hdecode, hencode, hcase⟩
  refine ⟨assignment, constraint, ?_⟩
  intro p
  have hx := hencode ((Fintype.equivFin (Fin 1 → F)).symm p.1)
  simpa using hx

end

end
end PCP.BGHSV05
