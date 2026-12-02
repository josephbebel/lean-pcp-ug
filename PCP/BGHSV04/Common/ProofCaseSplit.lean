import PCP.BGHSV04.Common.CorrectedTableSplit
import PCP.BGHSV04.Verifier.ProofOracle

/-!
# Proof-oracle case split for Lemma 8.8 on the binary proof

This file carries out the proof-oracle part of the case split in the proof of Lemma 8.8 of
Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan (*Robust PCPs of Proximity*) for the common two-index
verifier, on the flattened binary proof (`commonTwoIndex_binaryProof_invalid_or_corrected_case`).
If some proof symbol does not decode to a field element, the expected weighted distance is at
least `1 / (|A| + 2|F|)`. Otherwise the proof decodes to field assignment and constraint tables,
and either the low-degree test gives expected distance at least `8ε |F| / (|A| + 2|F|)`, or all
tables are `8ε`-close to polynomials of the prescribed degrees. The input prefix and the proof
suffix of the word are kept separate throughout.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

set_option maxHeartbeats 16000000 in
/-- Case split of Lemma 8.8 on the binary proof `proof`, with `A` the algebraic query slot and
`commonDistance` the expected weighted distance of the explicit short-query verifier. Either

* some proof symbol decodes to `none` and `(|A| + 2|F|)⁻¹ ≤ E[commonDistance]`, or
* the proof symbols decode to (and are the encodings of) the bundled oracle of some field tables
  `assignment`, `constraint`, and either `|F| · 8ε ≤ (|A| + 2|F|) · E[commonDistance]`, or every
  assignment table is `8ε`-close to a polynomial of degree at most `assignmentDegree` and every
  constraint table is `8ε`-close to a polynomial of degree at most `constraintDegree`. -/
theorem commonTwoIndex_binaryProof_invalid_or_corrected_case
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
    let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
      fun q => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) q)
    let commonDistanceInvalid : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ :=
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
    ((∃ p : Fin (proofOracleLength F (5 * hX) 1),
        fieldSymbolDecode (F := F)
            (proof (Fin.castLE
              (inputPadded_proofOracleLength_le_common X hXle)
              (Fin.natAdd n p))) = none ∧
        (Fintype.card (algebraicQuerySlot F (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℝ)⁻¹ ≤
          Probability.avg commonDistanceInvalid) ∨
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
            (∃ A : Fin (5 * hX) → MvPolynomial (Fin 1) F,
              ∃ P : Fin (5 * hX) → Fin (1 + 1) → Fin 2 →
                MvPolynomial (Fin 1) F,
                (∀ i, (A i).totalDegree ≤ assignmentDegree) ∧
                (∀ i, relativeDistance (assignment i)
                  (fun x => MvPolynomial.eval x (A i)) < 8 * ε) ∧
                (∀ i j b, (P i j b).totalDegree ≤ constraintDegree ∧
                  relativeDistance (constraint i j b)
                    (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε)))) := by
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
  let inputLocal : Fin n → Fin (2 ^ answerBits) :=
    fun i => word (Fin.castAdd (proofOracleLength F (5 * hX) 1) i)
  let proofLocal : Fin (proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
    fun j => word (Fin.natAdd n j)
  let commonDistanceInvalid : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ :=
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
  rcases binaryProof_unbundle_or_invalid hcard proofLocal with hbad | hvalid
  · left
    rcases hbad with ⟨p, hp⟩
    have hpFull : fieldSymbolDecode (F := F)
        (proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
          (Fin.natAdd n p))) = none := by
      simpa [proofLocal, word] using hp
    refine ⟨p, hpFull, ?_⟩
    have hbound := commonTwoIndex_invalid_avg_ge_explicitWeighted
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard
      X proof R₀ hdir p hpFull
    simpa [commonDistanceInvalid, D, hX, hXle, hXf, hlX, inputPoint, hinj, edgeRule₀, edgeRule₁,
      word, inputLocal, proofLocal] using hbound
  · right
    rcases hvalid with ⟨assignment, constraint, hdecode, hencode⟩
    have hdecodeFull : ∀ x s,
        fieldSymbolDecode (F := F)
            (proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
              (Fin.natAdd n (proofOraclePosition x s)))) =
          some (bundledFieldOracle assignment constraint x s) := by
      intro x s
      simpa [proofLocal, word] using hdecode x s
    have hencodeFull : ∀ x s,
        fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
          proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
            (Fin.natAdd n (proofOraclePosition x s))) := by
      intro x s
      simpa [proofLocal, word] using hencode x s
    refine Exists.intro assignment ?_
    refine Exists.intro constraint ?_
    refine And.intro hdecodeFull ?_
    refine And.intro hencodeFull ?_
    have hsplit := commonTwoIndex_valid_lowDegree_or_correctedTables (ε := ε)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard
      X proof R₀ hdir assignment constraint hencodeFull
    simpa [D, hX, hXle, hXf, hlX, inputPoint, hinj, edgeRule₀, edgeRule₁,
      word, inputLocal, proofLocal] using hsplit

end
end
end PCP.BGHSV04
