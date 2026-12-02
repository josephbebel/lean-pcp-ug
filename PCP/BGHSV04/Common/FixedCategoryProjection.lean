import PCP.BGHSV04.Common.WeightedProjection
import PCP.BGHSV04.Common.Binary.Claim85
import PCP.BGHSV04.Claim85.SamplingAssembly
import PCP.BGHSV04.Claim85.InputRepair

/-!
# Per-line input/proof dichotomy for the common two-index verifier

This file proves, for one fixed random line `R` of the common two-index verifier
`commonTwoIndexQueryVerifier` (Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of
Proximity*, Claim 8.5), the case split behind robust soundness. Suppose the line satisfies the
Claim 8.5 local repair event `claim85LocalRepairEvent`. Then the verifier's local view and any
accepting candidate `c` are repetitions of local words `uLocal`, `cLocal` on the short query slot,
and these disagree either on at least a `δ_in - δ_s/324` fraction of the input queries or on at
least an `|F| / (|A| + |F|) · 1/2` fraction of the proof queries
(`commonTwoIndex_goodLine_localCategorySplit`). Weighting the two categories gives a lower bound
on the distance of the repeat-weighted local view from the accepting words
(`commonTwoIndex_goodLine_exactWeightedDistance_ge`).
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

/-- Transporting a filter along an equivalence `S ≃ Fin N` preserves its cardinality. -/
theorem card_filter_equivFin
    {S : Type*} [Fintype S] {N : ℕ} (e : S ≃ Fin N)
    (P : S → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun i : Fin N => P (e.symm i))).card := by
  apply Finset.card_bijective e e.bijective
  intro s
  simp

/-- Per-line category split for the common two-index verifier. On a line `R` satisfying the
Claim 8.5 local repair event, there are local words `uLocal` and `cLocal` on the short query slot
whose repetitions are the verifier's local view and the accepting candidate `c`, and either they
disagree on at least a `inputFarDelta - samplingDelta / 324` fraction of the input queries, or on
at least a `|F| / (|A| + |F|) · 1/2` fraction of the proof queries, where `A` is the algebraic
query slot of the instance. -/
theorem commonTwoIndex_goodLine_localCategorySplit
    {n B f answerBits assignmentDegree constraintDegree degreeBound repairDegree : ℕ}
    {samplingDelta inputFarDelta : ℝ}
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
    (W : ImplicitInput n 1)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (assignment : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (A : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      MvPolynomial (Fin 1) F)
    (c : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
        2 * Fintype.card F)) → MixedQueryAnswer answerBits)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (symbolQueryLift
          (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) X R)
    (hdecode : ∀ x s,
      fieldSymbolDecode (F := F)
        (commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE (inputPadded_proofOracleLength_le_common X
            (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s)))) =
        some (bundledFieldOracle assignment constraint x s))
    (hinputZ : ∀ i, eccBoolToFinTwo (binaryExtractInput z i) = W i)
    (hdegree : degreeBound ≤ repairDegree)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hIpos : 0 < Nat.card (proximityInputSlot direction pivot
      (projectAlgebraicTestRandom
        (h := Fintype.card (Fin (RouteDimension
          (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
        pivot (commonTwoIndexLayerPos X) R).lowLine
      (commonTwoIndexInputPoint basis hBf hB X)))
    (hrepair : claim85LocalRepairEvent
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
              (commonTwoIndexRouteDimension_le X hB |>.trans hBf) A)) direction
          (s.1, s.2.1)) s)
      repairDegree (inputFarDelta - samplingDelta / 324) R.lowLine) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    let inputPoint : Fin n → (Fin (0 + 1) → F) :=
      commonTwoIndexInputPoint basis hBf hB X
    let hinj : Function.Injective inputPoint :=
      commonTwoIndexInputPoint_injective basis hBf hB X
    let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
    let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F
    let hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
      dsimp [N, M, inputPoint, rX]
      exact shortQuerySlot_instance_repeat_to_common hXle
        inputPoint hinj direction pivot rX
    let e := shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
    letI : DecidableEq (Fin (2 ^ answerBits)) := Classical.decEq _
    letI : DecidablePred (fun i : Fin N => localInputTag (e.symm i)) :=
      fun i => Classical.propDecidable _
    letI : DecidablePred (fun i : Fin N => localProofTag (e.symm i)) :=
      fun i => Classical.propDecidable _
    ∃ (uLocal cLocal : Fin N → Fin (2 ^ answerBits)),
      (∀ q, mixedSymbolAnswer hbits
          ((symbolQueryLift
            (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
              (constraintDegree := constraintDegree) (degreeBound := degreeBound)
              basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits).localView
            X (binaryExtractInput z) (binaryDecodedProofNearest z) R q) =
          commonRepeatedView hRepeat uLocal q) ∧
      (∀ q, mixedSymbolAnswer hbits (c q) = commonRepeatedView hRepeat cLocal q) ∧
      (((inputFarDelta - samplingDelta / 324) ≤
        ((Finset.univ.filter (fun i : Fin N =>
          localInputTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter (fun i : Fin N => localInputTag (e.symm i))).card) ∨
      ((Fintype.card F : ℝ) /
          (Fintype.card (algebraicQuerySlot F (5 * hX) 0
            (Fintype.card (Fin hX → ZMod 2))) + Fintype.card F : ℕ) * (1 / 2 : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card)) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  have hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  let Aalg := algebraicQuerySlot F (5 * hX) 0 (Fintype.card (Fin hX → ZMod 2))
  let I := proximityInputSlot direction pivot rX.lowLine inputPoint
  let actual : F → F := fun t =>
    bundledFieldOracle assignment constraint
      (canonicalLinePoint direction pivot rX.lowLine t)
      (assignmentSlot ⟨0, hlX⟩)
  let actualInput : Fin n → Fin 2 := fun i =>
    eccBoolToFinTwo (binaryExtractInput z i)
  let word : I → Fin 2 := fun i => actualInput i.1
  let corrected : I → Fin 2 := fun i =>
    commonTwoIndexCorrectedInputWord basis hh4 X hXf A i.1
  let correctedWord : Fin n → Fin 2 :=
    commonTwoIndexCorrectedInputWord basis hh4 X hXf A
  let p₀ : Polynomial F :=
    canonicalLineRestriction rX.lowLine.2.1 (direction rX.lowLine.1)
      (A ⟨0, hlX⟩)
  let : Fintype I := by
    letI : Finite I := Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := rX.lowLine) (assignmentPoint := inputPoint))
      (proximityInputWitness_injective hinj)
    exact Fintype.ofFinite _
  let : DecidableEq I := Classical.decEq I
  let e : (Aalg ⊕ (F ⊕ I)) ≃ Fin N :=
    shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
  have hIpos' : 0 < Fintype.card I := by
    rw [← Nat.card_eq_fintype_card]
    exact hIpos
  have hdecode' : ∀ x s,
      fieldSymbolDecode (F := F)
        ((Fin.append (fun i => boolSymbol hbits (binaryExtractInput z i))
          (fun i => Fin.ofBits (binaryDecodedProofNearest z i)))
          (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
            (Fin.natAdd n (proofOraclePosition x s)))) =
        some (bundledFieldOracle assignment constraint x s) := by
    intro x s
    simpa [commonTwoIndexDecodedFieldProof] using hdecode x s
  obtain ⟨uLocal, hU, hUField⟩ :=
    commonTwoIndex_mixedLocalView_repeated_field_readback
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      X (binaryExtractInput z) (binaryDecodedProofNearest z) assignment constraint R hdecode'
  have hcand := commonTwoIndex_mixedCandidate_repeated_input_readback
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    X R c hc
  rcases hcand with ⟨cLocal, hcand⟩
  rcases hcand with ⟨_pCandidate, hcand⟩
  rcases hcand with ⟨haccept, hcand⟩
  rcases hcand with ⟨_hCandidateInput, hCDecode⟩
  let source : Aalg ⊕ (F ⊕ I) → Fin (2 ^ answerBits) :=
    fun s => uLocal (e s)
  let candidate : Aalg ⊕ (F ⊕ I) → Fin (2 ^ answerBits) :=
    fun s => cLocal (e s)
  rcases haccept with ⟨_, hproximity⟩
  rcases hproximity with ⟨p, hpdeg, hpfield, hpinput⟩
  have hsourceField : ∀ t : F,
      fieldSymbolDecode (F := F) (source (Sum.inr (Sum.inl t))) = some (actual t) := by
    intro t
    change fieldSymbolDecode (F := F) (uLocal (e (Sum.inr (Sum.inl t)))) =
      some (bundledFieldOracle assignment constraint
        (canonicalLinePoint direction pivot rX.lowLine t) (assignmentSlot ⟨0, hlX⟩))
    exact hUField t
  have hcandidateField : ∀ t : F,
      fieldSymbolDecode (F := F) (candidate (Sum.inr (Sum.inl t))) = some (p.eval t) := by
    intro t
    change fieldSymbolDecode (F := F) (cLocal (e (Sum.inr (Sum.inl t)))) = some (p.eval t)
    exact hpfield t
  have hsourceInput : ∀ i : I,
      source (Sum.inr (Sum.inr i)) = binarySymbolEncode hbits (word i) := by
    intro i
    let proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits) :=
      Fin.append (fun j => boolSymbol hbits (binaryExtractInput z j))
        (fun j => Fin.ofBits (binaryDecodedProofNearest z j))
    let s : Aalg ⊕ (F ⊕ I) :=
      Sum.inr (Sum.inr i)
    let j : Fin (factorialQueryRepeat M N) :=
      ⟨0, by
        have hQ : 0 < factorialQueryCount M := by
          dsimp [factorialQueryCount]
          exact Nat.factorial_pos _
        have hprod : 0 < N * factorialQueryRepeat M N := by
          rw [hRepeat]
          exact hQ
        exact Nat.pos_of_mul_pos_left hprod⟩
    let q : Fin (factorialQueryCount M) :=
      Fin.cast hRepeat (finProdFinEquiv (e s, j))
    let qLocal : Aalg ⊕ (F ⊕ I) :=
      commonTwoIndexQuerySlot basis hBf hB direction pivot X R q
    have hlocal := commonRepeatedView_local_decode_at hRepeat e uLocal
      (fun q => mixedSymbolAnswer hbits
        ((symbolQueryLift
          (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
            (constraintDegree := constraintDegree) (degreeBound := degreeBound)
            basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits).localView
          X (binaryExtractInput z) (binaryDecodedProofNearest z) R q))
      hU s j
    have hview := symbolQueryLift_localView_eq
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
      X (binaryExtractInput z) (binaryDecodedProofNearest z) R
    have hqLocal : qLocal = s := by
      change e.symm ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) = s
      dsimp [q]
      have hfst :
          (finProdFinEquiv.symm (finProdFinEquiv (e s, j))).1 = e s := by
        simp
      rw [hfst, e.symm_apply_apply]
    have hquery :
        commonTwoIndexQueryPosition basis hBf hB direction pivot X R q =
          Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
            (shortQueryPositionOfRandom hlX inputPoint direction pivot
              (structuredHNodes basis hXf)
              (fun j => wrappedDeBruijnLayerSuccessor hlX j)
              (fun _ x => x)
              (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
                (by omega) j.1 x) rX qLocal) := by
      have hquery' := commonTwoIndexQueryPosition_eq_local basis hBf hB direction pivot X R q
      simpa [D, hX, hXle, hXf, hlX, rX, inputPoint, hinj, N, M, hRepeat,
        e, q, qLocal] using hquery'
    rw [hqLocal] at hquery
    have hsource :
        mixedSymbolAnswer hbits
            ((symbolQueryLift
              (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
                (constraintDegree := constraintDegree) (degreeBound := degreeBound)
                basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits).localView
              X (binaryExtractInput z) (binaryDecodedProofNearest z) R q) =
          boolSymbol hbits (binaryExtractInput z i.1) := by
      calc
        mixedSymbolAnswer hbits
            ((symbolQueryLift
              (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
                (constraintDegree := constraintDegree) (degreeBound := degreeBound)
                basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits).localView
              X (binaryExtractInput z) (binaryDecodedProofNearest z) R q) =
            (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
              (constraintDegree := constraintDegree) (degreeBound := degreeBound)
              basis hh4 hBf hB hGateCardCommon hbits direction pivot).localView
              X proof R q := congrFun hview q
        _ = proof (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q) := by
          simp only [PCP.QueryPCPVerifier.localView,
            commonTwoIndexQueryVerifier]
        _ = proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
            (shortQueryPositionOfRandom hlX inputPoint direction pivot
              (structuredHNodes basis hXf)
              (fun j => wrappedDeBruijnLayerSuccessor hlX j)
              (fun _ x => x)
              (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
                (by omega) j.1 x) rX s)) := by
            rw [hquery]
        _ = boolSymbol hbits (binaryExtractInput z i.1) := by
          simp only [proof, s, shortQueryPositionOfRandom, proximityQueryPosition]
          have hcast :
              Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
                  (Fin.castAdd (proofOracleLength F (5 * hX) 1) i.1) =
                Fin.castAdd (proofOracleLength F (5 * B) 1) i.1 := by
            rfl
          rw [hcast, Fin.append_left]
    have hbool :
        boolSymbol hbits (binaryExtractInput z i.1) =
          binarySymbolEncode hbits (actualInput i.1) := by
      simp [actualInput, binarySymbolEncode, boolSymbol, eccBoolToFinTwo]
    rw [hsource] at hlocal
    rw [hbool] at hlocal
    change uLocal (e (Sum.inr (Sum.inr i))) =
      binarySymbolEncode hbits (actualInput i.1)
    exact hlocal.symm
  have hcorrected : ∀ i : I, ∀ t : F,
      inputPoint i.1 = canonicalLinePoint direction pivot rX.lowLine t →
      corrected i =
        if zmodTwoToBool (basis.repr (p₀.eval t) ⟨2, by omega⟩)
        then 1 else 0 := by
    intro i t hpoint
    simpa [corrected, p₀, D, hX, hXle, hXf, hlX, rX,
      projectAlgebraicTestRandom] using
      (commonTwoIndexCorrectedInputWord_eq_canonicalLineRestriction_on_inputSlot
        basis hh4 hBf hB X direction pivot rX.lowLine A i t hpoint)
  have hencode : Function.Injective (binarySymbolEncode hbits) := by
    intro x y hxy
    exact Fin.castLE_injective hbits hxy
  have hwordW : actualInput = W := by
    funext i
    exact hinputZ i
  have hrepair' :
      (p = p₀ → (inputFarDelta - samplingDelta / 324) ≤
        ((Finset.univ.filter (fun i : I => word i ≠ corrected i)).card : ℝ) /
          Fintype.card I) ∧
      (p ≠ p₀ → (1 / 2 : ℝ) ≤ relativeDistance actual (fun t => p.eval t)) := by
    have hpdeg' : p.natDegree ≤ repairDegree := hpdeg.trans hdegree
    have hline := hrepair p hpdeg'
    constructor
    · intro hp0
      have hinput := hline.1 hp0
      rw [← hwordW] at hinput
      have heq := relativeDistance_inputRestriction_eq_claim85InputRepairDistance
        rX.lowLine (hdir rX.lowLine) inputPoint hinj actualInput correctedWord
      calc
        inputFarDelta - samplingDelta / 324 ≤
            claim85InputRepairDistance
              (fun s : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
                finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
                  (s.1, s.2.1))
              (fun s : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
                finiteFieldLineEventDensity
                  (inputMismatchEvent inputPoint actualInput correctedWord)
                  direction (s.1, s.2.1)) rX.lowLine := by
          simpa [actualInput, correctedWord, corrected, inputPoint, rX, p₀,
            projectAlgebraicTestRandom] using hinput
        _ = relativeDistance (fun i : I => word i) (fun i : I => corrected i) := by
          simpa [word, actualInput, corrected, correctedWord] using heq.symm
        _ = ((Finset.univ.filter (fun i : I => word i ≠ corrected i)).card : ℝ) /
            Fintype.card I := by
          simp [relativeDistance, hammingDistance]
    · intro hpne
      simpa [actual, rX, projectAlgebraicTestRandom, p₀] using (hline.2 hpne)
  have hcorrectedWord : ∀ i : I, ∀ t : F,
      inputPoint i.1 = canonicalLinePoint direction pivot rX.lowLine t →
      correctedWord i.1 =
        if zmodTwoToBool (basis.repr (p₀.eval t) ⟨2, by omega⟩)
        then 1 else 0 := by
    intro i t hpoint
    exact hcorrected i t hpoint
  have hcandidateInput : p = p₀ → ∀ i : I,
      candidate (Sum.inr (Sum.inr i)) = binarySymbolEncode hbits (corrected i) := by
    intro hp0 i
    change cLocal
        ((shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX)
          (Sum.inr (Sum.inr i))) = binarySymbolEncode hbits (corrected i)
    have hi := commonTwoIndex_candidateInputReadback_eq_corrected
      basis hh4 hBf hB hbits direction pivot X A correctedWord R
      hcorrectedWord cLocal p hpinput i (proximityInputWitness i) ?_ hp0
    · simpa [e, corrected, correctedWord] using hi
    · exact Classical.choose_spec i.2
  let : DecidablePred (fun s : Aalg ⊕ (F ⊕ I) =>
      localInputTag s ∧ uLocal (e s) ≠ cLocal (e s)) :=
    fun s => Classical.propDecidable _
  let : DecidablePred (fun s : Aalg ⊕ (F ⊕ I) => localInputTag s) :=
    fun s => Classical.propDecidable _
  let : DecidablePred (fun s : Aalg ⊕ (F ⊕ I) =>
      localProofTag s ∧ uLocal (e s) ≠ cLocal (e s)) :=
    fun s => Classical.propDecidable _
  let : DecidablePred (fun s : Aalg ⊕ (F ⊕ I) => localProofTag s) :=
    fun s => Classical.propDecidable _
  have hsplitLocal :
      ((inputFarDelta - samplingDelta / 324) ≤
        ((Finset.univ.filter (fun s : Aalg ⊕ (F ⊕ I) =>
          localInputTag s ∧ uLocal (e s) ≠ cLocal (e s))).card : ℝ) /
          (Finset.univ.filter (fun s : Aalg ⊕ (F ⊕ I) =>
            localInputTag s)).card) ∨
      ((Fintype.card F : ℝ) /
          (Fintype.card Aalg + Fintype.card F : ℕ) * (1 / 2 : ℝ) ≤
        ((Finset.univ.filter (fun s : Aalg ⊕ (F ⊕ I) =>
          localProofTag s ∧ uLocal (e s) ≠ cLocal (e s))).card : ℝ) /
          (Finset.univ.filter (fun s : Aalg ⊕ (F ⊕ I) =>
            localProofTag s)).card) := by
    simpa only [source, candidate] using
      (localValidSource_claim85CategorySplit hcard source candidate
        (binarySymbolEncode hbits) hencode actual p p₀ word corrected
        (inputFarDelta - samplingDelta / 324) hsourceField hcandidateField hsourceInput
        hcandidateInput hIpos' hrepair')
  have hInputNum :
      (Finset.univ.filter (fun s : Aalg ⊕ (F ⊕ I) =>
        localInputTag s ∧ uLocal (e s) ≠ cLocal (e s))).card =
      (Finset.univ.filter (fun i : Fin N =>
        localInputTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card := by
    simpa only [Equiv.apply_symm_apply] using
      (card_filter_equivFin e (fun s : Aalg ⊕ (F ⊕ I) =>
        localInputTag s ∧ uLocal (e s) ≠ cLocal (e s)))
  have hInputDen :
      (Finset.univ.filter (fun s : Aalg ⊕ (F ⊕ I) => localInputTag s)).card =
      (Finset.univ.filter (fun i : Fin N => localInputTag (e.symm i))).card := by
    exact card_filter_equivFin e (fun s : Aalg ⊕ (F ⊕ I) => localInputTag s)
  have hProofNum :
      (Finset.univ.filter (fun s : Aalg ⊕ (F ⊕ I) =>
        localProofTag s ∧ uLocal (e s) ≠ cLocal (e s))).card =
      (Finset.univ.filter (fun i : Fin N =>
        localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card := by
    simpa only [Equiv.apply_symm_apply] using
      (card_filter_equivFin e (fun s : Aalg ⊕ (F ⊕ I) =>
        localProofTag s ∧ uLocal (e s) ≠ cLocal (e s)))
  have hProofDen :
      (Finset.univ.filter (fun s : Aalg ⊕ (F ⊕ I) => localProofTag s)).card =
      (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card := by
    exact card_filter_equivFin e (fun s : Aalg ⊕ (F ⊕ I) => localProofTag s)
  have hsplitFin :
      ((inputFarDelta - samplingDelta / 324) ≤
        ((Finset.univ.filter (fun i : Fin N =>
          localInputTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter (fun i : Fin N => localInputTag (e.symm i))).card) ∨
      ((Fintype.card F : ℝ) /
          (Fintype.card Aalg + Fintype.card F : ℕ) * (1 / 2 : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card) := by
    rw [hInputNum] at hsplitLocal
    rw [hInputDen] at hsplitLocal
    rw [hProofNum] at hsplitLocal
    rw [hProofDen] at hsplitLocal
    exact hsplitLocal
  have hsplitFin' := hsplitFin
  dsimp [e] at hsplitFin'
  have hcanonical :
      shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX =
        shortQuerySlotOfRandom_equivFin
          (commonTwoIndexInputPoint basis hBf hB X)
          (commonTwoIndexInputPoint_injective basis hBf hB X)
          direction pivot
          (projectAlgebraicTestRandom
            (h := Fintype.card (Fin (RouteDimension D) → ZMod 2))
            pivot (commonTwoIndexLayerPos X) R) := by
    simp [rX, inputPoint]
  exact ⟨uLocal, cLocal, ⟨hU, ⟨hCDecode, by
    convert hsplitFin' using 1 <;>
      simp [hcanonical, Aalg, D, hX, rX, inputPoint, N] <;>
      rfl⟩⟩⟩

/-- Weighted distance bound on a good line: if the accepting candidates are nonempty and the line
satisfies the Claim 8.5 local repair event, the repeat-weighted local view is at relative distance
at least
`min (wP · |F| / (|A| + |F|) · 1/2) (wI · (inputFarDelta - samplingDelta / 324))`
from the words the weighted verifier accepts, where `wP` and `wI` are the fractions of weighted
queries that are proof queries (`weightedProofCarrier`) and input queries
(`weightedInputCarrier`). -/
theorem commonTwoIndex_goodLine_exactWeightedDistance_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound repairDegree
      inputRepeat proofRepeat : ℕ}
    {samplingDelta inputFarDelta : ℝ}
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
    (hn : 0 < n)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (assignment : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (A : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      MvPolynomial (Fin 1) F)
    (hdecode : ∀ x s,
      fieldSymbolDecode (F := F)
        (commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE (inputPadded_proofOracleLength_le_common X
            (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s)))) =
        some (bundledFieldOracle assignment constraint x s))
    (hinputZ : ∀ i, eccBoolToFinTwo (binaryExtractInput z i) = W i)
    (hdegree : degreeBound ≤ repairDegree)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hIpos : 0 < Nat.card (proximityInputSlot direction pivot
      (projectAlgebraicTestRandom
        (h := Fintype.card (Fin (RouteDimension
          (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
        pivot (commonTwoIndexLayerPos X) R).lowLine
      (commonTwoIndexInputPoint basis hBf hB X)))
    (hrepair : claim85LocalRepairEvent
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
              (commonTwoIndexRouteDimension_le X hB |>.trans hBf) A)) direction
          (s.1, s.2.1)) s)
      repairDegree (inputFarDelta - samplingDelta / 324) R.lowLine)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hCandidates : (exactWeightedAcceptingBaseCandidates
      (symbolQueryLift
        (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) X R).Nonempty) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F
    let Aalg := algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    min
        (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) /
          (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
          ((Fintype.card F : ℝ) / (Fintype.card Aalg + Fintype.card F) * (1 / 2 : ℝ)))
        (((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) /
          (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
          (inputFarDelta - samplingDelta / 324)) ≤
      RobustLTC.distanceToCode
        {w | exactWeightedAcceptLocal V hn
          (by
            rw [proofOracleLength_eq]
            have hBpos : 0 < B := by
              exact lt_of_lt_of_le
                (Nat.clog_pos (by omega) (by omega)) hB
            positivity)
          hInput hProof X R w}
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R)) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let Aalg := algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2))
  let I := proximityInputSlot direction pivot rX.lowLine inputPoint
  let : Fintype I := by
    letI : Finite I := Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := rX.lowLine) (assignmentPoint := inputPoint))
      (proximityInputWitness_injective hinj)
    exact Fintype.ofFinite _
  let : DecidableEq I := Classical.decEq I
  let : DecidableEq Aalg := Classical.decEq Aalg
  let S := Aalg ⊕ (F ⊕ I)
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  let e : S ≃ Fin N :=
    shortQuerySlotOfRandom_equivFin
      (commonTwoIndexInputPoint basis hBf hB X)
      (commonTwoIndexInputPoint_injective basis hBf hB X)
      direction pivot (projectAlgebraicTestRandom pivot (commonTwoIndexLayerPos X) R)
  let QV := commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  have hQ : 0 < factorialQueryCount M := by
    dsimp [factorialQueryCount]
    exact Nat.factorial_pos _
  have hprod : 0 < N * factorialQueryRepeat M N := by
    rw [hRepeat]
    exact hQ
  have ht : 0 < factorialQueryRepeat M N :=
    Nat.pos_of_mul_pos_left hprod
  have hN : 0 < N := Nat.pos_of_mul_pos_right hprod
  have hBpos : 0 < B := by
    exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
  have hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
    rw [proofOracleLength_eq]
    have hF : 0 < Fintype.card F := Fintype.card_pos
    positivity
  have hIpos' : 0 < Nat.card I := by
    simpa [I, rX, inputPoint] using hIpos
  have hIcard : 0 < (weightedInputCarrier
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R).card := by
    have hcard := commonTwoIndex_weightedInputCarrier_card
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hBf hB hGateCardCommon hbits direction pivot X R
    rw [hcard]
    have hF : 0 < Fintype.card F := Fintype.card_pos
    have hI : 0 < Nat.card (proximityInputSlot direction pivot rX.lowLine inputPoint) := by
      simpa [rX, inputPoint] using hIpos
    positivity
  have hPcard : 0 < (weightedProofCarrier
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R).card := by
    have hcard := commonTwoIndex_weightedProofCarrier_card
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hBf hB hGateCardCommon hbits direction pivot X R
    rw [hcard]
    have hF : 0 < Fintype.card F := Fintype.card_pos
    positivity
  have hC : Set.Nonempty {c | V.acceptLocal X R c ∧ V.queryCompatible X R c} := by
    rcases hCandidates with ⟨c, hc⟩
    exact ⟨c, by simpa [V, exactWeightedAcceptingBaseCandidates] using hc⟩
  apply exactWeightedDistanceToAccept_ge_of_separate_relative_distances
    (V := V) hQ hn hProofLen hInput hProof X R
      (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R)
  · intro c hacc hcompat
    have hc : c ∈ exactWeightedAcceptingBaseCandidates V X R := by
      simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨hacc, hcompat⟩
    obtain ⟨uLocal, cLocal, ⟨hU, ⟨hCDecode, hsplitFin⟩⟩⟩ :=
      commonTwoIndex_goodLine_localCategorySplit
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (repairDegree := repairDegree)
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot hcard X W z R
        assignment constraint A c hc hdecode hinputZ hdegree hdir hIpos hrepair
    let QV := commonTwoIndexQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    let MV := symbolQueryLift QV hbits
    let P : Fin N → Prop := fun i => localProofTag (e.symm i)
    let PI : Fin N → Prop := fun i => localInputTag (e.symm i)
    let : DecidablePred P := fun i => Classical.propDecidable _
    let : DecidablePred PI := fun i => Classical.propDecidable _
    have hPtag : ∀ q, mixedQueryTargetIsProof
        (symbolQueryTarget (QV.query X R q)) ↔
          P (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
      intro q
      have hqLocal :
          commonTwoIndexQuerySlot basis hBf hB direction pivot X R q =
            e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
        rfl
      have htag := commonTwoIndex_queryTarget_isProof_iff
        basis hBf hB direction pivot X R q
      rw [hqLocal] at htag
      change mixedQueryTargetIsProof
          (symbolQueryTarget (QV.query X R q)) ↔
        localProofTag (e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) at htag
      exact htag
    have hItag : ∀ q, mixedQueryTargetIsInput
        (symbolQueryTarget (QV.query X R q)) ↔
          PI (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
      intro q
      have hqLocal :
          commonTwoIndexQuerySlot basis hBf hB direction pivot X R q =
            e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
        rfl
      have htag := commonTwoIndex_queryTarget_isInput_iff
        basis hBf hB direction pivot X R q
      rw [hqLocal] at htag
      change mixedQueryTargetIsInput
          (symbolQueryTarget (QV.query X R q)) ↔
        localInputTag (e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) at htag
      exact htag
    have hUCompat : ∀ q, mixedAnswerCompatible
        (symbolQueryTarget (QV.query X R q))
        (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R q) := by
      intro q
      exact symbolQueryLift_localView_compatible QV hbits X
        (binaryExtractInput z) (binaryDecodedProofNearest z) R q
    have hCCompat : ∀ q, mixedAnswerCompatible
        (symbolQueryTarget (QV.query X R q)) (c q) := by
      have hacc' := hacc
      change (∀ q, mixedAnswerCompatible
        (symbolQueryTarget (QV.query X R q)) (c q)) ∧ _ at hacc'
      exact hacc'.1
    have hUDecode' : ∀ q, mixedSymbolAnswer hbits
        (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R q) =
          uLocal (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
      intro q
      simpa only [V, commonRepeatedView] using hU q
    have hCDecode' : ∀ q, mixedSymbolAnswer hbits (c q) =
        cLocal (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
      intro q
      simpa only [S, commonRepeatedView] using hCDecode q
    have hPcardLocal : 0 < (Finset.univ.filter P).card := by
      let s : S := Sum.inl (Sum.inl (Sum.inl ⟨⟨0, hlX⟩, 0⟩))
      have hs : localProofTag s := by
        simp [s, localProofTag]
      have hPes : P (e s) := by
        change localProofTag (e.symm (e s))
        rw [e.symm_apply_apply]
        exact hs
      apply Finset.card_pos.mpr
      exact ⟨e s, by simp [hPes]⟩
    have hPIcardLocal : 0 < (Finset.univ.filter PI).card := by
      have hInonempty : Nonempty I := (Nat.card_pos_iff.mp hIpos').1
      let i : I := Classical.choice hInonempty
      let s : S := Sum.inr (Sum.inr i)
      have hs : localInputTag s := by
        simp [s, localInputTag]
      have hPIs : PI (e s) := by
        change localInputTag (e.symm (e s))
        rw [e.symm_apply_apply]
        exact hs
      apply Finset.card_pos.mpr
      exact ⟨e s, by simp [hPIs]⟩
    have hProofEq : weightedProofRelativeDistance
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        MV X R (MV.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) c =
          ((Finset.univ.filter (fun i : Fin N =>
            P i ∧ uLocal i ≠ cLocal i)).card : ℝ) /
            (Finset.univ.filter P).card := by
      apply weightedProofRelativeDistance_eq_local_repeated
        (X := CircuitValueInput n)
        (Rand := AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
        (K := n) (proofLen := proofOracleLength F (5 * B) 1)
        (a := answerBits) (queryCount := factorialQueryCount M)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        (N := N) (t := factorialQueryRepeat M N)
        (V := MV) (x := X) (R := R) (P := P)
        (T := fun q => symbolQueryTarget (QV.query X R q))
        hRepeat (fun _ => rfl) hPtag ht hProof hbits
          (MV.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R)
          c uLocal cLocal
        hUCompat hCCompat hUDecode' hCDecode' hPcardLocal
    have hInputEq : weightedInputRelativeDistance
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        MV X R (MV.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R) c =
          ((Finset.univ.filter (fun i : Fin N =>
            PI i ∧ uLocal i ≠ cLocal i)).card : ℝ) /
            (Finset.univ.filter PI).card := by
      apply weightedInputRelativeDistance_eq_local_repeated
        (X := CircuitValueInput n)
        (Rand := AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
        (K := n) (proofLen := proofOracleLength F (5 * B) 1)
        (a := answerBits) (queryCount := factorialQueryCount M)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        (N := N) (t := factorialQueryRepeat M N)
        (V := MV) (x := X) (R := R) (P := PI)
        (T := fun q => symbolQueryTarget (QV.query X R q))
        hRepeat (fun _ => rfl) hItag ht hInput hbits
          (MV.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R)
          c uLocal cLocal
        hUCompat hCCompat hUDecode' hCDecode' hPIcardLocal
    rcases hsplitFin with hinput | hproof
    · right
      rw [hInputEq]
      convert hinput using 1
      simp [PI, e]
      congr 1
    · left
      rw [hProofEq]
      convert hproof using 1 <;>
        simp [P, e, Nat.cast_add]
      congr 1
  · exact hIcard
  · exact hPcard
  · exact hC

end

end
end PCP.BGHSV04
