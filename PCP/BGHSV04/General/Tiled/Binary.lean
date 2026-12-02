import PCP.BGHSV04.General.Tiled.Verifier
import PCP.BGHSV04.Binary.MixedDistance

/-!
# A compatible accepting mixed word on the tiled general full carrier

The analogue of `bundledPhysicalGeneralSymbolAcceptingCodeRep_nonempty`
(`PCP.BGHSV04.General.FullCarrier.Binary`) for the fixed-width tiled carrier: on every random
string, the tiled symbol-query verifier has a local answer word (Booleans at input queries, bit
strings at proof queries) that it accepts and that has the shape each query target requires.

The word is built as in the repeated case: the algebraic slots take the zero accepting physical
word, the line slots take the zero field bundle, and every tiled input position takes the Boolean
`false`.  The `hinj` hypothesis is not needed, since the tiled carrier is a plain `Fintype`, and the
argument does not involve `rep`.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

/-- A compatible mixed answer has the shape its query target demands: a Boolean for an input
target and a proof symbol for a proof target.  This is the condition `queryCompatible` asks for,
derived from `mixedAnswerCompatible` alone. -/
theorem mixedAnswerCompatible_cases {K proofLen a : ℕ}
    {target : MixedQueryTarget K proofLen} {v : MixedQueryAnswer a} :
    mixedAnswerCompatible target v →
      (match target with
        | Sum.inl _ => ∃ b, v = Sum.inl b
        | Sum.inr _ => ∃ π, v = Sum.inr π) := by
  intro h
  cases target <;> cases v <;> first
    | exact ⟨_, rfl⟩
    | exact (h : False).elim

set_option maxHeartbeats 12000000 in
/-- On every random string `R`, the tiled general full carrier has a mixed-alphabet answer word that
the verifier's local predicate accepts and that is compatible with every query target.  The
algebraic and line slots carry proof-symbol bits, and the zero Proximity witness makes every tiled
input slot the Boolean `false`. -/
theorem bundledPhysicalGeneralSymbolAcceptingCodeTiled_nonempty (w : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (R : GeneralTestRandom F Y l n h pivot) :
    let MV := bundledPhysicalGeneralSymbolQueryVerifierTiled w
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    Set.Nonempty
      {v : Fin (factorialQueryCount
          (bundledPhysicalGeneralFullQueryCountTiled w F h)) → MixedQueryAnswer bundleBits |
        MV.acceptLocal () R v ∧ MV.queryCompatible () R v} := by
  classical
  dsimp
  have hRepeat := bundledPhysicalGeneralFullQuerySlotTiled_repeat_spec w F h
  obtain ⟨physicalView, hphysical⟩ :=
    bundledPhysicalGeneralBinaryAcceptingCode_nonempty hcard pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1
  let proximityView :
      proximityQuerySlotTiled w F →
        Fin (2 ^ bundleBits) := fun q =>
    match q with
    | Sum.inl _ => fieldSymbolEncode hcard (fun _ => (0 : F))
    | Sum.inr _ => binarySymbolEncode hbits 0
  have hproximity :
      bundledPhysicalGeneralProximityAcceptsTiled w basis hh4 hl hK inputPoint hbits degreeBound
        direction pivot R.1.lowLine proximityView := by
    refine ⟨0, by simp, ?_, ?_⟩
    · intro x
      refine ⟨fun _ => (0 : F), fieldSymbolDecode_encode hcard _, by simp⟩
    · intro i x _
      refine ⟨0, ?_, ?_⟩
      · simp [structuredBasisCoordinateValue, binaryFieldValue]
      · simp [proximityView, binarySymbolEncode]
  let localView :
      bundledPhysicalGeneralFullQuerySlotTiled w F h →
        Fin (2 ^ bundleBits) :=
    Sum.elim physicalView proximityView
  have hlocal : bundledPhysicalGeneralFullAcceptsTiled w basis hh4 hl hK inputPoint hbits
      shiftHeight assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer
      edgeFlag edgeNudge edgeRule₀ edgeRule₁ R localView := by
    exact ⟨hphysical, hproximity⟩
  let qLocal : Fin (factorialQueryCount
      (bundledPhysicalGeneralFullQueryCountTiled w F h)) →
        bundledPhysicalGeneralFullQuerySlotTiled w F h := fun q =>
    (bundledPhysicalGeneralFullQuerySlotTiled_equivFin w F h).symm
      ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1)
  let mixedView : Fin (factorialQueryCount
      (bundledPhysicalGeneralFullQueryCountTiled w F h)) →
        MixedQueryAnswer bundleBits := fun q =>
    match qLocal q with
    | Sum.inl s => Sum.inr (symbolBits (localView (Sum.inl s)))
    | Sum.inr (Sum.inl x) => Sum.inr (symbolBits (localView (Sum.inr (Sum.inl x))))
    | Sum.inr (Sum.inr i) => Sum.inl false
  have hdecode (q : Fin (factorialQueryCount
      (bundledPhysicalGeneralFullQueryCountTiled w F h))) :
      mixedSymbolAnswer hbits (mixedView q) = localView (qLocal q) := by
    cases hq : qLocal q with
    | inl s =>
        simpa [mixedView, hq, mixedSymbolAnswer] using
          (ofBits_symbolBits (localView (Sum.inl s)))
    | inr s =>
        cases hs : s with
        | inl x =>
            simpa [mixedView, hq, hs, mixedSymbolAnswer] using
              (ofBits_symbolBits (localView (Sum.inr (Sum.inl x))))
        | inr i =>
            have hlocalInput :
                localView (Sum.inr (Sum.inr i)) = Fin.castLE hbits 0 := by
              rfl
            rw [hlocalInput]
            simp [mixedView, hq, hs, mixedSymbolAnswer, boolSymbol]
  have hcompat (q : Fin (factorialQueryCount
      (bundledPhysicalGeneralFullQueryCountTiled w F h))) :
      mixedAnswerCompatible
        (symbolQueryTarget
          (bundledPhysicalGeneralFullRepeatedPositionTiled w hK direction pivot nodes inputPoint R
            hRepeat q))
        (mixedView q) := by
    have hposition :
        bundledPhysicalGeneralFullRepeatedPositionTiled w hK direction pivot nodes inputPoint R
            hRepeat q =
          bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R
            (qLocal q) := by
      rfl
    rw [hposition]
    cases hq : qLocal q with
    | inl s =>
        simp [bundledPhysicalGeneralFullQueryPositionTiled, hq, mixedView,
          symbolQueryTarget, mixedAnswerCompatible]
    | inr s =>
        cases hs : s with
        | inl x =>
            simp [bundledPhysicalGeneralFullQueryPositionTiled, hq, hs, mixedView,
              symbolQueryTarget, mixedAnswerCompatible]
        | inr i =>
            simp [bundledPhysicalGeneralFullQueryPositionTiled, hq, hs, mixedView,
              symbolQueryTarget, mixedAnswerCompatible]
  refine ⟨mixedView, ?_, ?_⟩
  · constructor
    · exact hcompat
    · refine ⟨localView, hlocal, ?_⟩
      intro q
      simpa [bundledPhysicalGeneralFullRepeatedViewTiled, qLocal] using hdecode q
  · intro q
    rw [show
      (bundledPhysicalGeneralSymbolQueryVerifierTiled w
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint).query
          () R q =
        symbolQueryTarget
          (bundledPhysicalGeneralFullRepeatedPositionTiled w hK direction pivot nodes inputPoint R
            hRepeat q) by rfl]
    exact mixedAnswerCompatible_cases (hcompat q)

end

end
end PCP.BGHSV04
