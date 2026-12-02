import PCP.HarshaSudan.Encoded.APPrimeSource.Context
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierCompactContext
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierCompactDecision
import PCP.HarshaSudan.Encoded.VerifierSource.FullAccept
import PCP.HarshaSudan.Encoded.VerifierSource.PredicateRows

/-!
# The verifier's decision from a compact context

The verdict of the three-prover verifier `sourceHSFullAcceptProgram` on `wirePair source (wirePair tape
answers)` factors through a short context word computed from `source` and `tape` alone
(`sourceHSContextProgram`): `hsContextDecisionProgram` reads only the context and the answers and
returns the same verdict on every input (`sourceHSContextProgram_factor`). The length of the context
is bounded without any term in the source or tape length (`sourceHSContextProgram_length_le`).
This context is what the decision circuits fix as constant inputs before the answers are read.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open PCP.HarshaSudan UniqueGames.DKKMS

/-- The part of the verifier's computation on `wirePair source tape` that does not depend on the
answers: the off-grid flag, the field modulus and control data, the exact and padded answer widths,
the coordinates sampled from the tape, and the constraint data of the `GapPCS` instance at the
sampled node rank (`sourceGapPCSContextProgram`). It contains neither the source nor the tape. -/
noncomputable def sourceHSContextProgram (C scale u : ℕ)
    (z : List Bool) : List Bool :=
  let source := wirePairPrefix z
  let tape := wirePairSuffix z
  let graph := graphSourceSearchInput C scale u (wirePair source [])
  let outer := wirePairPrefix (wirePairPrefix (wirePairPrefix graph))
  let m := List.replicate
    ((sourceMMProgram C scale (sourceSizeRuler source)).length + 3) false
  let N := sourceHSGridRuler C source
  let offGrid := offGridProgram
    (wirePair (wirePair outer (wirePair m (wirePair N tape))) (List.replicate scale false))
  let controls := sourceHSControlProgram C scale source
  let exactWidth := sourceHSAnswerWidthProgram C scale u false source
  let paddedWidth := sourceHSAnswerWidthProgram C scale u true source
  let coords := hsSampleCoordinatesProgram scale (wirePair outer (wirePair m tape))
  let rank := sourceMIPTailRankProgram C scale u z
  let constraint := sourceGapPCSContextProgram C scale u (wirePair source rank)
  wirePair offGrid (wirePair (wirePair outer controls)
    (wirePair (wirePair exactWidth paddedWidth) (wirePair coords constraint)))

/-- The verifier's verdict on `wirePair context answers`: when the off-grid flag of the context is set
it accepts exactly when both the consistency check (`hsConsistencyProgram`) and the third check
(`gapPCSContextProgram` on the variety node values) pass; otherwise it accepts. -/
def hsContextDecisionProgram (scale : ℕ) (z : List Bool) : List Bool :=
  let context := wirePairPrefix z
  let answers := wirePairSuffix z
  let rest := wirePairSuffix context
  let geometry := wirePairPrefix rest
  let outer := wirePairPrefix geometry
  let controls := wirePairSuffix geometry
  let d := wirePairPrefix controls
  let N := wirePairPrefix (wirePairSuffix controls)
  let q := wirePairSuffix (wirePairSuffix controls)
  let payload := wirePairSuffix rest
  let widths := wirePairPrefix payload
  let more := wirePairSuffix payload
  let coords := wirePairPrefix more
  let constraint := wirePairSuffix more
  let raw := hsAnswerPrefixProgram
    (wirePair (wirePairPrefix widths) (wirePair (wirePairSuffix widths) answers))
  let consistency := hsConsistencyProgram scale
    (wirePair outer (wirePair d (wirePair N
      (wirePair (wirePairPrefix coords) (wirePair (wirePairSuffix coords) raw)))))
  let budget := hsAnswerWidthProgram scale (wirePair outer (wirePair d N))
  let rawThird := frontierFieldSlot budget.length raw 2
  let batch := hsRawVarietyNodeBatchProgram scale
    (wirePair outer (wirePair (List.replicate (scale * N.length * d.length) false)
      (wirePair (List.replicate N.length true)
        (wirePair (List.replicate q.length true) rawThird))))
  let third := gapPCSContextProgram (wirePair constraint batch)
  joinSourceHSChecks (wirePairPrefix context) consistency third

theorem frontierHSCoordinates_consistency (r : ℕ) (lower tape answers : List Bool)
    (m degree size : ℕ) :
    let coords := hsSampleCoordinatesProgram r (wirePair lower (wirePair (List.replicate m false) tape))
    frontierHSCoordinateConsistency r lower (wirePairPrefix coords) (wirePairSuffix coords) answers degree size =
      frontierHSTapeConsistency r lower tape answers m degree size := by
  simp only [hsSampleCoordinatesProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
    frontierHSTapeConsistency, frontierHSSampleCoordinates, frontierHSCoordinateConsistency]

theorem frontierHSContext_answerPrefix (C scale u : ℕ) (source answers : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    hsAnswerPrefixProgram (wirePair (sourceHSAnswerWidthProgram C scale u false source)
      (wirePair (List.replicate (frontierHSPaddedAnswerWidth C scale u source) false) answers)) =
      frontierHSAnswerPrefix C scale u source answers := by
  rw [frontierHSAnswerPrefix_eq_legacy C scale u source answers he hu hc]
  simp only [sourceHSAnswerPrefixProgram, hsAnswerPrefixProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    frontierFieldSlot, List.length_replicate, frontierHSPaddedAnswerWidth_eq_source]

/-- The compact packet preserves the tape consistency test and supplies the selected GapPCS data
at exactly the rank read by the full Frontier verifier. -/
theorem frontierHSContextDecision_on_context (C scale u : ℕ) (source tape answers : List Bool) :
    let outer := (frontierSourceGraphGeometry C scale u source).1
    let m := frontierSourceMM C scale (frontierTotalSourceSize source) + 3
    let controls := sourceHSControlProgram C scale source
    let d := (wirePairPrefix controls).length
    let N := (wirePairPrefix (wirePairSuffix controls)).length
    let q := (wirePairSuffix (wirePairSuffix controls)).length
    let raw := hsAnswerPrefixProgram (wirePair (sourceHSAnswerWidthProgram C scale u false source)
      (wirePair (List.replicate (frontierHSPaddedAnswerWidth C scale u source) false) answers))
    let batch := frontierHSRawVarietyNodeBatch scale outer
      (frontierFieldSlot (hsAnswerBitBudget outer.length scale d N) raw 2)
      (scale * N * d) N q
    frontierHSContextDecision scale (frontierHSContext C scale u source tape) answers =
      if frontierOffGrid outer.length m (sourceHSGridRuler C source).length scale tape then
        frontierHSTapeConsistency scale outer tape raw m d N &&
        frontierGapPCSContextDecision
          (frontierSourceGapPCSContext C scale u source (frontierSourceMIPTailRank C scale u source tape))
          batch
      else true := by
  have hcoords (outer : List Bool) (m : ℕ) :
      frontierSampleCoordinates scale outer.length m tape =
        hsSampleCoordinatesProgram scale (wirePair outer (wirePair (List.replicate m false) tape)) := by
    simp [frontierSampleCoordinates, hsSampleCoordinatesProgram]
  simp only [frontierHSContextDecision, frontierHSContext, frontierHSControlPacket_eq_source,
    frontierHSGridSize_eq_length, frontierHSExactAnswerWidth_eq_source, hcoords, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    frontierAnswerPrefixes, hsAnswerPrefixProgram, frontierFieldSlot,
    List.getElem?_cons_zero, Option.getD_some, frontierHSCoordinates_consistency,
    frontierFieldSlot, Nat.mul_comm]

theorem frontierHSContextDecision_selected (C scale u : ℕ) (source tape answers : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    let outer := (frontierSourceModuli C scale u source).1
    let m := frontierSourceMM C scale (frontierTotalSourceSize source) + 3
    let ctrl := frontierHSControl C scale source
    let raw := frontierHSAnswerPrefix C scale u source answers
    let batch := frontierHSRawVarietyNodeBatch scale outer
      (frontierFieldSlot (hsAnswerBitBudget outer.length scale ctrl.1 ctrl.2.1) raw 2)
      (scale * ctrl.2.1 * ctrl.1) ctrl.2.1 ctrl.2.2
    frontierHSContextDecision scale (frontierHSContext C scale u source tape) answers =
      if frontierOffGrid outer.length m (sourceHSGridRuler C source).length scale tape then
        frontierSourceHSConsistency C scale u source tape raw &&
        frontierGapPCSContextDecision
          (frontierSourceGapPCSContext C scale u source (frontierSourceMIPTailRank C scale u source tape))
          batch
      else true := by
  rw [frontierHSContextDecision_on_context]
  dsimp only
  rw [frontierHSContext_answerPrefix C scale u source answers he hu hc]
  simp only [frontierSourceHSConsistency, frontierSourceGraphGeometry,
    frontierHSControl_eq_legacy C scale source hc]
  rfl

theorem frontierHSContextDecision_eq_fullAccept (C scale u : ℕ)
    (source tape answers : List Bool) (mm e : ℕ)
    (hmm : mm = Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
      (scale * Nat.clog 2 (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale) :
    frontierHSContextDecision scale (frontierHSContext C scale u source tape) answers =
      frontierHSFullAccept C scale u source tape answers := by
  have hE : frontierSourceE C scale (frontierTotalSourceSize source) = e := by
    simp only [frontierSourceE, frontierSourceMM, frontierTotalSourceSize_eq_decode, ← hmm, ← he]
  exact frontierHSContextDecision_eq_fullAccept_of_schedule C scale u source tape answers
    (hE ▸ hepos) (hE ▸ sourceCapProgram_covers C scale e source hroute)

attribute [local irreducible] graphSourceSearchInput sourceMMProgram
  sourceHSGridRuler sourceHSControlProgram sourceHSAnswerWidthProgram
  hsSampleCoordinatesProgram sourceMIPTailRankProgram sourceGapPCSContextProgram
  offGridProgram hsAnswerPrefixProgram hsConsistencyProgram hsAnswerWidthProgram
  hsRawVarietyNodeBatchProgram gapPCSContextProgram

/-- `hsContextDecisionProgram` applied to the context of `wirePair source tape` and to `answers` equals
`sourceHSFullAcceptProgram` on `wirePair source (wirePair tape answers)`, for all words, well formed or
not. -/
theorem sourceHSContextProgram_factor (C scale u : ℕ)
    (source tape answers : List Bool) :
    hsContextDecisionProgram scale
      (wirePair (sourceHSContextProgram C scale u (wirePair source tape)) answers) =
      sourceHSFullAcceptProgram C scale u (wirePair source (wirePair tape answers)) := by
  have hfactor (rank batch : List Bool) :=
    sourceGapPCSContextProgram_factor C scale u source rank batch
  simp only [hsContextDecisionProgram, sourceHSContextProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, hfactor,
    sourceHSFullAcceptProgram, sourceHSConsistencyProgram,
    hsTapeConsistencyProgram, sourceHSAnswerPrefixProgram,
    sourceHSThirdCheckProgram, hsAnswerWidthProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, Bool.cond_false]

/-- The sampled coordinates have length at most `(scale + 4) · |outer| + 2` (the two plane
coordinates and the variety coordinates), whatever the length of the tape. -/
theorem hsSampleCoordinatesProgram_length_le (scale : ℕ)
    (outer m tape : List Bool) :
    (hsSampleCoordinatesProgram scale (wirePair outer (wirePair m tape))).length ≤
      (scale + 4) * outer.length + 2 := by
  simp only [hsSampleCoordinatesProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    wirePair_length, List.length_take, List.length_drop, Nat.add_mul]
  omega

/-- The compact Frontier context charges only the selected fields, answer widths and constraint
packet. Its length has no direct dependence on the tape length. -/
theorem frontierHSContext_length_le (C scale u : ℕ) (source tape : List Bool) :
    let outer := (frontierSourceGraphGeometry C scale u source).1
    let controls := sourceHSControlProgram C scale source
    let exactWidth := sourceHSAnswerWidthProgram C scale u false source
    let paddedWidth := frontierHSPaddedAnswerWidth C scale u source
    let rank := frontierSourceMIPTailRank C scale u source tape
    (frontierHSContext C scale u source tape).length ≤
      4 * outer.length + 2 * controls.length + 4 * exactWidth.length +
      2 * paddedWidth + 2 * ((scale + 4) * outer.length) +
      (frontierSourceGapPCSContext C scale u source rank).length + 22 := by
  dsimp only
  have hcoords := hsSampleCoordinatesProgram_length_le scale
    (frontierSourceGraphGeometry C scale u source).1
    (List.replicate (frontierSourceMM C scale (frontierTotalSourceSize source) + 3) false) tape
  simp only [hsSampleCoordinatesProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
    wirePair_length] at hcoords
  simp only [frontierHSContext, frontierHSControlPacket_eq_source, frontierSampleCoordinates,
    frontierHSExactAnswerWidth_eq_source,
    wirePair_length, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

/-- The context length is bounded by a linear combination of the lengths of the field modulus,
the control data, the answer widths and the constraint data, with no term in the source or tape
length. The constraint data is bounded separately by `sourceGapPCSContextProgram_length_le`. -/
theorem sourceHSContextProgram_length_le (C scale u : ℕ)
    (source tape : List Bool) :
    let outer := wirePairPrefix (wirePairPrefix (wirePairPrefix
      (graphSourceSearchInput C scale u (wirePair source []))))
    let controls := sourceHSControlProgram C scale source
    let exactWidth := sourceHSAnswerWidthProgram C scale u false source
    let paddedWidth := sourceHSAnswerWidthProgram C scale u true source
    let rank := sourceMIPTailRankProgram C scale u (wirePair source tape)
    (sourceHSContextProgram C scale u (wirePair source tape)).length ≤
      4 * outer.length + 2 * controls.length + 4 * exactWidth.length +
        2 * paddedWidth.length + 2 * ((scale + 4) * outer.length) +
        (sourceGapPCSContextProgram C scale u (wirePair source rank)).length + 22 := by
  dsimp only
  have hcoords := hsSampleCoordinatesProgram_length_le scale
    (wirePairPrefix (wirePairPrefix (wirePairPrefix (graphSourceSearchInput C scale u (wirePair source [])))))
    (List.replicate
      ((sourceMMProgram C scale (sourceSizeRuler source)).length + 3) false) tape
  simp only [sourceHSContextProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, wirePair_length]
  erw [offGridProgram_eq, offGridFoldFlags_length]
  omega

end BinaryPolynomial
end
end PCP.HarshaSudan
