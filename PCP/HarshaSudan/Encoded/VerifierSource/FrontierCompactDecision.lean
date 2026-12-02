import PCP.HarshaSudan.Encoded.Verifier.FrontierConsistency
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierContextDecision
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierCompactContext
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierFullAccept

/-! Decide the Frontier verifier from a compact context and padded answers. -/

namespace PCP.HarshaSudan.BinaryPolynomial

open UniqueGames.DKKMS BinaryPolynomial

/-- Decide from the compact context with Frontier consistency and GapPCS checks. -/
def frontierHSContextDecision (scale : ℕ) (context answers : List Bool) : Bool :=
  let rest := wirePairSuffix context
  let geometry := wirePairPrefix rest
  let outer := wirePairPrefix geometry
  let controls := wirePairSuffix geometry
  let d := (wirePairPrefix controls).length
  let N := (wirePairPrefix (wirePairSuffix controls)).length
  let q := (wirePairSuffix (wirePairSuffix controls)).length
  let payload := wirePairSuffix rest
  let widths := wirePairPrefix payload
  let more := wirePairSuffix payload
  let coords := wirePairPrefix more
  let constraint := wirePairSuffix more
  let raw := frontierAnswerPrefixes (wirePairPrefix widths).length (wirePairSuffix widths).length answers
  let budget := hsAnswerBitBudget outer.length scale d N
  let rawThird := (raw.drop (2 * budget)).take budget
  let batch := frontierHSRawVarietyNodeBatch scale outer rawThird (scale * N * d) N q
  if (wirePairPrefix context)[0]?.getD false then
    frontierHSCoordinateConsistency scale outer (wirePairPrefix coords) (wirePairSuffix coords) raw d N &&
      frontierGapPCSContextDecision constraint batch
  else true

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierHSContextDecision_computableInPolyTime (scale : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool => frontierHSContextDecision scale p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBool := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have hcontext := fst encBits encBits
  have hrest := tail.comp hcontext
  have hgeometry := head.comp hrest
  have hout := head.comp hgeometry
  have hctrl := tail.comp hgeometry
  have hd := length_bits.comp (head.comp hctrl)
  have hN := length_bits.comp (head.comp (tail.comp hctrl))
  have hq := length_bits.comp (tail.comp (tail.comp hctrl))
  have hpayload := tail.comp hrest
  have hwidths := head.comp hpayload
  have hmore := tail.comp hpayload
  have hcoords := head.comp hmore
  have hraw := frontierAnswerPrefixes_computableInPolyTime (length_bits.comp (head.comp hwidths))
    (length_bits.comp (tail.comp hwidths))
    (snd encBits encBits)
  have hbudget := (hsAnswerBitBudget_computableInPolyTime scale).comp
    ((length_bits.comp hout).prod (hd.prod hN))
  have hthird := bitsTakeWithInput (bitsDropWithInput hraw (unary_mul' (const 2) hbudget)) hbudget
  have hbatch := (frontierHSRawVarietyNodeBatch_computableInPolyTime scale).comp
    ((hout.prod hthird).prod ((unary_mul' (unary_mul' (const scale) hN) hd).prod (hN.prod hq)))
  have hcheck := frontierHSCoordinateConsistency_computableInPolyTime scale hout
    (head.comp hcoords) (tail.comp hcoords) hraw hd hN
  have hconstraint := frontierGapPCSContextDecision_computableInPolyTime.comp
    ((tail.comp hmore).prod hbatch)
  have hflag := bitsGetDWithInput (head.comp hcontext) (const 0) false
  have h := ComputableInPolyTime.ite' hflag (bool_and' hcheck hconstraint) (const true)
  simpa only [frontierHSContextDecision, Function.comp_def, List.getD_eq_getElem?_getD] using h

/-- The compact decision on the framed input consumed by the uniform circuit generator. -/
def frontierHSFramedDecision (scale : ℕ) (input : List Bool) : Bool :=
  frontierHSContextDecision scale (wirePairPrefix input) (wirePairSuffix input)

open Turing.MultiTapeTM in
theorem frontierHSFramedDecision_computableInPolyTime (scale : ℕ) :
    ComputableInPolyTime (frontierHSFramedDecision scale) encBits encBool :=
  (frontierHSContextDecision_computableInPolyTime scale).comp
    (wirePairPrefix_computableInPolyTime.prod wirePairSuffix_computableInPolyTime)

/-- The compact packet and full Frontier verifier give the same verdict on the source schedule. -/
theorem frontierHSContextDecision_eq_fullAccept_of_schedule (C scale u : ℕ)
    (source tape answers : List Bool)
    (he : 0 < frontierSourceE C scale (frontierTotalSourceSize source))
    (hc : 2 ^ frontierSourceE C scale (frontierTotalSourceSize source) ≤
      (sourceCapProgram C scale source).length) :
    frontierHSContextDecision scale (frontierHSContext C scale u source tape) answers =
      frontierHSFullAccept C scale u source tape answers := by
  unfold frontierHSFullAccept
  dsimp only
  rw [frontierHSThirdCheck_eq_compact_of_schedule _ _ _ _ _ _ he hc]
  have hwidth : (frontierSourceModuli C scale u source).1.length =
      u * frontierSourceE C scale (frontierTotalSourceSize source) := by
    simp only [frontierSourceModuli, frontierPrimitiveModulusSearch_length]
  simp only [frontierHSContextDecision, frontierHSContext, frontierHSControlPacket,
    frontierSampleCoordinates, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, List.getElem?_cons_zero, Option.getD_some,
    frontierSourceHSConsistency, frontierHSAnswerPrefix, frontierHSPaddedAnswerWidth,
    frontierHSExactAnswerWidth, frontierFieldSlot, Nat.mul_comm _ 2,
    frontierSourceGraphGeometry, frontierHSControl, frontierHSGridSize, frontierHSExactDegree,
    frontierHSInnerOrder, ite_eq_right he.ne', hwidth,
    frontierHSTapeConsistency, frontierHSCoordinateConsistency, frontierHSSampleCoordinates]
  have hbool (off check : Bool) : (if off then check else true) = (!off || check) := by
    cases off <;> rfl
  rw [hbool]

end PCP.HarshaSudan.BinaryPolynomial
