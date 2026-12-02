import PCP.HarshaSudan.Encoded.VerifierSource.FrontierAnswerPrefix
import PCP.HarshaSudan.Encoded.Verifier.FrontierSampleCoordinates

/-! Consistency of the point, plane, and variety answers in the Frontier verifier. -/

namespace PCP.HarshaSudan.BinaryPolynomial

/-- Read a point answer, using zero for a non-point tag. -/
def frontierHSRawPointValue (lower raw : List Bool) : List Bool :=
  if !raw.getD 0 false && !raw.getD 1 false then (raw.drop 2).take lower.length
  else List.replicate lower.length false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSRawPointValue_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => frontierHSRawPointValue p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hr := snd encBits encBits
  have hw := length_bits.comp (fst encBits encBits)
  have hg (i : ℕ) := bool_not.comp (bitsGetDWithInput hr (const i) false)
  unfold frontierHSRawPointValue
  simpa only [Function.comp_def] using ComputableInPolyTime.ite (bool_and' (hg 0) (hg 1))
    (bitsTakeWithInput (bitsDropWithInput hr (const 2)) hw) ((bitsReplicate false).comp hw)

/-- Test the tag of a raw plane or variety polynomial answer. -/
def frontierHSRawPolynomialTag (plane : Bool) (raw : List Bool) : Bool :=
  bif plane then raw.getD 0 false else (!raw.getD 0 false && raw.getD 1 false)

/-- Evaluate a tagged raw polynomial answer using the Frontier coefficient evaluator. -/
def frontierHSRawPolynomialValue (r : ℕ) (plane : Bool)
    (lower point raw : List Bool) (degree : ℕ) : List Bool :=
  let payload := (raw.drop 2).take ((degree + 1) ^ r * lower.length)
  if frontierHSRawPolynomialTag plane raw then
    frontierHSCoeffBoxEval r lower point payload degree
  else []

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSRawPolynomialValue_computableInPolyTime (r : ℕ) (plane : Bool) :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool × ℕ =>
      frontierHSRawPolynomialValue r plane p.1.1 p.1.2 p.2.1 p.2.2)
      frontierHSBoxInput encBits := by
  have hp := id' (encIn := frontierHSBoxInput)
  have hf := hp.fst'
  have hr := hp.snd'.fst'
  have hd := hp.snd'.snd'
  have hs := unary_mul' ((unary_pow r).comp (unary_add' hd (const 1))) (length_bits.comp hf.fst')
  have hc := bitsTakeWithInput (bitsDropWithInput hr (const 2)) hs
  have hv := (frontierHSCoeffBoxEval_computableInPolyTime r).comp (hf.prod (hc.prod hd))
  have hg₀ := bitsGetDWithInput hr (const 0) false
  have hg₁ := bitsGetDWithInput hr (const 1) false
  cases plane
  · unfold frontierHSRawPolynomialValue frontierHSRawPolynomialTag
    simpa only [Bool.cond_false, Function.comp_def] using
      ComputableInPolyTime.ite (bool_and' (bool_not.comp hg₀) hg₁) hv (const [])
  · unfold frontierHSRawPolynomialValue frontierHSRawPolynomialTag
    simpa only [Bool.cond_true, Function.comp_def] using
      ComputableInPolyTime.ite hg₀ hv (const [])

open Cslib.AffineDisperser.Li in
/-- Check the point, plane and variety answer values on the sampled random tape. -/
def frontierHSTapeConsistency (r : ℕ) (lower tape answers : List Bool) (m degree size : ℕ) : Bool :=
  let width := lower.length
  let samples := frontierHSSampleCoordinates r width m tape
  let budget := hsAnswerBitBudget width r degree size
  let raw := frontierFieldSlot budget answers
  let point := frontierHSRawPointValue lower (raw 0)
  let plane := frontierHSRawPolynomialValue 2 true lower samples.1 (raw 1) degree
  let variety := frontierHSRawPolynomialValue r false lower samples.2 (raw 2) (r * size * degree)
  frontierQuotientZero lower (polyAdd point plane) &&
    frontierQuotientZero lower (polyAdd point variety)

open Turing.MultiTapeTM in
abbrev frontierHSTapeConsistencyInput :=
  Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBits))
    (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary))

attribute [local irreducible] frontierQuotientZero frontierHSRawPointValue
  frontierHSRawPolynomialValue frontierFieldSlot

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSTapeConsistency_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (fun p : (List Bool × List Bool × List Bool) × ℕ × ℕ × ℕ =>
      frontierHSTapeConsistency r p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      frontierHSTapeConsistencyInput encBool := by
  have hp := id' (encIn := frontierHSTapeConsistencyInput)
  have hl := hp.fst'.fst'
  have ht := hp.fst'.snd'.fst'
  have ha := hp.fst'.snd'.snd'
  have hw := length_bits.comp hl
  have hm := hp.snd'.fst'
  have hd := hp.snd'.snd'.fst'
  have hn := hp.snd'.snd'.snd'
  have samples := (frontierHSSampleCoordinates_computableInPolyTime r).comp (hw.prod (hm.prod ht))
  have hb := (hsAnswerBitBudget_computableInPolyTime r).comp (hw.prod (hd.prod hn))
  have raw (i : ℕ) := frontierFieldSlot_computableInPolyTime.comp (hb.prod (ha.prod (const i)))
  have hv := frontierHSRawPointValue_computableInPolyTime.comp (hl.prod (raw 0))
  have hP := (frontierHSRawPolynomialValue_computableInPolyTime 2 true).comp
    ((hl.prod samples.fst').prod ((raw 1).prod hd))
  have hV := (frontierHSRawPolynomialValue_computableInPolyTime r false).comp
    ((hl.prod samples.snd').prod ((raw 2).prod (unary_mul' (unary_mul' (const r) hn) hd)))
  have check {f : _ → List Bool} (hf : ComputableInPolyTime f frontierHSTapeConsistencyInput encBits) :=
    frontierQuotientZero_computableInPolyTime.comp
      (hl.prod (frontierPolyAdd_computableInPolyTime.comp (hv.prod hf)))
  unfold frontierHSTapeConsistency
  simpa only [Function.comp_def] using bool_and' (check hP) (check hV)

open Cslib.AffineDisperser.Li in
/-- Check the three raw answers at the coordinates already read from the tape. -/
def frontierHSCoordinateConsistency (r : ℕ) (lower planePoint varietyPoint answers : List Bool)
    (degree size : ℕ) : Bool :=
  let budget := hsAnswerBitBudget lower.length r degree size
  let raw := frontierFieldSlot budget answers
  let point := frontierHSRawPointValue lower (raw 0)
  let plane := frontierHSRawPolynomialValue 2 true lower planePoint (raw 1) degree
  let variety := frontierHSRawPolynomialValue r false lower varietyPoint (raw 2) (r * size * degree)
  frontierQuotientZero lower (polyAdd point plane) &&
    frontierQuotientZero lower (polyAdd point variety)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSCoordinateConsistency_computableInPolyTime {α : Type} {input : α ↪ List Bool}
    (r : ℕ) {lower plane variety answers : α → List Bool} {degree size : α → ℕ}
    (hl : ComputableInPolyTime lower input encBits)
    (hp : ComputableInPolyTime plane input encBits)
    (hv : ComputableInPolyTime variety input encBits)
    (ha : ComputableInPolyTime answers input encBits)
    (hd : ComputableInPolyTime degree input Turing.MultiTapeTM.encUnary)
    (hn : ComputableInPolyTime size input Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime
      (fun a => frontierHSCoordinateConsistency r (lower a) (plane a) (variety a) (answers a)
        (degree a) (size a)) input encBool := by
  have hw := length_bits.comp hl
  have hb := (hsAnswerBitBudget_computableInPolyTime r).comp (hw.prod (hd.prod hn))
  have raw (i : ℕ) := frontierFieldSlot_computableInPolyTime.comp (hb.prod (ha.prod (const i)))
  have hpoint := frontierHSRawPointValue_computableInPolyTime.comp (hl.prod (raw 0))
  have hplane := (frontierHSRawPolynomialValue_computableInPolyTime 2 true).comp
    ((hl.prod hp).prod ((raw 1).prod hd))
  have hvariety := (frontierHSRawPolynomialValue_computableInPolyTime r false).comp
    ((hl.prod hv).prod ((raw 2).prod (unary_mul' (unary_mul' (const r) hn) hd)))
  have check {f : α → List Bool} (hf : ComputableInPolyTime f input encBits) :=
    frontierQuotientZero_computableInPolyTime.comp
      (hl.prod (frontierPolyAdd_computableInPolyTime.comp (hpoint.prod hf)))
  simpa only [frontierHSCoordinateConsistency, Function.comp_def] using
    bool_and' (check hplane) (check hvariety)

/-- Run the Frontier consistency test at the field and degree selected by the source. -/
def frontierSourceHSConsistency (C scale u : ℕ) (source tape answers : List Bool) : Bool :=
  let outer := (frontierSourceModuli C scale u source).1
  let controls := frontierHSControl C scale source
  let m := frontierSourceMM C scale (frontierTotalSourceSize source) + 3
  frontierHSTapeConsistency scale outer tape answers m controls.1 controls.2.1

attribute [local irreducible] frontierSourceModuli frontierHSControl frontierHSTapeConsistency

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceHSConsistency_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      frontierSourceHSConsistency C scale u p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBits)) encBool := by
  let args := Turing.MultiTapeTM.encPair encBits encBits
  have hs := fst encBits args
  have ht := snd encBits args
  have hf := ((frontierSourceModuli_computableInPolyTime C scale u).comp hs).fst'
  have hc := (frontierHSControl_computableInPolyTime C scale).comp hs
  have hm := unary_add' ((frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)) (const 3)
  exact (frontierHSTapeConsistency_computableInPolyTime scale).comp
    ((hf.prod ht).prod (hm.prod (hc.fst'.prod hc.snd'.fst')))

end PCP.HarshaSudan.BinaryPolynomial
