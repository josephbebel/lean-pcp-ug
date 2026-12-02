import PCP.HarshaSudan.Encoded.VerifierSource.FrontierThirdCheck
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierControls

/-! Read the compact answers from the verifier's padded slots. -/

namespace PCP.HarshaSudan

/-- Read the unpadded prefix of each of the three padded answer slots. -/
def frontierAnswerPrefixes (width padded : ℕ) (answers : List Bool) : List Bool :=
  let part (i : ℕ) := (BinaryPolynomial.frontierFieldSlot padded answers i).take width
  part 0 ++ part 1 ++ part 2

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierAnswerPrefixes_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {width padded : α → ℕ} {answers : α → List Bool}
    (hw : ComputableInPolyTime width enc encUnary) (hp : ComputableInPolyTime padded enc encUnary)
    (ha : ComputableInPolyTime answers enc encBits) :
    ComputableInPolyTime (fun a => frontierAnswerPrefixes (width a) (padded a) (answers a))
      enc encBits := by
  have part (i : ℕ) := bitsTakeWithInput
    (BinaryPolynomial.frontierFieldSlot_computableInPolyTime.comp (hp.prod (ha.prod (const i)))) hw
  simpa only [frontierAnswerPrefixes, Function.comp_def] using
    bitsAppend (bitsAppend (part 0) (part 1)) (part 2)

/-- Read the three answer prefixes using their source-selected widths. -/
def frontierHSAnswerPrefix (C scale u : ℕ) (source answers : List Bool) : List Bool :=
  let outer := (frontierSourceModuli C scale u source).1
  let ctrl := frontierHSControl C scale source
  let L := Nat.clog 2 (C * frontierTotalSourceSize source)
  let width := hsAnswerBitBudget outer.length scale ctrl.1 ctrl.2.1
  let padded := hsAnswerBitBudget outer.length scale (L ^ (scale + 3)) ctrl.2.1
  frontierAnswerPrefixes width padded answers

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem hsAnswerBitBudget_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => hsAnswerBitBudget p.1 r p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary))
      encUnary := by
  let rest := Turing.MultiTapeTM.encPair encUnary encUnary
  have hw := fst encUnary rest
  have hd := (snd encUnary rest).fst'
  have hN := (snd encUnary rest).snd'
  have hplane := (unary_pow 2).comp (unary_add' hd (const 1))
  have hD := unary_mul' (unary_mul' (const r) hN) hd
  have hvariety := (unary_pow r).comp (unary_add' hD (const 1))
  exact unary_add' (const 2)
    (unary_mul' (unary_add' (unary_add' (const 1) hplane) hvariety) hw)

attribute [local irreducible] frontierSourceModuli frontierHSControl BinaryPolynomial.frontierFieldSlot

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSAnswerPrefix_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool => frontierHSAnswerPrefix C scale u p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hs := fst encBits encBits
  have ha := snd encBits encBits
  have hf := (frontierSourceModuli_computableInPolyTime C scale u).comp hs
  have hc := (frontierHSControl_computableInPolyTime C scale).comp hs
  have hw := length_bits.comp hf.fst'
  have hN := hc.snd'.fst'
  have hL := binary_clog_two.comp (unary_to_binary.comp (unary_mul' (const C)
    (frontierTotalSourceSize_computableInPolyTime.comp hs)))
  have hd := (unary_pow (scale + 3)).comp hL
  have hx := (hsAnswerBitBudget_computableInPolyTime scale).comp (hw.prod (hc.fst'.prod hN))
  have hy := (hsAnswerBitBudget_computableInPolyTime scale).comp (hw.prod (hd.prod hN))
  exact frontierAnswerPrefixes_computableInPolyTime hx hy ha

/-- The padded answer width used to enumerate the composition's outer answers. -/
def frontierHSPaddedAnswerWidth (C scale u : ℕ) (source : List Bool) : ℕ :=
  let L := Nat.clog 2 (C * frontierTotalSourceSize source)
  hsAnswerBitBudget (frontierSourceModuli C scale u source).1.length scale
    (L ^ (scale + 3)) (frontierHSControl C scale source).2.1

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSPaddedAnswerWidth_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (frontierHSPaddedAnswerWidth C scale u) encBits encUnary := by
  have hw := length_bits.comp (frontierSourceModuli_computableInPolyTime C scale u).fst'
  have hn := (frontierHSControl_computableInPolyTime C scale).snd'.fst'
  have hL := binary_clog_two.comp (unary_to_binary.comp
    (unary_mul' (const C) frontierTotalSourceSize_computableInPolyTime))
  unfold frontierHSPaddedAnswerWidth
  simpa only [Function.comp_def] using
    (hsAnswerBitBudget_computableInPolyTime scale).comp
    (hw.prod (((unary_pow (scale + 3)).comp hL).prod hn))

/-- The exact answer width for the compact verifier's source-dependent degree and grid. -/
def frontierHSExactAnswerWidth (C scale u : ℕ) (source : List Bool) : ℕ :=
  hsAnswerBitBudget (u * frontierSourceE C scale (frontierTotalSourceSize source)) scale
    (frontierHSExactDegree C scale source) (frontierHSGridSize C source)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSExactAnswerWidth_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (frontierHSExactAnswerWidth C scale u) encBits encUnary := by
  have he := (frontierSourceE_computableInPolyTime C scale).comp frontierTotalSourceSize_computableInPolyTime
  unfold frontierHSExactAnswerWidth
  simpa only [Function.comp_def] using (hsAnswerBitBudget_computableInPolyTime scale).comp
    ((unary_mul' (const u) he).prod
      ((frontierHSExactDegree_computableInPolyTime C scale).prod (frontierHSGridSize_computableInPolyTime C)))

end PCP.HarshaSudan
