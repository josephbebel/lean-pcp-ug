import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierNodeQuery
import PCP.HarshaSudan.Encoded.FrontierField.Eval
import Mathlib.Tactic.FinCases

/-! Frontier coordinate-update queries. -/

namespace PCP.HarshaSudan.BinaryPolynomial

/-- Replace one coordinate of the ranked point with a subfield element. -/
def frontierUpdateQuery (outer beta : List Bool) (degree dim rank coordinate grid : ℕ) : List Bool :=
  let head := (frontierGraphModularMul outer beta)^[coordinate + 2] [true]
  let value := frontierEval outer beta (Cslib.BitString.lowBits degree grid).reverse
  let gridWord := value ++ List.replicate (outer.length - value.length) false
  let tail := (List.range dim).flatMap fun i =>
    if i = coordinate then gridWord
    else (Cslib.BitString.lowBits outer.length (rank >>> (outer.length * i))).reverse
  (head ++ List.replicate outer.length false).take outer.length ++ tail

open Turing.MultiTapeTM in
abbrev frontierUpdateQueryEncoding :=
  Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
    (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary
      (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary))))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierUpdateQuery_computableInPolyTime :
    ComputableInPolyTime (fun x : (List Bool × List Bool) × ℕ × ℕ × ℕ × ℕ × ℕ =>
      frontierUpdateQuery x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      frontierUpdateQueryEncoding encBits := by
  let input := frontierUpdateQueryEncoding
  have hp := id' (encIn := input)
  have hw := length_bits.comp hp.fst'.fst'
  have hc := hp.snd'.snd'.snd'.snd'.fst'
  have he := unary_add' hc (const 2)
  have hhead := frontierLagrangePower_computableInPolyTime.comp (hp.fst'.prod he)
  have hpad := bitsTakeWithInput (bitsAppend hhead ((bitsReplicate false).comp hw)) hw
  have hg := frontierEvalPadded_computableInPolyTime.comp (hp.fst'.prod
    (bitsReverse.comp (bitsLow hp.snd'.fst'
      (unary_to_binary.comp hp.snd'.snd'.snd'.snd'.snd'))))
  have hx := fst input encUnary
  have hi := snd input encUnary
  have hdigit := bitsReverse.comp (bitsLow (hw.comp hx)
    (binary_shiftRight' (unary_to_binary.comp (hp.snd'.snd'.snd'.fst'.comp hx))
      (unary_to_binary.comp (unary_mul' (hw.comp hx) hi))))
  have hcell := ComputableInPolyTime.ite (unary_eq' hi (hc.comp hx)) (hg.comp hx) hdigit
  have htail := flatMapToBitsWithInput (range.comp hp.snd'.snd'.fst')
    (f := fun x i => if i = x.2.2.2.2.1 then
        let value := frontierEval x.1.1 x.1.2 (Cslib.BitString.lowBits x.2.1 x.2.2.2.2.2).reverse
        value ++ List.replicate (x.1.1.length - value.length) false
      else (Cslib.BitString.lowBits x.1.1.length (x.2.2.2.1 >>> (x.1.1.length * i))).reverse)
    (by simpa only [Function.comp_def, decide_eq_true_eq] using hcell)
  simpa only [frontierUpdateQuery, Function.comp_def] using bitsAppend hpad htail

/-- The coordinate update in the fields selected by the source. -/
def frontierSourceUpdateQuery (C scale u : ℕ) (source : List Bool)
    (rank coordinate grid : ℕ) : List Bool :=
  let fields := frontierSourceModuli C scale u source
  let beta := frontierRootSearch fields.1 fields.2 (sourceOuterCapProgram C scale u source).length
  let m := frontierSourceMM C scale (frontierTotalSourceSize source)
  frontierUpdateQuery fields.1 beta fields.2.length (m + 2) rank coordinate grid

attribute [local irreducible] frontierUpdateQuery frontierSourceModuli frontierRootSearch

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceUpdateQuery_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun x : List Bool × ℕ × ℕ × ℕ =>
      frontierSourceUpdateQuery C scale u x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary
        (Turing.MultiTapeTM.encPair encUnary encUnary))) encBits := by
  let args := Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary)
  have hs := fst encBits args
  have hr := snd encBits args
  have hf := (frontierSourceModuli_computableInPolyTime C scale u).comp hs
  have hc := (sourceOuterCapProgram_length_computableInPolyTime C scale u).comp hs
  have hb := frontierRootSearch_computableInPolyTime.comp (hf.prod hc)
  have hm := (frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)
  unfold frontierSourceUpdateQuery
  simpa only [Function.comp_def] using frontierUpdateQuery_computableInPolyTime.comp
    ((hf.fst'.prod hb).prod ((length_bits.comp hf.snd').prod ((unary_add' hm (const 2)).prod hr)))

end PCP.HarshaSudan.BinaryPolynomial
