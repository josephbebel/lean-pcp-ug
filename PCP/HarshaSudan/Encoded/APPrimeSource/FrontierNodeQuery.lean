import PCP.HarshaSudan.Encoded.Graph.FrontierGeometry
import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic

/-! Node queries at ranked points of the source-selected outer field. -/

namespace PCP.HarshaSudan

open BinaryPolynomial

/-- A node query at a ranked point, using fixed-width coefficient blocks. -/
def frontierNodeQuery (outer beta : List Bool) (dim rank index : ℕ) : List Bool :=
  let head := (frontierGraphModularMul outer beta)^[index + 1] [true]
  let point := ((List.range dim).map fun i =>
    (Cslib.BitString.lowBits outer.length (rank >>> (outer.length * i))).reverse).flatten
  (head ++ List.replicate outer.length false).take outer.length ++ point

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierNodeQuery_computableInPolyTime :
    ComputableInPolyTime (fun x : (List Bool × List Bool) × ℕ × ℕ × ℕ =>
      frontierNodeQuery x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
        (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary)))
      encBits := by
  let input := Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
    (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary))
  have hp := id' (encIn := input)
  have hw := length_bits.comp hp.fst'.fst'
  have he := unary_add' hp.snd'.snd'.snd' (const 1)
  have hhead := frontierLagrangePower_computableInPolyTime.comp (hp.fst'.prod he)
  have hpad := bitsTakeWithInput (bitsAppend hhead ((bitsReplicate false).comp hw)) hw
  have hx := fst input encUnary
  have hi := snd input encUnary
  have hdigit := bitsReverse.comp (bitsLow (hw.comp hx)
    (binary_shiftRight' (unary_to_binary.comp (hp.snd'.snd'.fst'.comp hx))
      (unary_to_binary.comp (unary_mul' (hw.comp hx) hi))))
  have hpoint := (mapWithInput (range.comp hp.snd'.fst')
    (f := fun x i => (Cslib.BitString.lowBits x.1.1.length
      (x.2.2.1 >>> (x.1.1.length * i))).reverse)
    (by simpa only [Function.comp_def] using hdigit)).bitsFlatten
  simpa only [frontierNodeQuery, Function.comp_def] using bitsAppend hpad hpoint

/-- The node query at the fields selected by the encoded source. -/
def frontierSourceNodeQuery (C scale u : ℕ) (source : List Bool) (rank index : ℕ) : List Bool :=
  let fields := frontierSourceModuli C scale u source
  let beta := frontierRootSearch fields.1 fields.2 (sourceOuterCapProgram C scale u source).length
  let m := frontierSourceMM C scale (frontierTotalSourceSize source)
  frontierNodeQuery fields.1 beta (m + 2) rank index

attribute [local irreducible] frontierNodeQuery frontierSourceModuli frontierRootSearch

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceNodeQuery_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun x : List Bool × ℕ × ℕ =>
      frontierSourceNodeQuery C scale u x.1 x.2.1 x.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encUnary)) encBits := by
  let args := Turing.MultiTapeTM.encPair encUnary encUnary
  have hs := fst encBits args
  have hr := snd encBits args
  have hf := (frontierSourceModuli_computableInPolyTime C scale u).comp hs
  have hc := (sourceOuterCapProgram_length_computableInPolyTime C scale u).comp hs
  have hb := frontierRootSearch_computableInPolyTime.comp (hf.prod hc)
  have hm := (frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)
  unfold frontierSourceNodeQuery
  simpa only [Function.comp_def] using frontierNodeQuery_computableInPolyTime.comp
    ((hf.fst'.prod hb).prod ((unary_add' hm (const 2)).prod hr))

end PCP.HarshaSudan
