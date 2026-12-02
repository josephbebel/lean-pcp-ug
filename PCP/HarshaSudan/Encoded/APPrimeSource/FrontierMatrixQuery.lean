import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierNodeQuery
import PCP.HarshaSudan.Encoded.FrontierField.Eval
import Mathlib.Tactic.FinCases

/-! Frontier matrix-image queries. -/

namespace PCP.HarshaSudan.BinaryPolynomial

open Cslib.AffineDisperser.Li in
/-- One homogeneous successor row at a ranked point. -/
def frontierMatrixSuccessorRow (b : Bool) (outer beta : List Bool) (m rank i : ℕ) : List Bool :=
  let digit j := (Cslib.BitString.lowBits outer.length (rank >>> (outer.length * j))).reverse
  let mul := frontierGraphModularMul outer
  let last := mul beta (digit m)
  let exceptional := mul (mul beta beta) (digit 0)
  if i = m + 1 then []
  else if i = m then last
  else if i + 1 = m then polyMod (polyAdd exceptional (if b then last else [])) (outer ++ [true])
  else mul beta (digit (i + 1))

open Turing.MultiTapeTM in
abbrev frontierMatrixRowEncoding :=
  Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
    (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary))

attribute [local irreducible] frontierGraphModularMul

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierMatrixSuccessorRow_computableInPolyTime (b : Bool) :
    ComputableInPolyTime (fun x : (List Bool × List Bool) × ℕ × ℕ × ℕ =>
      frontierMatrixSuccessorRow b x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
      frontierMatrixRowEncoding encBits := by
  let input := frontierMatrixRowEncoding
  have hp := id' (encIn := input)
  have ho := hp.fst'.fst'
  have hb := hp.fst'.snd'
  have hm := hp.snd'.fst'
  have hi := hp.snd'.snd'.snd'
  have hw := length_bits.comp ho
  have hr := unary_to_binary.comp hp.snd'.snd'.fst'
  have digit {j : (List Bool × List Bool) × ℕ × ℕ × ℕ → ℕ}
      (hj : ComputableInPolyTime j input encUnary) :=
    bitsReverse.comp (bitsLow hw (binary_shiftRight' hr
      (unary_to_binary.comp (unary_mul' hw hj))))
  have mul {f g : (List Bool × List Bool) × ℕ × ℕ × ℕ → List Bool}
      (hf : ComputableInPolyTime f input encBits) (hg : ComputableInPolyTime g input encBits) :=
    frontierGraphModularMul_computableInPolyTime.comp (ho.prod (hf.prod hg))
  have hnext := unary_add' hi (const 1)
  have hlast := mul hb (digit hm)
  have hsecond : ComputableInPolyTime (fun x => if b then
      frontierGraphModularMul x.1.1 x.1.2
        (Cslib.BitString.lowBits x.1.1.length (x.2.2.1 >>> (x.1.1.length * x.2.1))).reverse
      else []) input encBits := by
    cases b
    · exact const []
    · simpa only [Function.comp_def, ite_true] using hlast
  have hex := mul (mul hb hb) (digit (const 0))
  have hsum := frontierPolyAdd_computableInPolyTime.comp (hex.prod hsecond)
  have hreduce := frontierPolyMod_computableInPolyTime.comp (hsum.prod (bitsAppend ho (const [true])))
  have h := ComputableInPolyTime.ite (unary_eq' hi (unary_add' hm (const 1))) (const [])
    (ComputableInPolyTime.ite (unary_eq' hi hm) hlast
      (ComputableInPolyTime.ite (unary_eq' hnext hm) hreduce (mul hb (digit hnext))))
  simpa only [frontierMatrixSuccessorRow, Function.comp_def, decide_eq_true_eq] using h

/-- The selected matrix image with its leading selector coefficient. -/
def frontierMatrixQuery (k : Fin 6) (outer beta : List Bool) (m rank : ℕ) : List Bool :=
  let successor b := frontierNodeQuery outer beta 0 0 0 ++
    (List.range (m + 2)).flatMap (fun i =>
      let row := frontierMatrixSuccessorRow b outer beta m rank i
      (row ++ List.replicate outer.length false).take outer.length)
  if k = 1 then successor false
  else if k = 2 then successor true
  else if k = 5 then frontierNodeQuery outer beta 0 0 0 ++
    List.replicate ((m + 2) * outer.length) false
  else frontierNodeQuery outer beta (m + 1) rank 0 ++ List.replicate outer.length false

attribute [local irreducible] frontierNodeQuery frontierMatrixSuccessorRow

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierMatrixQuery_computableInPolyTime (k : Fin 6) :
    ComputableInPolyTime (fun x : (List Bool × List Bool) × ℕ × ℕ =>
      frontierMatrixQuery k x.1.1 x.1.2 x.2.1 x.2.2)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
        (Turing.MultiTapeTM.encPair encUnary encUnary)) encBits := by
  let input := Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
    (Turing.MultiTapeTM.encPair encUnary encUnary)
  have hp := id' (encIn := input)
  have hw := length_bits.comp hp.fst'.fst'
  have hm := hp.snd'.fst'
  have hd := unary_add' hm (const 2)
  have hh := frontierNodeQuery_computableInPolyTime.comp
    (hp.fst'.prod ((const 0).prod ((const 0).prod (const 0))))
  have hz := bitsAppend hh ((bitsReplicate false).comp (unary_mul' hd hw))
  have ht := frontierNodeQuery_computableInPolyTime.comp
    (hp.fst'.prod ((unary_add' hm (const 1)).prod (hp.snd'.snd'.prod (const 0))))
  have hproj := bitsAppend ht ((bitsReplicate false).comp hw)
  have hx := fst input encUnary
  have hi := snd input encUnary
  have hs (b : Bool) := (frontierMatrixSuccessorRow_computableInPolyTime b).comp
    ((hx.fst').prod (hx.snd'.fst'.prod (hx.snd'.snd'.prod hi)))
  have hrow (b : Bool) := bitsTakeWithInput
    (bitsAppend (hs b) ((bitsReplicate false).comp (hw.comp hx))) (hw.comp hx)
  have hsuccessor (b : Bool) := bitsAppend hh (flatMapToBitsWithInput (range.comp hd)
    (f := fun x i =>
      let row := frontierMatrixSuccessorRow b x.1.1 x.1.2 x.2.1 x.2.2 i
      (row ++ List.replicate x.1.1.length false).take x.1.1.length)
    (by simpa only [Function.comp_def] using hrow b))
  unfold frontierMatrixQuery
  fin_cases k <;> first
    | exact hproj
    | exact hsuccessor false
    | exact hsuccessor true
    | exact hz

/-- The matrix-image query in the fields selected from the source. -/
def frontierSourceMatrixQuery (C scale u : ℕ) (k : Fin 6) (source : List Bool) (rank : ℕ) :
    List Bool :=
  let fields := frontierSourceModuli C scale u source
  let beta := frontierRootSearch fields.1 fields.2 (sourceOuterCapProgram C scale u source).length
  frontierMatrixQuery k fields.1 beta (frontierSourceMM C scale (frontierTotalSourceSize source)) rank

attribute [local irreducible] frontierMatrixQuery frontierSourceModuli frontierRootSearch

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceMatrixQuery_computableInPolyTime (C scale u : ℕ) (k : Fin 6) :
    ComputableInPolyTime (fun x : List Bool × ℕ => frontierSourceMatrixQuery C scale u k x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encUnary) encBits := by
  have hs := fst encBits encUnary
  have hf := (frontierSourceModuli_computableInPolyTime C scale u).comp hs
  have hc := (sourceOuterCapProgram_length_computableInPolyTime C scale u).comp hs
  have hb := frontierRootSearch_computableInPolyTime.comp (hf.prod hc)
  have hm := (frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)
  unfold frontierSourceMatrixQuery
  simpa only [Function.comp_def] using (frontierMatrixQuery_computableInPolyTime k).comp
    ((hf.fst'.prod hb).prod (hm.prod (snd encBits encUnary)))

end PCP.HarshaSudan.BinaryPolynomial
