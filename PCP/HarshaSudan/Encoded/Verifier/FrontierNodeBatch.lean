import PCP.HarshaSudan.Encoded.Verifier.FrontierCoefficientBoxEval
import PCP.HarshaSudan.Encoded.MIP.FrontierGridDigit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace PCP.HarshaSudan

open BinaryPolynomial

/-- Flatten the first `r` coordinates in their canonical order. -/
def frontierHSNodePoint : ℕ → ℕ → ℕ → ℕ → List Bool
  | 0, _, _, _ => []
  | r + 1, width, size, rank =>
    frontierHSNodePoint r width size rank ++ frontierHSNodeDigit width size rank r

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSNodePoint_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => frontierHSNodePoint r p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary)) encBits := by
  induction r with
  | zero => exact const []
  | succ r ih => exact bitsAppend ih (frontierHSNodeDigit_computableInPolyTime r)

/-- Evaluate one node and pad the residue to a full-width coefficient word. -/
def frontierHSNodeValue (r : ℕ) (lower coefficients : List Bool) (degree size rank : ℕ) : List Bool :=
  let point := frontierHSNodePoint r lower.length size rank
  let w := frontierHSCoeffBoxEval r lower point coefficients degree
  w ++ List.replicate (lower.length - w.length) false

open Turing.MultiTapeTM in
abbrev frontierHSNodeValueInput :=
  Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
    (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary))

attribute [local irreducible] frontierHSCoeffBoxEval frontierHSNodePoint

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSNodeValue_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ × ℕ × ℕ =>
      frontierHSNodeValue r p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      frontierHSNodeValueInput encBits := by
  have hp := id' (encIn := frontierHSNodeValueInput)
  have hl := hp.fst'.fst'
  have hw := length_bits.comp hl
  have hpoint := (frontierHSNodePoint_computableInPolyTime r).comp (hw.prod hp.snd'.snd')
  have hv := (frontierHSCoeffBoxEval_computableInPolyTime r).comp
    ((hl.prod hpoint).prod (hp.fst'.snd'.prod hp.snd'.fst'))
  exact bitsAppend hv ((bitsReplicate false).comp (unary_sub' hw (length_bits.comp hv)))

/-- Flatten the padded evaluations at the first `count` canonical nodes. -/
def frontierHSNodeBatch (r : ℕ) (lower coefficients : List Bool) (degree size count : ℕ) : List Bool :=
  (List.range count).flatMap (frontierHSNodeValue r lower coefficients degree size)

attribute [local irreducible] frontierHSNodeValue

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSNodeBatch_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ × ℕ × ℕ =>
      frontierHSNodeBatch r p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      frontierHSNodeValueInput encBits := by
  have hp := fst frontierHSNodeValueInput encUnary
  have hi := snd frontierHSNodeValueInput encUnary
  have hr := range.comp (id' (encIn := frontierHSNodeValueInput)).snd'.snd'.snd'
  have hv := (frontierHSNodeValue_computableInPolyTime r).comp
    (hp.fst'.prod (hp.snd'.fst'.prod (hp.snd'.snd'.fst'.prod hi)))
  exact flatMapToBitsWithInput
    (f := fun (p : (List Bool × List Bool) × ℕ × ℕ × ℕ) i =>
      frontierHSNodeValue r p.1.1 p.1.2 p.2.1 p.2.2.1 i) hr hv

namespace BinaryPolynomial

/-- Decode a tagged variety answer and evaluate its coefficient box at the canonical nodes. -/
def frontierHSRawVarietyNodeBatch (r : ℕ) (lower raw : List Bool)
    (degree size count : ℕ) : List Bool :=
  let span := (degree + 1) ^ r * lower.length
  let coefficients := (raw.drop 2).take span
  if !(raw[0]?.getD false) && raw[1]?.getD false then
    frontierHSNodeBatch r lower coefficients degree size count
  else List.replicate (count * lower.length) false

attribute [local irreducible] frontierHSNodeBatch

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSRawVarietyNodeBatch_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ × ℕ × ℕ =>
      frontierHSRawVarietyNodeBatch r p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      frontierHSNodeValueInput encBits := by
  have hp := id' (encIn := frontierHSNodeValueInput)
  have hl := hp.fst'.fst'
  have hw := length_bits.comp hl
  have hr := hp.fst'.snd'
  have hd := hp.snd'.fst'
  have hs := unary_mul' ((unary_pow r).comp (unary_add' hd (const 1))) hw
  have hc := bitsTakeWithInput (bitsDropWithInput hr (const 2)) hs
  have hpayload := (frontierHSNodeBatch_computableInPolyTime r).comp
    ((hl.prod hc).prod hp.snd')
  have hguard := bool_and' (bool_not.comp (bitsGetDWithInput hr (const 0) false))
    (bitsGetDWithInput hr (const 1) false)
  have hzero := (bitsReplicate false).comp (unary_mul' hp.snd'.snd'.snd' hw)
  unfold frontierHSRawVarietyNodeBatch
  simpa only [Function.comp_def, List.getD_eq_getElem?_getD] using
    ComputableInPolyTime.ite hguard hpayload hzero

end BinaryPolynomial

end PCP.HarshaSudan
