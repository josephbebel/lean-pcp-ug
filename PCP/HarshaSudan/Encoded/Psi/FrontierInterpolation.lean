import PCP.HarshaSudan.Encoded.FrontierField.Eval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

/-! Color membership and Lagrange interpolation in the Frontier quotient field. -/

namespace PCP.HarshaSudan

open BinaryPolynomial

/-- Embed the coefficient word for a numeric color rank in the outer quotient. -/
def frontierLiftedColor (inner outer beta : List Bool) (rank : ℕ) : List Bool :=
  frontierEval outer beta
    ((Cslib.BitString.lowBits 12 rank ++ List.replicate (inner.length - 12) false).reverse)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierLiftedColor_computableInPolyTime :
    ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × ℕ =>
        frontierLiftedColor p.1.2 p.1.1.1 p.1.1.2 p.2)
      (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBits) encUnary)
      encBits := by
  let fields := Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBits
  have hf := fst fields encUnary
  have hr := unary_to_binary.comp (snd fields encUnary)
  have hw := bitsLow (const 12) hr
  have hp := (bitsReplicate false).comp (unary_sub' (length_bits.comp hf.snd') (const 12))
  exact frontierEval_computableInPolyTime.comp (hf.fst'.prod (bitsReverse.comp (bitsAppend hw hp)))

open Cslib.AffineDisperser.Li in
/-- Multiply the lifted differences over all ranks except the specified omitted rank. -/
def frontierColorProduct (inner outer beta value : List Bool) (count omitRank : ℕ) : List Bool :=
  ((List.range count).filter (· != omitRank)).foldl (fun acc rank =>
    frontierGraphModularMul outer acc (polyAdd value (frontierLiftedColor inner outer beta rank))) [true]

/-- Evaluate the full membership product. -/
def frontierColorMembership (inner outer beta value : List Bool) (count : ℕ) : List Bool :=
  frontierColorProduct inner outer beta value count count

attribute [local irreducible] frontierLiftedColor frontierGraphModularMul

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.AffineDisperser.Li in
theorem frontierColorProduct_computableInPolyTime :
    ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool × ℕ × ℕ =>
        frontierColorProduct p.1.2 p.1.1.1 p.1.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBits)
        (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encUnary))) encBits := by
  let fields := Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBits
  let rest := Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encUnary)
  let input := Turing.MultiTapeTM.encPair fields rest
  let state := Turing.MultiTapeTM.encPair input encBits
  have hp := fst state encUnary
  have hctx := hp.fst'
  have hl := frontierLiftedColor_computableInPolyTime.comp
    (hctx.fst'.prod (snd state encUnary))
  have ha := frontierPolyAdd_computableInPolyTime.comp (hctx.snd'.fst'.prod hl)
  have hm := frontierGraphModularMul_computableInPolyTime.comp
    (hctx.fst'.fst'.fst'.prod (hp.snd'.prod ha))
  have ho := length_bits.comp (id' (encIn := input)).fst'.fst'.fst'
  have hfilter := filterWithInput
    (test := fun (p : ((List Bool × List Bool) × List Bool) × List Bool × ℕ × ℕ) r => r != p.2.2.2)
    (range.comp (snd fields rest).snd'.fst')
    (bool_not.comp (unary_eq' (snd input encUnary) (fst input encUnary |>.snd'.snd'.snd')))
  unfold frontierColorProduct
  refine foldlWith_of_bounded_growth (id' (encIn := input)) hfilter
    (const (encOut := encBits) [true]) hm ho.polyBounded_length ?_
  intro p acc rank _
  simp only [encBits_apply, encUnary_apply, List.length_replicate, Function.comp_apply]
  unfold frontierGraphModularMul
  exact (frontierRemainder_length_le p.1.1.1 _).trans (Nat.le_add_left _ _)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierColorMembership_computableInPolyTime :
    ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool × ℕ =>
        frontierColorMembership p.1.2 p.1.1.1 p.1.1.2 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBits)
        (Turing.MultiTapeTM.encPair encBits encUnary)) encBits := by
  let fields := Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBits
  let args := Turing.MultiTapeTM.encPair encBits encUnary
  have h := snd fields args
  exact frontierColorProduct_computableInPolyTime.comp
    ((fst fields args).prod (h.fst'.prod (h.snd'.prod h.snd')))

/-- Evaluate the Lagrange factor of one color, with its denominator inverted in the outer field. -/
def frontierColorLagrange (inner outer beta value : List Bool) (count rank : ℕ) : List Bool :=
  let numerator := frontierColorProduct inner outer beta value count rank
  let color := frontierLiftedColor inner outer beta rank
  let denominator := frontierColorProduct inner outer beta color count rank
  frontierGraphModularMul outer (frontierModularInverse outer denominator) numerator

attribute [local irreducible] frontierColorProduct frontierModularInverse

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierColorLagrange_computableInPolyTime :
    ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool × ℕ × ℕ =>
        frontierColorLagrange p.1.2 p.1.1.1 p.1.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBits)
        (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encUnary))) encBits := by
  let fields := Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBits
  let args := Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encUnary)
  have hf := fst fields args
  have ha := snd fields args
  have ho := hf.fst'.fst'
  have hc := frontierLiftedColor_computableInPolyTime.comp (hf.prod ha.snd'.snd')
  have hd := frontierColorProduct_computableInPolyTime.comp (hf.prod (hc.prod ha.snd'))
  have hi := frontierModularInverse_computableInPolyTime.comp (ho.prod hd)
  exact frontierGraphModularMul_computableInPolyTime.comp
    (ho.prod (hi.prod frontierColorProduct_computableInPolyTime))

end PCP.HarshaSudan
