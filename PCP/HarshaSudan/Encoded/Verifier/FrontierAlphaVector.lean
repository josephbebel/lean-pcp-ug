import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

namespace PCP.HarshaSudan

open PCP.HarshaSudan.BinaryPolynomial

/-- Compute the anchoring correction coordinatewise over the encoded outer field. -/
def frontierHSAlphaVector (lower a v Z : List Bool) (m : ℕ) : List Bool :=
  let inverse := frontierModularInverse lower Z
  (List.range m).flatMap fun i =>
    let x := frontierFieldSlot lower.length a i
    let y := frontierFieldSlot lower.length v i
    let value := frontierGraphModularMul lower
      (Cslib.AffineDisperser.Li.polyAdd x y) inverse
    (value ++ List.replicate lower.length false).take lower.length

open Turing.MultiTapeTM in
abbrev frontierHSAlphaInput :=
  Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
    (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encUnary))

attribute [local irreducible] frontierGraphModularMul frontierModularInverse frontierFieldSlot

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSAlphaVector_computableInPolyTime :
    ComputableInPolyTime (fun x : (List Bool × List Bool) × List Bool × List Bool × ℕ =>
      frontierHSAlphaVector x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
      frontierHSAlphaInput encBits := by
  let input := frontierHSAlphaInput
  have hx := fst input encUnary
  have hi := snd input encUnary
  have hl := hx.fst'.fst'
  have hw := length_bits.comp hl
  have ha := frontierFieldSlot_computableInPolyTime.comp (hw.prod (hx.fst'.snd'.prod hi))
  have hv := frontierFieldSlot_computableInPolyTime.comp (hw.prod (hx.snd'.fst'.prod hi))
  have hz := frontierModularInverse_computableInPolyTime.comp (hl.prod hx.snd'.snd'.fst')
  have hs := frontierPolyAdd_computableInPolyTime.comp (ha.prod hv)
  have hm := frontierGraphModularMul_computableInPolyTime.comp (hl.prod (hs.prod hz))
  have hp := bitsTakeWithInput (bitsAppend hm ((bitsReplicate false).comp hw)) hw
  unfold frontierHSAlphaVector
  exact flatMapToBitsWithInput
    (range.comp (id' (encIn := input)).snd'.snd'.snd')
    (by simpa only [Function.comp_def] using hp)

end PCP.HarshaSudan
