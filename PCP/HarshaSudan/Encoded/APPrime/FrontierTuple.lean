import PCP.HarshaSudan.Encoded.FrontierField.Eval

/-! Rank-indexed grid tuples embedded in the outer field. -/

namespace PCP.HarshaSudan

open BinaryPolynomial

/-- Embed the first `m + 1` coordinates of the inner grid tuple of rank `rank`. -/
def frontierEmbeddedGridTuple (outer beta : List Bool) (degree m rank : ℕ) : List Bool :=
  (List.range (m + 1)).flatMap fun i =>
    let digit := (Cslib.BitString.lowBits degree (rank >>> (degree * i))).reverse
    let value := frontierEval outer beta digit
    value ++ List.replicate (outer.length - value.length) false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierEmbeddedGridTuple_computableInPolyTime :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ℕ × ℕ × ℕ =>
        frontierEmbeddedGridTuple p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
        (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary)))
      encBits := by
  let fields := Turing.MultiTapeTM.encPair encBits encBits
  let params := Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary)
  let input := Turing.MultiTapeTM.encPair fields params
  have hx := fst input encUnary
  have hi := snd input encUnary
  have hd := hx.snd'.fst'
  have hr := unary_to_binary.comp hx.snd'.snd'.snd'
  have hs := binary_shiftRight' hr (unary_to_binary.comp (unary_mul' hd hi))
  have hw := bitsLow hd hs
  exact flatMapToBitsWithInput
    (f := fun (p : (List Bool × List Bool) × ℕ × ℕ × ℕ) i =>
      let digit := (Cslib.BitString.lowBits p.2.1 (p.2.2.2 >>> (p.2.1 * i))).reverse
      let value := frontierEval p.1.1 p.1.2 digit
      value ++ List.replicate (p.1.1.length - value.length) false)
    (range.comp (unary_add' (snd fields params |>.snd'.fst') (const 1)))
    (frontierEvalPadded_computableInPolyTime.comp (hx.fst'.prod (bitsReverse.comp hw)))

end PCP.HarshaSudan
