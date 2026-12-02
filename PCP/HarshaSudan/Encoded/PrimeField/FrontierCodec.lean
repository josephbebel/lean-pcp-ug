import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

/-! Prime-field word encoding and decoding with Frontier runtime certificates. -/

namespace PCP.HarshaSudan

/-- The code of `x mod Q` as a little-endian word of `⌈log₂ Q⌉` bits, where `Q = max 2 q`. -/
def frontierPrimeEncodeValue (q x : ℕ) : List Bool :=
  Cslib.BitString.lowBits (Nat.clog 2 (max 2 q)) (x%(max 2 q))

/-- The residue coded by `bits`, with `Q = max 2 q`: the little-endian value of `bits` when `bits`
has length `⌈log₂ Q⌉` and value below `Q`, and `0` otherwise. The value is capped at `Q` before
the test, so the encoded result stays bounded on every input. -/
def frontierPrimeDecodeValue (q : ℕ) (bits : List Bool) : ℕ :=
  let Q := max 2 q
  let v := min (bits.foldr Nat.bit 0) Q
  if bits.length = Nat.clog 2 Q ∧ v < Q then v else 0

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierLowBits_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {width rank : α → ℕ}
    (hw : ComputableInPolyTime width enc Turing.MultiTapeTM.encUnary)
    (hr : ComputableInPolyTime rank enc encNat) :
    ComputableInPolyTime (fun x => Cslib.BitString.lowBits (width x) (rank x)) enc encBits := by
  exact bitsLow hw hr

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPrimeEncodeValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q value : α → ℕ}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hv : ComputableInPolyTime value enc encNat) :
    ComputableInPolyTime (fun x => frontierPrimeEncodeValue (q x) (value x)) enc encBits := by
  have hQ := unary_to_binary.comp (unary_max' (const 2) hq)
  exact frontierLowBits_computableInPolyTime (binary_clog_two.comp hQ) (binary_mod' hv hQ)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPrimeDecodeValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {bits : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hb : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun x => frontierPrimeDecodeValue (q x) (bits x)) enc encNat := by
  have hQ := unary_to_binary.comp (unary_max' (const 2) hq)
  have hv := binary_min' (bitsToNat.comp hb) hQ
  have hw := binary_clog_two.comp hQ
  have htest := bool_and' (decide_eq' (length_bits.comp hb) hw) (binary_lt' hv hQ)
  have h := ComputableInPolyTime.ite' htest hv (const 0)
  refine h.of_enc_eq ?_
  intro x
  simp [frontierPrimeDecodeValue, Function.comp_def, Turing.MultiTapeTM.ofBits]


end PCP.HarshaSudan
