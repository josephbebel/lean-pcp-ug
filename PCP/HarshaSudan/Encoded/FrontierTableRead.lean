import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

namespace PCP.HarshaSudan

/-- Read one of the per-prover tables, whose addresses are big-endian answer words. -/
def frontierComposedFsBit (tape word : List Bool) (prover : ℕ) : Bool :=
  let width := min tape.length (2 ^ word.length)
  let index := min tape.length (Cslib.BitString.binaryValue word)
  tape.getD (prover * width + index) false

/-- Read a joint-answer table following the per-prover tables on the same tape. -/
def frontierComposedBsBit (p : ℕ) (tape : List Bool) (a : ℕ) (word : List Bool)
    (table : ℕ) : Bool :=
  let fsWidth := min tape.length (2 ^ a)
  let bsWidth := min tape.length (2 ^ word.length)
  let index := min tape.length (Cslib.BitString.binaryValue word)
  tape.getD (p * fsWidth + table * bsWidth + index) false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierComposedFsBit_computableInPolyTime :
    ComputableInPolyTime (fun x : List Bool × List Bool × ℕ =>
      frontierComposedFsBit x.1 x.2.1 x.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encUnary)) encBool := by
  have ht := fst encBits (Turing.MultiTapeTM.encPair encBits encUnary)
  have hr := snd encBits (Turing.MultiTapeTM.encPair encBits encUnary)
  have hcap := length_bits.comp ht
  have hw := binary_min_unary' hcap (binary_two_pow.comp (length_bits.comp hr.fst'))
  have hi := binary_min_unary' hcap (bitsBinaryValue.comp hr.fst')
  exact bitsGetDWithInput ht (unary_add' (unary_mul' hr.snd' hw) hi) false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierComposedBsBit_computableInPolyTime (p : ℕ) :
    ComputableInPolyTime (fun x : List Bool × ℕ × List Bool × ℕ =>
      frontierComposedBsBit p x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary
        (Turing.MultiTapeTM.encPair encBits encUnary))) encBool := by
  let rest := Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encBits encUnary)
  have ht := fst encBits rest
  have hr := snd encBits rest
  have hcap := length_bits.comp ht
  have hf := binary_min_unary' hcap (binary_two_pow.comp hr.fst')
  have hb := binary_min_unary' hcap (binary_two_pow.comp (length_bits.comp hr.snd'.fst'))
  have hi := binary_min_unary' hcap (bitsBinaryValue.comp hr.snd'.fst')
  exact bitsGetDWithInput ht
    (unary_add' (unary_add' (unary_mul' (const p) hf) (unary_mul' hr.snd'.snd' hb)) hi) false

end PCP.HarshaSudan
