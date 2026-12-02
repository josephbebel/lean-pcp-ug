import PCP.BGHSV05.Machine.Radix.Spec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization

/-! The evaluator's raw big-endian records as native radix keys. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

theorem recordVal_eq_ofBits_reverse (bits : List Bool) :
    recordVal bits = ofBits bits.reverse := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    rw [recordVal_cons, List.reverse_cons, ofBits_append, ← ih, List.length_reverse]
    cases b <;> simp [ofBits, Nat.bit, Nat.add_comm]

/-- Read the big-endian value of a raw record in linear time and charged space. -/
theorem computableInO_recordVal :
    ComputableInO recordVal encBits encNat List.length List.length := by
  have hr : ComputableInO List.reverse encBits encBits List.length List.length := by
    simpa only [encBits_apply] using ComputableInDegree.bitsReverse.inO_one
  exact (ComputableInO.bitsToNat.comp_linear hr).of_enc_eq fun bits =>
    congrArg encNat (recordVal_eq_ofBits_reverse bits)

/-- Keep the original record and expose its little-endian key to the radix scanner. -/
theorem computableInO_radixKeyRecord :
    ComputableInO (fun r : List Bool => (r.reverse, r)) encBits (encPair encBits encBits)
      List.length List.length := by
  have hr : ComputableInO List.reverse encBits encBits List.length List.length := by
    simpa only [encBits_apply] using ComputableInDegree.bitsReverse.inO_one
  have hid : ComputableInO (fun r : List Bool => r) encBits encBits List.length List.length := by
    simpa only [encBits_apply] using (ComputableInDegree.id' (enc := encBits)).inO_one
  exact (hr.prod hid).mono 2 (fun _ => by omega) (fun _ => by omega)

end PCP.BGHSV05
