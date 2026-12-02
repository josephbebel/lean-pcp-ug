import PCP.BGHSV05.Spec.RepeatedInput
import PCP.BGHSV05.Machine.Transducer.Circuit

/-! # Pure word specification of the shared geometric unpack stage -/

namespace PCP.BGHSV05

/-- A step budget in unary followed by a UTM input word. -/
def bghsv2SimEncode (T : ℕ) (inp : List Bool) : List Bool :=
  bghsv2UnaryNat T ++ inp

/-- The shared geometric stage, written as explicit parsing.  The padding parameter is recovered
as `|bits| / 4` and the divisibility is tested; the repeated block is the second half's own first
`Kh` bits, and the padded-repetition check is a list equality. -/
def bghsv2HatUnpackExplicit (input : List Bool) : List Bool :=
  match bghsv2DecodeFrame input with
  | none => []
  | some (payload, bits) =>
      match bghsv2DecodeMessage payload with
      | none => []
      | some (msg, T, Kh) =>
          if bits.length = 4 * (bits.length / 4) ∧ T ≤ bits.length / 4 ∧
              0 < Kh ∧ Kh ≤ bits.length / 4 ∧
              bits.drop (2 * (bits.length / 4)) =
                bghsv2RepeatedList (bits.length / 4)
                  ((bits.drop (2 * (bits.length / 4))).take Kh) then
            bghsv2SimEncode T
              (bghsv2Frame msg ++ (bits.drop (2 * (bits.length / 4))).take Kh)
          else []

end PCP.BGHSV05
