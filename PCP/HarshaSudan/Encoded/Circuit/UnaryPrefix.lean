import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

namespace PCP.HarshaSudan

/-- The maximal prefix of `1`s of a word. -/
def leadingOnesProgram (bits : List Bool) : List Bool :=
  bits.takeWhile id

theorem leadingOnesProgram_eq_takeWhile (bits : List Bool) :
    leadingOnesProgram bits = bits.takeWhile id := by
  rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem leadingOnesProgram_computableInPolyTime :
    ComputableInPolyTime leadingOnesProgram encBits encBits := by
  have h := listToBits.comp (takeWhileWithInput (pred := fun _ b => b)
    bitsToList (snd encBits encBool))
  apply h.of_enc_eq
  intro a
  rw [leadingOnesProgram_eq_takeWhile]
  rfl

theorem leadingOnesProgram_encode (n : ℕ) (tail : List Bool) :
    leadingOnesProgram ((List.replicate n true ++ [false]) ++ tail) =
      List.replicate n true := by
  unfold leadingOnesProgram
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

end PCP.HarshaSudan
