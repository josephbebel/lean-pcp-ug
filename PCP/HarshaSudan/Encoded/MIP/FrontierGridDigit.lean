import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

namespace PCP.HarshaSudan

/-- The field word for one coordinate of a canonical grid node. -/
def frontierHSNodeDigit (width size rank i : ℕ) : List Bool :=
  (Cslib.BitString.lowBits width (rank / size ^ i % size)).reverse

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSNodeDigit_computableInPolyTime (i : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => frontierHSNodeDigit p.1 p.2.1 p.2.2 i)
      (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary)) encBits := by
  let rest := Turing.MultiTapeTM.encPair encUnary encUnary
  have hp := snd encUnary rest
  have hq := binary_div' (unary_to_binary.comp hp.snd')
    (unary_to_binary.comp ((unary_pow i).comp hp.fst'))
  have hd := binary_mod' hq (unary_to_binary.comp hp.fst')
  exact bitsReverse.comp (bitsLow (fst encUnary rest) hd)

end PCP.HarshaSudan
