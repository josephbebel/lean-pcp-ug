import UniqueGames.DKKMS.WirePairReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# The capped size of the coefficient box
-/

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

/-- On input `wirePair cap (wirePair D r)`, return a zero word of length
`min cap.length ((D.length + 1) ^ r.length)`. -/
def hsCappedBoxProgram (z : List Bool) : List Bool :=
  let cap := wirePairPrefix z
  let args := wirePairSuffix z
  let D := wirePairPrefix args
  let r := wirePairSuffix args
  List.replicate (min cap.length ((D.length + 1) ^ r.length)) false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem hsCappedBoxProgram_computableInPolyTime :
    ComputableInPolyTime hsCappedBoxProgram encBits encBits := by
  have hcap := length_bits.comp wirePairPrefix_computableInPolyTime
  have hD := hcap.comp wirePairSuffix_computableInPolyTime
  have hr := length_bits.comp
    (wirePairSuffix_computableInPolyTime.comp wirePairSuffix_computableInPolyTime)
  have hbase := unary_to_binary.comp (unary_add' hD (const 1))
  exact (bitsReplicate false).comp (binary_min_unary' hcap (binary_pow' hbase hr))

theorem hsCappedBoxProgram_reflect (cap D r : List Bool) :
    hsCappedBoxProgram (wirePair cap (wirePair D r)) =
      List.replicate (min cap.length ((D.length + 1) ^ r.length)) false := by
  simp only [hsCappedBoxProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

end PCP.HarshaSudan
