import PCP.HarshaSudan.Encoded.FrontierField.RootSearch
import UniqueGames.DKKMS.WirePair

namespace PCP.HarshaSudan.BinaryPolynomial

open UniqueGames.DKKMS

/-- Read the two moduli and the unary cap from the wire packet, then run the Frontier root scan. -/
def rootSearchProgram (z : List Bool) : List Bool :=
  let fields := wirePairPrefix z
  frontierRootSearch (wirePairPrefix fields) (wirePairSuffix fields) (wirePairSuffix z).length

theorem rootSearchProgram_wirePair (outer inner cap : List Bool) :
    rootSearchProgram (wirePair (wirePair outer inner) cap) =
      frontierRootSearch outer inner cap.length := by
  simp only [rootSearchProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

end PCP.HarshaSudan.BinaryPolynomial
