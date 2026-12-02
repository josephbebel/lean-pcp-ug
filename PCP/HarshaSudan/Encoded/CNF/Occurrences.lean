import PCP.HarshaSudan.Encoded.CNF.FrontierRoutingAddresses
import UniqueGames.DKKMS.WirePair

/-! Count literal occurrences in the Frontier source layout, including repeated literals. -/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS

/-- Count literal occurrences in the Frontier source layout, including repeated literals. -/
def sourceOccurrenceCount (z : List Bool) : List Bool :=
  List.replicate (frontierSourceOccurrenceCount (wirePairPrefix z) (wirePairSuffix z).length) true

theorem sourceOccurrenceCount_reflect (source : List Bool) (n : ℕ) :
    sourceOccurrenceCount (wirePair source (List.replicate n true)) =
      List.replicate (PCP.BenSassonSudan.CnfAlloc.occCount
        (frontierLayoutCNF source) n) true := by
  simp only [sourceOccurrenceCount, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, frontierSourceOccurrenceCount_eq_layout]

end
end PCP.HarshaSudan
