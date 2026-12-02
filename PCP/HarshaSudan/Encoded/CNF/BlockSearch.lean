import PCP.HarshaSudan.Encoded.CNF.FrontierRoutingAddresses
import UniqueGames.DKKMS.WirePair

/-! Unary block numbers and addresses for the Frontier source layout. -/

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

/-- The number of variable and clause blocks of the source formula, in unary
(`PCP.BenSassonSudan.CnfAlloc.numBlocks`). -/
noncomputable def sourceBlockCount (source : List Bool) : List Bool :=
  List.replicate (frontierLayoutNumVars source + (frontierLayoutClauses source).length) true

theorem sourceBlockCount_reflect (source : List Bool) :
    sourceBlockCount source = List.replicate
      (PCP.BenSassonSudan.CnfAlloc.numBlocks
        (frontierLayoutCNF source)) true := by
  simp only [sourceBlockCount, frontierLayoutNumVars_eq_layout, frontierLayoutCNF, List.length_map,
    PCP.BenSassonSudan.CnfAlloc.numBlocks]

/-- Find the Frontier block containing a unary leaf address and return its index in unary. -/
def sourceBlockSearch (z : List Bool) : List Bool :=
  List.replicate (frontierBlockSearch (wirePairPrefix z) (wirePairSuffix z).length) true

theorem sourceBlockSearch_reflect (source : List Bool) (n : ℕ) :
    sourceBlockSearch (wirePair source (List.replicate n true)) =
      List.replicate (PCP.BenSassonSudan.CnfAlloc.leafIdx (frontierLayoutCNF source) n) true := by
  simp only [sourceBlockSearch, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, frontierBlockSearch_eq_layout]

end PCP.HarshaSudan
