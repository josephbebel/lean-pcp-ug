import PCP.HarshaSudan.Encoded.CNF.FrontierRoutingAddresses
import UniqueGames.DKKMS.WirePair

/-! Tree usage in the Frontier source layout. -/

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

/-- Test whether any source clause uses the requested node at the given subtree size. -/
def sourceTreeUsage (z : List Bool) : List Bool :=
  let address := wirePairSuffix z
  [frontierTreeUsage (wirePairPrefix z) (wirePairPrefix address).length (wirePairSuffix address).length]

theorem sourceTreeUsage_reflect (source : List Bool) (k i q : ℕ)
    (hk : PCP.BenSassonSudan.layoutBudget
      (frontierLayoutCNF source) ≤ 2 ^ k) :
    sourceTreeUsage (wirePair source
      (wirePair (List.replicate (2 ^ i) true) (List.replicate q true))) =
      [(PCP.BenSassonSudan.CnfAlloc.layout
        (frontierLayoutCNF source) k hk).usedNode i q] := by
  simp only [sourceTreeUsage, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate, frontierTreeUsage_eq_layout source k i q hk]

end PCP.HarshaSudan
