import PCP.HarshaSudan.Encoded.CNF.FrontierRoutingAddresses
import UniqueGames.DKKMS.WirePair

/-!
# Occupied targets of the routing permutation

In the routing pass of the source layout, an occupied leaf `i` (one carrying a literal,
`PCP.BenSassonSudan.CnfAlloc.leafLit`) is fed from the leaf `psrc φ i` of its variable's block
(`PCP.BenSassonSudan.CnfAlloc.psrc`). `sourceOccupiedImage` decides, by a scan over the leaves
`i < N`, whether an index `t` equals `psrc φ i` for some occupied leaf `i`. It is in `FP`, and
`sourceOccupiedImage_reflect` identifies its output.
-/

namespace PCP.HarshaSudan
section

open PCP.BenSassonSudan UniqueGames.DKKMS

/-- Test whether a unary target occurs among the occupied Frontier leaves below the unary bound. -/
def sourceOccupiedImage (z : List Bool) : List Bool :=
  let context := wirePairPrefix z
  let source := wirePairPrefix context
  let target := (wirePairSuffix context).length
  let bound := (wirePairSuffix z).length
  [(((List.range bound).filter fun i => (frontierLeafLiteral source i).isSome).map
    (frontierPrescribedSource source)).contains target]

/-- The scan returns `[b]`, where `b` says whether `t` lies in the image under `psrc φ` of the
occupied leaves below `N`. -/
theorem sourceOccupiedImage_reflect (source target : List Bool) (N : ℕ) :
    sourceOccupiedImage (wirePair (wirePair source target) (List.replicate N true)) =
      [(((List.range N).filter (fun i => (CnfAlloc.leafLit (frontierLayoutCNF source) i).isSome)).map
        (CnfAlloc.psrc (frontierLayoutCNF source))).contains target.length] := by
  simp only [sourceOccupiedImage, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, frontierLeafLiteral_eq_layout,
    Option.isSome_map]
  rw [funext (frontierPrescribedSource_eq_layout source)]

end
end PCP.HarshaSudan
