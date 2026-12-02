import PCP.HarshaSudan.Encoded.CNF.FrontierRoutingAddresses
import UniqueGames.DKKMS.WirePair

/-! Complete the prescribed Frontier leaf addresses to a routing permutation. -/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS PCP.BenSassonSudan

/-- Fill unused addresses in order below an explicit address bound. -/
def frontierSourceRouting (source : List Bool) (bound i : ℕ) : ℕ :=
  CnfAlloc.canonicalInjExtension bound (frontierPrescribedSource source)
    (fun j => (frontierLeafLiteral source j).isSome) i

theorem frontierSourceRouting_eq_layout (source : List Bool) (bound : ℕ) :
    frontierSourceRouting source bound =
      CnfAlloc.canonicalInjExtension bound (CnfAlloc.psrc (frontierLayoutCNF source))
        (fun j => (CnfAlloc.leafLit (frontierLayoutCNF source) j).isSome) := by
  funext i
  simp only [frontierSourceRouting, frontierLeafLiteral_eq_layout, Option.isSome_map]
  rw [funext (frontierPrescribedSource_eq_layout source)]


/-- Complete the routing for a source, leaf and unary address bound. -/
def sourceRouting (z : List Bool) : List Bool :=
  let query := wirePairPrefix z
  let source := wirePairPrefix query
  let n := (wirePairSuffix query).length
  let bound := (wirePairSuffix z).length
  List.replicate (frontierSourceRouting source bound n) true

theorem sourceRouting_reflect (source : List Bool) (N n : ℕ) :
    sourceRouting (wirePair (wirePair source (List.replicate n true)) (List.replicate N true)) =
      List.replicate (CnfAlloc.canonicalInjExtension N
        (CnfAlloc.psrc (frontierLayoutCNF source))
        (fun j => (CnfAlloc.leafLit (frontierLayoutCNF source) j).isSome) n) true := by
  simp only [sourceRouting, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, frontierSourceRouting_eq_layout]

end
end PCP.HarshaSudan
