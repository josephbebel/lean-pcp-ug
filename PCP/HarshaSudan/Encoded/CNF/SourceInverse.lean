import PCP.HarshaSudan.Encoded.CNF.UnusedTarget

/-! Compute the preimage of a target in the Frontier source routing permutation. -/

namespace PCP.HarshaSudan
section

open PCP.BenSassonSudan UniqueGames.DKKMS

/-- Read the inverse routing address, returning the unary bound when no preimage exists. -/
def sourceInverse (z : List Bool) : List Bool :=
  let query := wirePairPrefix z
  let source := wirePairPrefix query
  let target := (wirePairSuffix query).length
  let bound := (wirePairSuffix z).length
  List.replicate (frontierRoutingInverse bound (frontierSourceRouting source bound) target) true

/-- The inverse scan returns the first `j < N` with
`canonicalInjExtension N (psrc φ) occupied j = m`, in unary, or `N` if there is none. -/
theorem sourceInverse_reflect (source : List Bool) (N m : ℕ) :
    sourceInverse (wirePair (wirePair source (List.replicate m true)) (List.replicate N true)) =
      List.replicate (((List.range N).find? (fun j => decide
        (CnfAlloc.canonicalInjExtension N (CnfAlloc.psrc (frontierLayoutCNF source))
          (fun v => (CnfAlloc.leafLit (frontierLayoutCNF source) v).isSome) j = m))).getD N)
        true := by
  simp only [sourceInverse, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, frontierRoutingInverse, frontierSourceRouting_eq_layout]

end
end PCP.HarshaSudan
