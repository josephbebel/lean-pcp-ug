import PCP.HarshaSudan.Encoded.CNF.FrontierRulePorts

/-!
# The root check

The evaluation pass of the source layout ends with the unary check
`PCP.BenSassonSudan.CnfLayout.rootAccept`: at each of the two children of the root of the
evaluation tree (the words numbered `0` and `1`), the answer bit must be `true` if that child's
subtree contains a clause block. `sourceRootProgram` computes the verdict from the Frontier
source layout and cube word.
-/

namespace PCP.HarshaSudan
section

open PCP.BenSassonSudan UniqueGames.DKKMS


/-- The root check at a cube word `u` with answer bit `a`, on input `wirePair (wirePair source u) [a]`. The
subtree size `2^(k-1)` and the number of `u` are computed from the source. -/
def sourceRootProgram (C scale : ℕ) (z : List Bool) : List Bool :=
  let query := UniqueGames.DKKMS.wirePairPrefix z
  [frontierRootAccept C scale (UniqueGames.DKKMS.wirePairPrefix query)
    (UniqueGames.DKKMS.wirePairSuffix query) ((UniqueGames.DKKMS.wirePairSuffix z).headD false)]

/-- The packed root check implements the root predicate of the Frontier source layout. -/
theorem sourceRootProgram_reflect (C scale : ℕ) (source : List Bool)
    (hk : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) (a : Bool) :
    sourceRootProgram C scale (wirePair (wirePair source (List.ofFn u)) [a]) =
      [(CnfAlloc.layout (frontierLayoutCNF source)
        (frontierSourceCubeDimension C scale source) hk).rootAccept u a] := by
  simp only [sourceRootProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.headD_cons]
  exact congrArg (fun verdict => [verdict])
    (frontierRootAccept_eq_layout C scale source (CnfAlloc.k_pos _ hk) hk u a)

/-- Read the source and cube word from a packed input and emit the root rule ports. -/
def sourceRootRulePorts (C scale : ℕ) (z : List Bool) : List Bool :=
  frontierSourceRootRulePorts C scale (wirePairPrefix z) (wirePairSuffix z)

@[simp] theorem sourceRootRulePorts_wirePair (C scale : ℕ) (source word : List Bool) :
    sourceRootRulePorts C scale (wirePair source word) =
      frontierSourceRootRulePorts C scale source word := by
  simp only [sourceRootRulePorts, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

end
end PCP.HarshaSudan
