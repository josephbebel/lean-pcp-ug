import PCP.HarshaSudan.Encoded.Graph.SourceTheoremColor
import PCP.HarshaSudan.Encoded.Graph.HomogeneousVector
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierTH
import PCP.HarshaSudan.Encoded.Graph.FrontierSourceSearch
import PCP.HarshaSudan.Encoded.APPrimeSource.EmbeddedTuple
import PCP.HarshaSudan.Encoded.APPrime.FrontierTuple

/-!
# The theorem color at a graph query tuple

`sourceTHWordProgram` evaluates the theorem color `T` of the `AP'` instance built from the encoded
3SAT source at a packed graph query tuple: it looks the tuple up in the Galois graph
(`graphSourceSearchProgram`), computes the rule port word of the source CNF circuit
(`sourceRulePorts`) at the vertex found, reads off the inner-field color
(`encodedGraphTheoremColorWord`), and maps it into the outer field by evaluation at the
embedding root `beta`. The theorem `sourceTHWordProgram_decode` shows that its output
word is the field embedding of the inner color.
-/

namespace PCP.HarshaSudan
section

open BinaryPolynomial UniqueGames.DKKMS

open PCP.BenSassonSudan UniqueGames.DKKMS in
theorem frontierGraphTheoremOuterWord_eq_legacy (C scale : ℕ)
    (source lower metadata layer outer beta : List Bool) (hit : Bool)
    (word : List Bool) :
    let packet := wirePair (wirePair [hit] metadata) (wirePair word.reverse layer)
    let ports := sourceRulePorts C scale
      (wirePair (wirePair source (List.replicate layer.length true)) word)
    let color := encodedGraphTheoremColorWord (wirePair lower (wirePair packet ports))
    frontierGraphTheoremOuterWord C scale source lower packet outer beta =
      padCoefficientWord outer.length (frontierEval outer beta color) := by
  dsimp only
  rw [frontierGraphTheoremOuterWord,
    frontierGraphTheoremColorWord_eq_legacy C scale source lower metadata layer hit word]
  rw [padCoefficientWord_eq_append _ _ (frontierEval_length_le _ _ _)]

theorem frontierSourceTHWordAtRank_eq_query (C scale u : ℕ) (source : List Bool) (rank : ℕ)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    frontierSourceTHWordAtRank C scale u source rank =
      frontierSourceTHWord C scale u source
        (apPrimeEmbeddedTupleProgram C scale u (wirePair source (List.replicate rank true))) := by
  let fields := frontierSourceModuli C scale u source
  let cap := sourceOuterCapProgram C scale u source
  let m := (sourceMMProgram C scale (sourceSizeRuler source)).length
  have hf : frontierSourceE C scale (frontierTotalSourceSize source) =
      (sourceEProgram C scale (sourceSizeRuler source)).length := by
    simp [frontierSourceE, frontierSourceMM, frontierTotalSourceSize_eq_decode, sourceEProgram_length]
  have hinner : 2 ^ fields.2.length ≤ (sourceCapProgram C scale source).length := by
    simpa only [fields, frontierSourceModuli, frontierPrimitiveModulusSearch_length, hf] using hc
  have hm : frontierSourceMM C scale (frontierTotalSourceSize source) = m := by
    simp [m, frontierSourceMM, frontierTotalSourceSize_eq_decode, sourceMMProgram_length]
  have hfields := frontierSourceModuli_eq_legacy C scale u source he hu hc
  have hroot := frontierRootSearch_eq_legacy fields.1 fields.2 cap
  have hquery := frontierEmbeddedGridTuple_eq_fold C scale source fields.2 fields.1
    (frontierRootSearch fields.1 fields.2 cap.length) m rank hinner
  change frontierEmbeddedGridTuple fields.1 (frontierRootSearch fields.1 fields.2 cap.length)
    fields.2.length m rank = _ at hquery
  have hlegacy : frontierEmbeddedGridTuple fields.1 (frontierRootSearch fields.1 fields.2 cap.length)
      fields.2.length m rank =
      apPrimeEmbeddedTupleProgram C scale u (wirePair source (List.replicate rank true)) := by
    rw [hquery, hroot]
    simp only [fields, hfields, cap, apPrimeEmbeddedTupleProgram, graphSourceSearchInput_eq_pair,
      wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate, m]
    have hdim (n : ℕ) :
        List.replicate (n + 2) false = List.replicate n false ++ [false, false] := by
      rw [List.replicate_add]
      rfl
    rw [hdim]
  dsimp only [frontierSourceTHWordAtRank]
  rw [hm]
  exact congrArg (frontierSourceTHWord C scale u source) hlegacy

/-- The theorem color at a packed graph query tuple, as an outer coefficient word, on input
`wirePair source tuple`. The graph lookup, the rule port word, the inner color and the embedding
root `beta` are all computed from the encoded source; the inner color is evaluated at `beta` and
padded to the width of the outer modulus. -/
noncomputable def sourceTHWordProgram (C scale u : ℕ) (z : List Bool) : List Bool :=
  let source := wirePairPrefix z
  let graphInput := graphSourceSearchInput C scale u z
  let field := wirePairPrefix (wirePairPrefix graphInput)
  let outer := wirePairPrefix field
  let beta := wirePairPrefix (wirePairSuffix field)
  let inner := wirePairPrefix (wirePairSuffix (wirePairSuffix field))
  let packet := graphSourceSearchProgram C scale u z
  let payload := wirePairSuffix packet
  let cube := wirePairPrefix payload
  let layer := wirePairSuffix payload
  let routeLayer := List.replicate layer.length true
  let ports := sourceRulePorts C scale
    (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.wirePair source routeLayer) cube.reverse)
  let color := encodedGraphTheoremColorWord
    (UniqueGames.DKKMS.wirePair inner (UniqueGames.DKKMS.wirePair packet ports))
  padCoefficientWord outer.length (frontierEval outer beta color)

theorem frontierSourceTHWord_eq_legacy (C scale u : ℕ) (source query : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (word : List Bool)
    (hit : Bool) (metadata layer : List Bool)
    (hp : graphSourceSearchProgram C scale u (wirePair source query) =
      wirePair (wirePair [hit] metadata) (wirePair word.reverse layer)) :
    frontierSourceTHWord C scale u source query = sourceTHWordProgram C scale u (wirePair source query) := by
  let fields := frontierSourceModuli C scale u source
  let cap := sourceOuterCapProgram C scale u source
  have hf : frontierSourceE C scale (frontierTotalSourceSize source) =
      (sourceEProgram C scale (sourceSizeRuler source)).length := by
    simp [frontierSourceE, frontierSourceMM, frontierTotalSourceSize_eq_decode, sourceEProgram_length]
  have hroot := frontierRootSearch_eq_legacy fields.1 fields.2 cap
  have hpacket :
      frontierSourceGraphSearch C scale source query fields.1
        (frontierRootSearch fields.1 fields.2 cap.length) fields.2 =
        graphSourceSearchProgram C scale u (wirePair source query) :=
    frontierSourceGraphSearchProgram_eq_legacy C scale u source query he hu hc
  have hfields := frontierSourceModuli_eq_legacy C scale u source he hu hc
  change frontierGraphTheoremOuterWord C scale source fields.2 _ fields.1 _ = _
  rw [hpacket, hroot, hp]
  have hword := frontierGraphTheoremOuterWord_eq_legacy C scale source fields.2 metadata layer fields.1
    (rootSearchProgram (wirePair (wirePair fields.1 fields.2) cap)) hit word
  rw [hword]
  simp only [fields, hfields, cap, sourceTHWordProgram, graphSourceSearchInput_eq_pair,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, hp, List.reverse_reverse]

theorem frontierSourceTHWord_eq_legacy_of_packet (C scale u : ℕ) (source query : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hit : Bool) (metadata cube layer : List Bool)
    (hp : graphSourceSearchProgram C scale u (wirePair source query) =
      wirePair (wirePair [hit] metadata) (wirePair cube layer)) :
    frontierSourceTHWord C scale u source query = sourceTHWordProgram C scale u (wirePair source query) := by
  apply frontierSourceTHWord_eq_legacy C scale u source query he hu hc cube.reverse hit metadata layer
  simpa only [List.reverse_reverse] using hp

attribute [local irreducible] graphSourceSearchInput graphSourceSearchProgram
  sourceRulePorts encodedGraphTheoremColorWord frontierEval

theorem sourceTHWordProgram_length (C scale u : ℕ) (z : List Bool) :
    (sourceTHWordProgram C scale u z).length =
      (wirePairPrefix (wirePairPrefix (wirePairPrefix (graphSourceSearchInput C scale u z)))).length := by
  simp only [sourceTHWordProgram]
  exact padCoefficientWord_length _ _

/-- The output word decodes, in the outer field, to the inner theorem color selected by the
graph lookup evaluated at the embedding root `beta`. -/
theorem sourceTHWordProgram_decode (C scale u : ℕ) (z : List Bool) :
    let source := wirePairPrefix z
    let graphInput := graphSourceSearchInput C scale u z
    let field := wirePairPrefix (wirePairPrefix graphInput)
    let outer := wirePairPrefix field
    let beta := wirePairPrefix (wirePairSuffix field)
    let inner := wirePairPrefix (wirePairSuffix (wirePairSuffix field))
    let packet := graphSourceSearchProgram C scale u z
    let payload := wirePairSuffix packet
    let cube := wirePairPrefix payload
    let layer := wirePairSuffix payload
    let routeLayer := List.replicate layer.length true
    let ports := sourceRulePorts C scale
      (wirePair (wirePair source routeLayer) cube.reverse)
    let color := encodedGraphTheoremColorWord (wirePair inner (wirePair packet ports))
    AdjoinRoot.mk (modulus outer) (decode (sourceTHWordProgram C scale u z)) =
      Polynomial.aeval (AdjoinRoot.mk (modulus outer) (decode beta))
        (decode color) := by
  dsimp only
  unfold sourceTHWordProgram
  rw [decode_padCoefficientWord _ _ (frontierEval_length_le _ _ _)]
  exact frontierEval_reflect _ _ _

end
end PCP.HarshaSudan
