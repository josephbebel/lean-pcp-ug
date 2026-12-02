import PCP.HarshaSudan.Encoded.Verifier.TapeConsistency
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierFullAccept
import PCP.HarshaSudan.Encoded.VerifierSource.AnswerPrefix
import PCP.HarshaSudan.Encoded.VerifierSource.ThirdSelected
import PCP.HarshaSudan.Encoded.MIP.TailRank

/-!
# The verdict of the three-prover verifier

`sourceHSFullAcceptProgram` is the verdict of the Harsha–Sudan three-prover verifier on a 3SAT
input, a random tape and three answers of common width. `sourceHSVerifierAcceptProgram` handles
small inputs separately: when the 3SAT size is at least a fixed threshold it uses this verdict, and
below the threshold it decides satisfiability by searching all assignments
(`sourceHSVerifierAcceptProgram_reflect`).
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open PCP.HarshaSudan UniqueGames.DKKMS

theorem frontierHSVerifierAccept_reflect (C scale u threshold : ℕ)
    (source tape answers : List Bool) :
    frontierHSVerifierAccept C scale u threshold source tape answers = true ↔
      if threshold ≤ frontierTotalSourceSize source
      then frontierHSFullAccept C scale u source tape answers = true
      else source ∈ frontierThreeSATLanguage := by
  unfold frontierHSVerifierAccept
  split_ifs with h
  · rfl
  · have hs : frontierTotalSourceSize source ≤ threshold := by
      omega
    rw [boundedEncodedDecision_getD, boundedEncodedDecision_eq_true_iff_frontier]
    simp [hs]

/-- Combine the two checks when the off-grid flag is set. An empty flag yields no verdict. -/
def joinSourceHSChecks (offGrid consistency constraint : List Bool) : List Bool :=
  match offGrid.head? with
  | some true => [consistency.headD false && constraint.headD false]
  | some false => [true]
  | none => []

/-- The verdict on `wirePair source (wirePair tape answers)`: when every sampled variety coordinate lies off
the grid (`offGridProgram`), accept exactly when both the consistency check
`sourceHSConsistencyProgram` and the variety constraint check `sourceHSThirdCheckProgram` pass;
otherwise accept. -/
noncomputable def sourceHSFullAcceptProgram (C scale u : ℕ)
    (z : List Bool) (frontierThird : Bool := false) : List Bool :=
  let source := wirePairPrefix z
  let tape := wirePairPrefix (wirePairSuffix z)
  let answers := wirePairSuffix (wirePairSuffix z)
  let graph := graphSourceSearchInput C scale u (wirePair source [])
  let outer := wirePairPrefix (wirePairPrefix (wirePairPrefix graph))
  let m := List.replicate
    ((sourceMMProgram C scale (sourceSizeRuler source)).length + 3) false
  let N := sourceHSGridRuler C source
  let offGrid := bif frontierThird then [frontierOffGrid outer.length m.length N.length scale tape]
    else offGridProgram (wirePair (wirePair outer (wirePair m (wirePair N tape))) (List.replicate scale false))
  let raw := bif frontierThird then frontierHSAnswerPrefix C scale u source answers
    else sourceHSAnswerPrefixProgram C scale u (wirePair source answers)
  let rank := bif frontierThird then List.replicate (frontierSourceMIPTailRank C scale u source tape) true
    else sourceMIPTailRankProgram C scale u (wirePair source tape)
  let consistency := bif frontierThird then [frontierSourceHSConsistency C scale u source tape raw]
    else sourceHSConsistencyProgram C scale u (wirePair source (wirePair tape raw))
  let constraint := bif frontierThird then [frontierHSThirdCheck C scale u source rank.length raw]
    else sourceHSThirdCheckProgram C scale u (wirePair source (wirePair rank raw))
  joinSourceHSChecks offGrid consistency constraint

theorem frontierHSFullAccept_eq_frontier_dispatch (C scale u : ℕ)
    (source tape answers : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    [frontierHSFullAccept C scale u source tape answers] =
      sourceHSFullAcceptProgram C scale u (wirePair source (wirePair tape answers)) true := by
  have hf := frontierSourceModuli_eq_legacy C scale u source he hu hc
  have hg := frontierHSControl_eq_legacy C scale source hc
  have hm : frontierSourceMM C scale (frontierTotalSourceSize source) =
      (sourceMMProgram C scale (sourceSizeRuler source)).length := by
    simp [frontierSourceMM, frontierTotalSourceSize_eq_decode, sourceMMProgram_length]
  simp only [frontierHSFullAccept, sourceHSFullAcceptProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    Bool.cond_true, hf, hg, hm, graphSourceSearchInput_eq_pair, sourceHSControlProgram, sourceHSDegreeRuler, sourceHSGridRuler, List.length_replicate]
  generalize frontierOffGrid _ _ _ _ _ = off
  generalize frontierSourceHSConsistency _ _ _ _ _ _ = consistent
  generalize frontierHSThirdCheck _ _ _ _ _ _ = constraint
  cases off <;> cases consistent <;> cases constraint <;> rfl

attribute [local irreducible] graphSourceSearchInput sourceHSAnswerPrefixProgram
  sourceMIPTailRankProgram sourceHSConsistencyProgram sourceHSThirdCheckProgram
  offGridProgram

/-- The verifier with small inputs handled separately: if the 3SAT size of the source is at least
`threshold`, the verdict `sourceHSFullAcceptProgram`; otherwise whether the source formula is
satisfiable, decided by searching all assignments (`boundedEncodedDecision`). -/
noncomputable def sourceHSVerifierAcceptProgram (C scale u threshold : ℕ)
    (z : List Bool) : List Bool :=
  let source := wirePairPrefix z
  if threshold ≤ frontierTotalSourceSize source then sourceHSFullAcceptProgram C scale u z
  else boundedEncodedDecision threshold source


/-- `sourceHSVerifierAcceptProgram` accepts exactly when `sourceHSFullAcceptProgram` does, if the
3SAT size is at least `threshold`, and exactly when the source is satisfiable otherwise. -/
theorem sourceHSVerifierAcceptProgram_reflect (C scale u threshold : ℕ)
    (source tape answers : List Bool) :
    sourceHSVerifierAcceptProgram C scale u threshold
      (wirePair source (wirePair tape answers)) = [true] ↔
      if threshold ≤ frontierTotalSourceSize source
      then sourceHSFullAcceptProgram C scale u
        (wirePair source (wirePair tape answers)) = [true]
      else source ∈ frontierThreeSATLanguage := by
  by_cases hn : threshold ≤ frontierTotalSourceSize source
  · simp [sourceHSVerifierAcceptProgram, hn]
  · have hsmall : frontierTotalSourceSize source ≤ threshold := by omega
    simp [sourceHSVerifierAcceptProgram, hn,
      boundedEncodedDecision_eq_true_iff_frontier, hsmall]


end BinaryPolynomial
end
end PCP.HarshaSudan

