import PCP.HarshaSudan.Encoded.VerifierSource.SelectedVarietyKey
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierQuestionKey
import PCP.HarshaSudan.Encoded.MIP.PlaneQuestion

/-!
# Outer question keys of the three-prover verifier

`sourceHSQuestionKeyProgram` computes the question key sent to each of the three provers: a point,
a plane, or a variety question, tagged so that keys of different kinds never coincide. The program
is in `FP`, and when the sampled coordinates fail the off-grid test all three keys are the same
zero point key (`sourceHSQuestionKeyProgram_onGrid`).
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS


open UniqueGames.DKKMS in
/-- The question key for prover `slot` on input `wirePair source tape`. Prover `0` gets the point key
`wirePair [] p` (`firstQuestionProgram`). When the off-grid flag is set, prover `1` gets the plane
question tagged `[false]` and prover `2` the variety question `sourceHSVarietyKeyProgram` tagged
`[true]`; otherwise both get the point key as well. -/
noncomputable def sourceHSQuestionKeyProgram (C scale u : ℕ) (slot : Fin 3)
    (input : List Bool) : List Bool :=
  let source := wirePairPrefix input
  let tape := wirePairSuffix input
  let graph := graphSourceSearchInput C scale u (wirePair source [])
  let outer := wirePairPrefix (wirePairPrefix (wirePairPrefix graph))
  let mm := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairPrefix (wirePairPrefix graph))))
  let m := List.replicate (mm.length + 3) false
  let queryInput := wirePair outer (wirePair m (wirePair (sourceHSGridRuler C source)
    (wirePair (List.replicate scale false) tape)))
  let pointKey := wirePair [] (firstQuestionProgram queryInput)
  let plane := planeQuestionProgram queryInput
  if slot = 0 then pointKey
  else if (wirePairPrefix plane).head? = some true then
    if slot = 1 then wirePair [false] (wirePairSuffix plane)
    else wirePair [true] (sourceHSVarietyKeyProgram C scale u input)
  else if (wirePairPrefix plane).head? = some false then pointKey
  else []

theorem sourceHSQuestionKeyProgram_eq_pair (C scale u : ℕ) (slot : Fin 3)
    (input : List Bool) :
    sourceHSQuestionKeyProgram C scale u slot input =
      let source := wirePairPrefix input
      let tape := wirePairSuffix input
      let graph := graphSourceSearchInput C scale u (wirePair source [])
      let outer := wirePairPrefix (wirePairPrefix (wirePairPrefix graph))
      let mm := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairPrefix (wirePairPrefix graph))))
      let m := List.replicate (mm.length + 3) false
      let queryInput := wirePair outer (wirePair m (wirePair (sourceHSGridRuler C source)
        (wirePair (List.replicate scale false) tape)))
      let pointKey := wirePair [] (firstQuestionProgram queryInput)
      let plane := planeQuestionProgram queryInput
      if slot = 0 then pointKey
      else if (wirePairPrefix plane).head? = some true then
        if slot = 1 then wirePair [false] (wirePairSuffix plane)
        else wirePair [true] (sourceHSVarietyKeyProgram C scale u input)
      else if (wirePairPrefix plane).head? = some false then pointKey
      else [] := by
  simp only [sourceHSQuestionKeyProgram]

theorem frontierHSPointQuestion_eq_legacy (C scale u : ℕ) (source tape : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hgrid : (frontierHSControl C scale source).2.1 <
      2 ^ (frontierSourceModuli C scale u source).1.length)
    (htape : (3 * (frontierSourceMM C scale (frontierTotalSourceSize source) + 3) + 2 + scale) *
        (frontierSourceModuli C scale u source).1.length ≤ tape.length) :
    sourceHSQuestionKeyProgram C scale u 0 (wirePair source tape) =
      wirePair [] (frontierHSPointQuestion C scale u source tape) := by
  let lower := (frontierSourceModuli C scale u source).1
  let m := frontierSourceMM C scale (frontierTotalSourceSize source) + 3
  let grid := (frontierHSControl C scale source).2.1
  have hf := frontierSourceModuli_eq_legacy C scale u source he hu hc
  have hg := frontierHSControl_eq_legacy C scale source hc
  have houter : wirePairPrefix (wirePairPrefix (wirePairPrefix (graphSourceSearchInput C scale u (wirePair source [])))) =
      lower := by
    simp only [lower, hf, graphSourceSearchInput_eq_pair, wirePairPrefix_wirePair]
  have hmm : (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairPrefix (wirePairPrefix
      (graphSourceSearchInput C scale u (wirePair source []))))))).length + 3 = m := by
    simp [m, graphSourceSearchInput_eq_pair, frontierSourceMM, frontierTotalSourceSize_eq_decode,
      sourceMMProgram_length]
  have hN : sourceHSGridRuler C source = List.replicate grid false := by
    simp only [grid, hg, sourceHSControlProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      sourceHSGridRuler, List.length_replicate]
  have hoff := frontierOffGrid_eq_legacy lower tape m grid scale hgrid htape
  rw [sourceHSQuestionKeyProgram_eq_pair]
  unfold frontierHSPointQuestion
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, houter, hmm, hN, firstQuestionProgram,
    List.length_replicate, ← hoff]
  cases frontierOffGrid lower.length m grid scale tape <;> rfl

theorem frontierHSPlaneQuestion_eq_legacy (C scale u : ℕ) (source tape : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hgrid : (frontierHSControl C scale source).2.1 <
      2 ^ (frontierSourceModuli C scale u source).1.length)
    (htape : (3 * (frontierSourceMM C scale (frontierTotalSourceSize source) + 3) + 2 + scale) *
        (frontierSourceModuli C scale u source).1.length ≤ tape.length) :
    let question := frontierHSPlaneQuestion C scale u source tape
    sourceHSQuestionKeyProgram C scale u 1 (wirePair source tape) =
      wirePair (if question.headD false then [false] else []) (question.drop 1) := by
  let lower := (frontierSourceModuli C scale u source).1
  let m := frontierSourceMM C scale (frontierTotalSourceSize source) + 3
  let grid := (frontierHSControl C scale source).2.1
  have hf := frontierSourceModuli_eq_legacy C scale u source he hu hc
  have hg := frontierHSControl_eq_legacy C scale source hc
  have houter : wirePairPrefix (wirePairPrefix (wirePairPrefix (graphSourceSearchInput C scale u (wirePair source [])))) =
      lower := by
    simp only [lower, hf, graphSourceSearchInput_eq_pair, wirePairPrefix_wirePair]
  have hmm : (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairPrefix (wirePairPrefix
      (graphSourceSearchInput C scale u (wirePair source []))))))).length + 3 = m := by
    simp [m, graphSourceSearchInput_eq_pair, frontierSourceMM, frontierTotalSourceSize_eq_decode,
      sourceMMProgram_length]
  have hN : sourceHSGridRuler C source = List.replicate grid false := by
    simp only [grid, hg, sourceHSControlProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      sourceHSGridRuler, List.length_replicate]
  have hoff := frontierOffGrid_eq_legacy lower tape m grid scale hgrid htape
  simp only [sourceHSQuestionKeyProgram_eq_pair, frontierHSPlaneQuestion, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    houter, hmm, hN, planeQuestionProgram, firstQuestionProgram,
    List.length_replicate, ← hoff]
  by_cases h : frontierOffGrid lower.length m grid scale tape = true
  · simp [h, lower, m, grid]
  · have hf' := Bool.eq_false_of_not_eq_true h
    simp [hf', lower, m, grid]

theorem frontierHSVarietyQuestion_eq_legacy (C scale u : ℕ) (source tape : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hgrid : (frontierHSControl C scale source).2.1 <
      2 ^ (frontierSourceModuli C scale u source).1.length)
    (htape : (3 * (frontierSourceMM C scale (frontierTotalSourceSize source) + 3) + 2 + scale) *
        (frontierSourceModuli C scale u source).1.length ≤ tape.length)
    (hn : 0 < (frontierHSControl C scale source).2.1)
    [Fact (Irreducible (modulus (frontierSourceModuli C scale u source).1))] :
    let old := sourceHSQuestionKeyProgram C scale u 2 (wirePair source tape)
    frontierHSVarietyQuestion C scale u source tape =
      if (wirePairPrefix old).isEmpty then false :: wirePairSuffix old
      else true :: (wirePairPrefix (wirePairSuffix old) ++ wirePairSuffix (wirePairSuffix old)) := by
  let lower := (frontierSourceModuli C scale u source).1
  let m := frontierSourceMM C scale (frontierTotalSourceSize source) + 3
  let grid := (frontierHSControl C scale source).2.1
  have hf := frontierSourceModuli_eq_legacy C scale u source he hu hc
  have hg := frontierHSControl_eq_legacy C scale source hc
  have houter : wirePairPrefix (wirePairPrefix (wirePairPrefix (graphSourceSearchInput C scale u (wirePair source [])))) =
      lower := by
    simp only [lower, hf, graphSourceSearchInput_eq_pair, wirePairPrefix_wirePair]
  have hmm : (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairPrefix (wirePairPrefix
      (graphSourceSearchInput C scale u (wirePair source []))))))).length + 3 = m := by
    simp [m, graphSourceSearchInput_eq_pair, frontierSourceMM, frontierTotalSourceSize_eq_decode,
      sourceMMProgram_length]
  have hN : sourceHSGridRuler C source = List.replicate grid false := by
    simp only [grid, hg, sourceHSControlProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      sourceHSGridRuler, List.length_replicate]
  have hoff := frontierOffGrid_eq_legacy lower tape m grid scale hgrid htape
  simp only [sourceHSQuestionKeyProgram_eq_pair, frontierHSVarietyQuestion, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    houter, hmm, hN, planeQuestionProgram, firstQuestionProgram,
    List.length_replicate, ← hoff]
  by_cases h : frontierOffGrid lower.length m grid scale tape = true
  · have hk := frontierHSVarietyKey_eq_legacy C scale u source tape he hu hc hn hgrid.le
    dsimp only at hk
    simp [h, lower, m, grid, ← hk]
  · have hf' := Bool.eq_false_of_not_eq_true h
    simp [hf', lower, m, grid]

attribute [local irreducible] graphSourceSearchInput sourceHSGridRuler
  firstQuestionProgram planeQuestionProgram sourceHSVarietyKeyProgram

theorem frontierHSOuterQuestionKey_eq_legacy (C scale u : ℕ) (slot : Fin 3) (source tape : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hgrid : (frontierHSControl C scale source).2.1 <
      2 ^ (frontierSourceModuli C scale u source).1.length)
    (htape : (3 * (frontierSourceMM C scale (frontierTotalSourceSize source) + 3) + 2 + scale) *
        (frontierSourceModuli C scale u source).1.length ≤ tape.length)
    (hn : 0 < (frontierHSControl C scale source).2.1)
    [Fact (Irreducible (modulus (frontierSourceModuli C scale u source).1))] :
    frontierHSOuterQuestionKey C scale u slot source tape =
      sourceHSQuestionKeyProgram C scale u slot (wirePair source tape) := by
  fin_cases slot
  · simpa [frontierHSOuterQuestionKey] using
      (frontierHSPointQuestion_eq_legacy C scale u source tape he hu hc hgrid htape).symm
  · simpa [frontierHSOuterQuestionKey] using
      (frontierHSPlaneQuestion_eq_legacy C scale u source tape he hu hc hgrid htape).symm
  · let lower := (frontierSourceModuli C scale u source).1
    let m := frontierSourceMM C scale (frontierTotalSourceSize source) + 3
    let grid := (frontierHSControl C scale source).2.1
    have hf := frontierSourceModuli_eq_legacy C scale u source he hu hc
    have hg := frontierHSControl_eq_legacy C scale source hc
    have houter : wirePairPrefix (wirePairPrefix (wirePairPrefix (graphSourceSearchInput C scale u (wirePair source [])))) =
        lower := by
      simp only [lower, hf, graphSourceSearchInput_eq_pair, wirePairPrefix_wirePair]
    have hmm : (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairPrefix (wirePairPrefix
        (graphSourceSearchInput C scale u (wirePair source []))))))).length + 3 = m := by
      simp [m, graphSourceSearchInput_eq_pair, frontierSourceMM, frontierTotalSourceSize_eq_decode,
        sourceMMProgram_length]
    have hN : sourceHSGridRuler C source = List.replicate grid false := by
      simp only [grid, hg, sourceHSControlProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
        sourceHSGridRuler, List.length_replicate]
    have hoff := frontierOffGrid_eq_legacy lower tape m grid scale hgrid htape
    have hk := frontierHSVarietyKey_eq_legacy C scale u source tape he hu hc hn hgrid.le
    dsimp only at hk
    simp only [frontierHSOuterQuestionKey, sourceHSQuestionKeyProgram_eq_pair, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      houter, hmm, hN, planeQuestionProgram, firstQuestionProgram, List.length_replicate, ← hoff]
    cases h : frontierOffGrid lower.length m grid scale tape <;>
      simp [h, lower, m, grid, ← hk]

/-- When the off-grid test fails, all three question keys equal the zero point key
`wirePair [] (List.replicate (|outer| · |m|) false)`. -/
theorem sourceHSQuestionKeyProgram_onGrid (C scale u : ℕ) (input : List Bool) :
    let graph := graphSourceSearchInput C scale u (wirePair (wirePairPrefix input) [])
    let outer := wirePairPrefix (wirePairPrefix (wirePairPrefix graph))
    let mm := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairPrefix (wirePairPrefix graph))))
    let m := List.replicate (mm.length + 3) false
    offGridProgram
      (wirePair (wirePair outer (wirePair m (wirePair (sourceHSGridRuler C (wirePairPrefix input))
        (wirePairSuffix input)))) (List.replicate scale false)) = [false] →
      ∀ slot : Fin 3, sourceHSQuestionKeyProgram C scale u slot input =
        wirePair [] (List.replicate (outer.length * m.length) false) := by
  intro graph outer mm m hflag slot
  have hp := firstQuestionProgram_false outer m
    (sourceHSGridRuler C (wirePairPrefix input)) (List.replicate scale false)
    (wirePairSuffix input) hflag
  have hpl := planeQuestionProgram_false outer m
    (sourceHSGridRuler C (wirePairPrefix input)) (List.replicate scale false)
    (wirePairSuffix input) hflag
  dsimp only [graph, outer, mm, m] at hp hpl ⊢
  fin_cases slot <;>
    simp [sourceHSQuestionKeyProgram_eq_pair, hp, hpl]

end BinaryPolynomial
end
end PCP.HarshaSudan
