import PCP.HarshaSudan.Encoded.VerifierSource.SelectedControl
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierThirdCheck
import PCP.HarshaSudan.Encoded.Verifier.VarietyConstraint
import PCP.HarshaSudan.Encoded.APPrimeSource.ConstraintSelected

/-!
# Step (c) of the verifier: the variety constraint check

`sourceHSThirdCheckProgram` evaluates the third (variety) answer at every canonical node and then
checks the `GapPCS` (gap polynomial constraint satisfaction) constraint selected by the sampled
node rank, step (c) of the Harsha–Sudan verifier. It is in `FP`, and
`sourceHSThirdCheckProgram_packed` shows that on three answers of the expected width it reads the
third one.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open PCP.HarshaSudan UniqueGames.DKKMS

theorem frontierHSThirdCheck_eq_batch (C scale u : ℕ) (source answers : List Bool) (rank : ℕ)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hn : 0 < (frontierHSControl C scale source).2.1)
    (hcap : (frontierHSControl C scale source).2.1 ≤
      2 ^ (frontierSourceModuli C scale u source).1.length) :
    let controls := sourceHSControlProgram C scale source
    let d := (wirePairPrefix controls).length
    let N := (wirePairPrefix (wirePairSuffix controls)).length
    let q := (wirePairSuffix (wirePairSuffix controls)).length
    let graph := graphSourceSearchInput C scale u (wirePair source [])
    let outer := wirePairPrefix (wirePairPrefix (wirePairPrefix graph))
    let budget := List.replicate (hsAnswerBitBudget outer.length scale d N) false
    let batch := hsRawVarietyNodeBatchProgram scale (wirePair outer
      (wirePair (List.replicate (scale * N * d) false)
        (wirePair (List.replicate N true)
          (wirePair (List.replicate q true) (frontierFieldSlot budget.length answers 2)))))
    frontierHSThirdCheck C scale u source rank answers =
      frontierSourceGapPCSConstraint C scale u source rank batch := by
  let controls := frontierHSControl C scale source
  let outer := (frontierSourceModuli C scale u source).1
  let budget := hsAnswerBitBudget outer.length scale controls.1 controls.2.1
  have hs := frontierHSControl_eq_legacy C scale source hc
  have hf := frontierSourceModuli_eq_legacy C scale u source he hu hc
  have hb := frontierHSRawVarietyNodeBatch_eq_legacy scale outer
    (List.replicate (scale * controls.2.1 * controls.1) false)
    (List.replicate controls.2.1 true) (List.replicate controls.2.2 true)
    (frontierFieldSlot budget answers 2)
  simp only [List.length_replicate] at hb
  unfold frontierHSThirdCheck
  dsimp only
  rw [hb]
  simp only [controls, outer, budget, hs, hf, graphSourceSearchInput_eq_pair, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair, List.length_replicate]

/-- Step (c) on `wirePair source (wirePair pointRank answers)`: take the third block of `answers` (of width
`hsAnswerBitBudget`), evaluate it at every canonical node (`hsRawVarietyNodeBatchProgram`), and
check the `GapPCS` constraint at `pointRank` on those values (`sourceGapPCSConstraintProgram`). -/
noncomputable def sourceHSThirdCheckProgram (C scale u : ℕ)
    (z : List Bool) : List Bool :=
  let source := wirePairPrefix z
  let pointRank := wirePairPrefix (wirePairSuffix z)
  let answers := wirePairSuffix (wirePairSuffix z)
  let controls := sourceHSControlProgram C scale source
  let d := wirePairPrefix controls
  let N := List.replicate (wirePairPrefix (wirePairSuffix controls)).length true
  let q := List.replicate (wirePairSuffix (wirePairSuffix controls)).length true
  let graph := graphSourceSearchInput C scale u (wirePair source [])
  let outer := wirePairPrefix (wirePairPrefix (wirePairPrefix graph))
  let budget := List.replicate
    (hsAnswerBitBudget outer.length scale d.length N.length) false
  let rawThird := frontierFieldSlot budget.length answers 2
  let batch := hsRawVarietyNodeBatchProgram scale
    (wirePair outer (wirePair (List.replicate (scale * N.length * d.length) false)
      (wirePair N (wirePair q rawThird))))
  sourceGapPCSConstraintProgram C scale u
    (wirePair source (wirePair pointRank batch))

attribute [local irreducible] graphSourceSearchInput hsRawVarietyNodeBatchProgram
  sourceGapPCSConstraintProgram sourceHSControlProgram
  sourceHSThirdCheckProgram

/-- If the three answer words all have the width `hsAnswerBitBudget`, step (c) on their
concatenation evaluates the third word `words 2` at the nodes and checks the constraint on those
values. -/
theorem sourceHSThirdCheckProgram_packed (C scale u : ℕ)
    (source pointRank : List Bool) (words : Fin 3 → List Bool) :
    let controls := sourceHSControlProgram C scale source
    let d := wirePairPrefix controls
    let N := List.replicate (wirePairPrefix (wirePairSuffix controls)).length true
    let q := List.replicate (wirePairSuffix (wirePairSuffix controls)).length true
    let outer := wirePairPrefix (wirePairPrefix (wirePairPrefix
      (graphSourceSearchInput C scale u (wirePair source []))))
    let budget := List.replicate
      (hsAnswerBitBudget outer.length scale d.length N.length) false
    (∀ i, (words i).length = budget.length) →
      sourceHSThirdCheckProgram C scale u
        (wirePair source (wirePair pointRank (List.ofFn words).flatten)) =
      sourceGapPCSConstraintProgram C scale u
        (wirePair source (wirePair pointRank
          (hsRawVarietyNodeBatchProgram scale
            (wirePair outer
              (wirePair (List.replicate (scale * N.length * d.length) false)
                (wirePair N (wirePair q (words 2)))))))) := by
  dsimp only
  intro hwidth
  let controls := sourceHSControlProgram C scale source
  let d := wirePairPrefix controls
  let N := List.replicate (wirePairPrefix (wirePairSuffix controls)).length true
  let q := List.replicate (wirePairSuffix (wirePairSuffix controls)).length true
  let outer := wirePairPrefix (wirePairPrefix (wirePairPrefix
    (graphSourceSearchInput C scale u (wirePair source []))))
  let budget := List.replicate
    (hsAnswerBitBudget outer.length scale d.length N.length) false
  have hwords : ∀ b ∈ List.ofFn words, b.length = budget.length := by
    intro b hb
    rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩
    exact hwidth i
  have hblock : frontierFieldSlot budget.length (List.ofFn words).flatten 2 = words 2 := by
    have hi : 2 < (List.ofFn words).length := by simp
    have h := take_drop_flatten_of_length budget.length (List.ofFn words) hwords 2 hi
    simpa [frontierFieldSlot, Nat.mul_comm budget.length 2] using h
  simp only [sourceHSThirdCheckProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [hblock]

end BinaryPolynomial
end
end PCP.HarshaSudan
