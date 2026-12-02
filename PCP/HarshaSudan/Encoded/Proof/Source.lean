import PCP.HarshaSudan.Encoded.Proof.CellKey
import PCP.HarshaSudan.Encoded.Proof.FrontierSource
import PCP.HarshaSudan.Encoded.Proof.Compaction
import PCP.HarshaSudan.Encoded.Recompression.Decision

/-!
# The proof of the second compression and its reader

The second application of the Arora–Sudan composition yields a nine-prover MIP. Each distinct
prover and question pair has a dense first-occurrence address in the Frontier proof table.
Every strategy has a proof with one fixed-width block per cell, and the proof reader recovers
the nine answers on each random tape in polynomial time.
-/

namespace PCP.HarshaSudan
open AroraSudan UniqueGames.DKKMS


namespace BinaryPolynomial

attribute [local irreducible] sourceRecompressedRandomnessProgram sourceRecompressedConfigProgram
  sourceRecompressedCapProgram sourceRecompressedQuestionProgram
  sourceRecompressedDegreeProgram primeAnswerWidthValue



theorem frontierRecompressedProofAnswers_oracle (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source proof : List Bool) :
    let w := sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
    ∃ answer : Fin 9 → List Bool → Fin w → Bool, ∀ tape : List Bool,
      frontierRecompressedProofAnswers C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (source, tape, proof) =
      (List.ofFn fun slot : Fin 9 => List.ofFn (answer slot
        (frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ
          z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot source tape))).flatten := by
  let r := (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length
  let w := sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  let key := fun i => frontierRecompressedOccurrence C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source (List.replicate i true))
  let answer : Fin 9 → List Bool → Fin w → Bool := fun slot question bit =>
    (proofReadBlock w (proofKeyAddress (9 * 2 ^ r) key (proofCellKey slot.val question))
      proof)[bit.val]'(by rw [proofReadBlock_length]; exact bit.isLt)
  refine ⟨answer, fun tape => ?_⟩
  unfold frontierRecompressedProofAnswers
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext slot
  simp only [frontierRecompressedAddress, frontierRecompressedRandomness_eq_source,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  apply List.ext_getElem
  · simp only [proofReadBlock_length, List.length_ofFn]
  · intro i hi hi'
    simp only [List.getElem_ofFn, answer]
    rfl

/-- Indexing the Frontier occurrence list recovers the corresponding prover and question. -/
theorem frontierRecompressedOccurrence_eq (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) (rank : ℕ) (slot : Fin 9) :
    frontierRecompressedOccurrence C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
      (wirePair source (List.replicate (9*rank+slot.val) true)) =
      proofCellKey slot.val (frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot
        source (Cslib.BitString.lowBits (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
          z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length rank)) := by
  have hmod : (9*rank+slot.val)%9=slot.val := by omega
  have hdiv : (9*rank+slot.val)/9=rank := by omega
  simp only [frontierRecompressedOccurrence, frontierRecompressedRandomness_eq_source,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate, hmod, hdiv]
  fin_cases slot <;> simp

theorem frontierRecompressedOccurrence_ofFn (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) :
    let r := (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length
    ∀ (R : RandTape r) (slot : Fin 9),
      frontierRecompressedOccurrence C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
        (wirePair source (List.replicate (9*Cslib.BitString.lsbValue (List.ofFn R)+slot.val) true)) =
        proofCellKey slot.val (frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ
          z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot source (List.ofFn R)) := by
  dsimp only
  intro R slot
  rw [frontierRecompressedOccurrence_eq]
  have h := Cslib.BitString.lowBits_lsbValue (List.ofFn R)
  simp only [List.length_ofFn] at h
  rw [h]

theorem frontierRecompressedAddress_lt_count
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (source : List Bool)
    (R : RandTape (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length) (slot : Fin 9) :
    frontierRecompressedAddress C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot
      (wirePair source (List.ofFn R)) <
    frontierRecompressedProofCount C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source := by
  let r := (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length
  let key := fun i => frontierRecompressedOccurrence C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source (List.replicate i true))
  have hrank : Cslib.BitString.lsbValue (List.ofFn R) < 2 ^ r := by
    simpa only [List.length_ofFn] using Cslib.BitString.lsbValue_lt (List.ofFn R)
  have hi : 9 * Cslib.BitString.lsbValue (List.ofFn R) + slot.val < 9 * 2 ^ r := by
    have := slot.isLt
    omega
  have hkey := frontierRecompressedOccurrence_ofFn C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source R slot
  change key (9 * Cslib.BitString.lsbValue (List.ofFn R) + slot.val) = _ at hkey
  simp only [frontierRecompressedAddress, frontierRecompressedProofCount, frontierRecompressedRandomness_eq_source,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [← hkey]
  exact proofKeyAddress_lt _ key hi

/-- A nine-prover strategy can be stored in the Frontier proof table without changing its answers. -/
theorem frontierRecompressedProofTable_exists (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) :
    let r := (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length
    let w := sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
    ∀ answer : Fin 9 → List Bool → Fin w → Bool, ∃ proof : List Bool,
      proof.length=frontierRecompressedProofCount C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source*w ∧
      ∀ R : RandTape r,
        frontierRecompressedProofAnswers C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
          (source, List.ofFn R, proof) =
          (List.ofFn fun slot : Fin 9 => List.ofFn (answer slot
            (frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ
              z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot source (List.ofFn R)))).flatten := by
  let r := (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length
  let n := 9*2^r
  let w := sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  let key := fun i => frontierRecompressedOccurrence C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source (List.replicate i true))
  dsimp only
  intro answer
  let cellAnswer : List Bool → Fin w → Bool := fun cell =>
    answer ⟨(wirePairPrefix cell).length%9,Nat.mod_lt _ (by decide)⟩ (wirePairSuffix cell)
  refine ⟨proofKeyTable n key w cellAnswer, ?_, ?_⟩
  · simpa only [frontierRecompressedProofCount, frontierRecompressedRandomness_eq_source, n, key, w]
      using proofKeyTable_length n key w cellAnswer
  intro R
  unfold frontierRecompressedProofAnswers
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext slot
  have hi : 9*Cslib.BitString.lsbValue (List.ofFn R)+slot.val < n := by
    have h := Cslib.BitString.lsbValue_lt (List.ofFn R)
    simp only [List.length_ofFn] at h
    change Cslib.BitString.lsbValue (List.ofFn R) < 2^r at h
    dsimp only [n]
    have := slot.isLt
    omega
  have hkey := frontierRecompressedOccurrence_ofFn C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source R slot
  change key (9*Cslib.BitString.lsbValue (List.ofFn R)+slot.val)=_ at hkey
  have hread := proofReadBlock_table n key w cellAnswer hi
  rw [hkey] at hread
  simp only [cellAnswer,proofCellKey,wirePairPrefix_wirePair,wirePairSuffix_wirePair,List.length_replicate,
    Nat.mod_eq_of_lt slot.isLt] at hread
  simpa only [frontierRecompressedAddress, frontierRecompressedRandomness_eq_source,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    proofCellKey, key, cellAnswer] using hread

end BinaryPolynomial
end PCP.HarshaSudan
