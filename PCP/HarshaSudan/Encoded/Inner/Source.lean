import PCP.HarshaSudan.Encoded.Proof.Verifier
import PCP.HarshaSudan.Encoded.VerifierSource.BKey
import PCP.HarshaSudan.Encoded.VerifierSource.AQuery

/-!
# Queries of the composed nine-prover verifier

The Frontier query programs compute the nine A queries and seven B queries of
Harsha–Sudan’s Lemma 6, including their folding corrections.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
attribute [local irreducible] sourceRecompressedRandomnessProgram sourceRecompressedProofWidthValue

attribute [local irreducible] frontierRecompressedProofCount
  frontierRecompressedAddress

open UniqueGames.DKKMS in
theorem frontierRecompressed_innerBFold_correct
    (decision : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ∀ source : List Bool,
      let a := sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
      let r := (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length
      let V := frontierRecompressedMIPVerifier decision C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
      ∀ (R : RandTape (r+innerBits 9 a)) (k : Fin 7),
        composedSourceBFoldProgram 9
          (sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)
          (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)
          decision k (wirePair source (List.ofFn R)) =
          [queryFlip V () R (Sum.inr k)] := by
  intro source a r V R k
  have h := composedSourceBFoldProgram_reflect 9 (by norm_num)
    (sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)
    (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)
    decision source R k
  exact h

open UniqueGames.DKKMS in
theorem frontierRecompressed_innerBKey_correct
    (decision : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    let width := sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
    let ruler := sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
    ∀ source : List Bool,
      let r := (ruler source).length
      let a := width source
      let V := frontierRecompressedMIPVerifier decision C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
      ∀ (R T : RandTape (r+innerBits 9 a)) (k l : Fin 7),
        composedSourceBKeyProgram 9 width ruler decision k (wirePair source (List.ofFn R)) =
          composedSourceBKeyProgram 9 width ruler decision l (wirePair source (List.ofFn T)) ↔
        queryIndex V () R (Sum.inr k)=queryIndex V () T (Sum.inr l) := by
  intro width ruler
  intro source r a V R T k l
  rw [composedSourceBKeyProgram_reflect 9 (by norm_num) width ruler decision source R k,
    composedSourceBKeyProgram_reflect 9 (by norm_num) width ruler decision source T l]
  simp only [queryIndex,Sum.elim_inr,Sum.inr.injEq]
  exact composedBKey_table_eq_iff (p := 9) (a := a)
    ((splitTape r (innerBits 9 a) R).1) ((splitTape r (innerBits 9 a) T).1) _ _

open UniqueGames.DKKMS in
theorem frontierRecompressed_innerAQuery_correct
    (decision : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    let width := sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
    let ruler := sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
    let question := fun (i : Fin 9) bits => List.replicate
      (frontierRecompressedAddress C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ i bits) false
    ∀ source : List Bool,
      let a := width source
      let r := (ruler source).length
      let V := frontierRecompressedMIPVerifier decision C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
      (∀ (R : RandTape (r+innerBits 9 a)) (i : Fin 9),
        wirePairSuffix (composedSourceAQueryProgram width ruler question i (wirePair source (List.ofFn R))) =
          [queryFlip V () R (Sum.inl i)]) ∧
      ∀ (R T : RandTape (r+innerBits 9 a)) (i j : Fin 9),
        wirePairPrefix (composedSourceAQueryProgram width ruler question i (wirePair source (List.ofFn R))) =
          wirePairPrefix (composedSourceAQueryProgram width ruler question j (wirePair source (List.ofFn T))) ↔
        queryIndex V () R (Sum.inl i)=queryIndex V () T (Sum.inl j) := by
  intro width ruler question
  intro source a r V
  constructor
  · intro R i
    have h := composedSourceAQueryProgram_reflect 9 (by norm_num) width ruler question source R i
    rw [h]
    simp only [wirePairSuffix_wirePair]
    rfl
  · intro R T i j
    have hR := composedSourceAQueryProgram_reflect 9 (by norm_num) width ruler question source R i
    have hT := composedSourceAQueryProgram_reflect 9 (by norm_num) width ruler question source T j
    rw [hR, hT]
    simp only [wirePairPrefix_wirePair]
    rw [composedAKey_table_eq_iff]
    simp only [queryIndex,Sum.elim_inl,Sum.inl.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨hi,hq,hf⟩
      refine ⟨hi,?_,hf⟩
      apply Fin.ext
      have h := congrArg List.length hq
      simpa only [question, List.length_replicate, V, frontierRecompressedMIPVerifier, outerRand] using h
    · rintro ⟨hi,hq,hf⟩
      refine ⟨hi,?_,hf⟩
      exact congrArg (fun q => List.replicate q false) (congrArg Fin.val hq)

end PCP.HarshaSudan.BinaryPolynomial
