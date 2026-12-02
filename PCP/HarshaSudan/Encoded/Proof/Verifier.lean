import PCP.HarshaSudan.Encoded.Proof.Source
import CslibFrontier.Foundations.Data.BitString.List

/-!
# The Frontier nine-prover verifier on compacted proof addresses

A strategy can be stored in a proof string of the expected length. Conversely, the
proof reader induces a strategy with the same acceptance event on every tape.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open AroraSudan UniqueGames.DKKMS



/-- The nine-prover verifier of the second compression on the source word `source`: prover `slot`
is asked the proof address `frontierRecompressedAddress` of its question, and the verdict is
the supplied decision program on the concatenated answers. -/
noncomputable def frontierRecompressedMIPVerifier (decision : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) :
    MIPVerifier 9 Unit
      (Fin (frontierRecompressedProofCount C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source))
      (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length
      (sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source) where
  query := fun _ R slot => ⟨frontierRecompressedAddress C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot (wirePair source (List.ofFn R)),
    frontierRecompressedAddress_lt_count C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source R slot⟩
  accept := fun _ R answers => decide
    (decision
      (wirePair source (wirePair (List.ofFn R) (List.ofFn (fun i => List.ofFn (answers i))).flatten)) =
      [true])

/-- The provers induced by a proof string: each answers address `a` with the `a`-th block of the
proof. -/
noncomputable def frontierRecompressedProofProvers
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (source proof : List Bool) :
    MIPVerifier.Provers 9
      (Fin (frontierRecompressedProofCount C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source))
      (sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source) :=
  fun _ address => Cslib.BitString.ofList _
    (proofReadBlock (sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source) address.val proof)

theorem frontierRecompressedMIPVerifier_proof_accepts (decision : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (source proof : List Bool)
    (R : RandTape (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length) :
    (frontierRecompressedMIPVerifier decision C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).accepts ()
      (frontierRecompressedProofProvers C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source proof) R ↔
      decision (wirePair source (wirePair (List.ofFn R)
          (frontierRecompressedProofAnswers C scale u z floor c₀ c₁ t ρ
            z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (source, List.ofFn R, proof))))=[true] := by
  let W := frontierRecompressedMIPVerifier decision C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  let strategy := frontierRecompressedProofProvers C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source proof
  have hanswers : frontierRecompressedProofAnswers C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
      (source, List.ofFn R, proof) =
      (List.ofFn fun slot : Fin 9 => List.ofFn (strategy slot (W.query () R slot))).flatten := by
    unfold frontierRecompressedProofAnswers
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext slot
    change _ = List.ofFn (Cslib.BitString.ofList _ _)
    exact (Cslib.BitString.ofFn_ofList (proofReadBlock_length _ _ _)).symm
  simp only [MIPVerifier.accepts,frontierRecompressedMIPVerifier,decide_eq_true_eq]
  rw [hanswers]
  rfl

attribute [local irreducible] frontierRecompressedMIPVerifier frontierRecompressedProofProvers

theorem frontierRecompressedMIPVerifier_strategy_proof (decision : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool)
    (strategy : MIPVerifier.Provers 9
      (Fin (frontierRecompressedProofCount C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source))
      (sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source)) :
    ∃ proof : Answer (frontierRecompressedProofCount C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source *
        sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source),
      ∀ R : RandTape (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length,
        decision (wirePair source (wirePair (List.ofFn R)
          (frontierRecompressedProofAnswers C scale u z floor c₀ c₁ t ρ
            z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (source, List.ofFn R, List.ofFn proof))))=[true] ↔
        (frontierRecompressedMIPVerifier decision C scale u z floor c₀ c₁ t ρ
          z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).accepts () strategy R := by
  let r := (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length
  let n := 9*2^r
  let w := sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  let count := frontierRecompressedProofCount C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  let key := fun i => frontierRecompressedOccurrence C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source (List.replicate i true))
  let W := frontierRecompressedMIPVerifier decision C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  let answer : Fin 9 → List Bool → Fin w → Bool := fun slot question =>
    if h : proofKeyAddress n key (proofCellKey slot.val question) < count then
      strategy slot ⟨proofKeyAddress n key (proofCellKey slot.val question),h⟩ else fun _ => false
  obtain ⟨raw,hlen,hread⟩ := frontierRecompressedProofTable_exists C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source answer
  let proof := Cslib.BitString.ofList (count * w) raw
  have hbits : List.ofFn proof = raw := Cslib.BitString.ofFn_ofList hlen
  refine ⟨proof,fun R => ?_⟩
  have hcell (slot : Fin 9) :
      answer slot (frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot source (List.ofFn R))=strategy slot (W.query () R slot) := by
    have hbound : proofKeyAddress n key (proofCellKey slot.val
        (frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ
          z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot source (List.ofFn R))) < count := by
      have h := frontierRecompressedAddress_lt_count C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source R slot
      simpa only [frontierRecompressedAddress, frontierRecompressedRandomness_eq_source,
        wirePairPrefix_wirePair, wirePairSuffix_wirePair] using h
    simp only [answer,dite_eq_left hbound]
    simp only [W, frontierRecompressedMIPVerifier, frontierRecompressedAddress, frontierRecompressedRandomness_eq_source,
      wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    rfl
  have hanswers : frontierRecompressedProofAnswers C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
      (source, List.ofFn R, raw) =
      (List.ofFn fun slot : Fin 9 => List.ofFn (strategy slot (W.query () R slot))).flatten := by
    rw [hread R]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext slot
    rw [hcell slot]
  rw [hbits]
  simp only [hanswers,
    MIPVerifier.accepts,W,frontierRecompressedMIPVerifier,decide_eq_true_eq]

end PCP.HarshaSudan.BinaryPolynomial
