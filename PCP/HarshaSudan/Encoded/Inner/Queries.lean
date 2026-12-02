import PCP.HarshaSudan.Encoded.Inner.Source
import PCP.HarshaSudan.Encoded.Inner.FrontierQueries

/-!
# The sixteen queries and the decision of the composed verifier

The composed verifier of Harsha–Sudan, *Small PCPs with low query complexity* (Lemma 6), applied to
the nine-prover verifier `frontierRecompressedMIPVerifier`, makes `9 + 7 = 16` queries: one A query
per prover and seven B queries. `composedSourceQueryProgram` computes, from the source and the full
random tape, each query's proof address (tagged by its kind) together with its folding correction,
and `composedSourceInnerDecisionProgram` computes the verifier's accept bit from the source, the
tape and the sixteen answer bits. The Frontier certificates prove that the query programs return
the corrections `queryFlip` and identify equal `queryIndex` positions, and that the decision
program agrees with `composedVerifier`.
-/

namespace PCP.HarshaSudan
open UniqueGames.DKKMS

namespace BinaryPolynomial

attribute [local irreducible] frontierRecompressedMIPVerifier
  frontierRecompressedProofCount frontierRecompressedAddress

theorem frontierRecompressed_innerQuery_correct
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
      (∀ (R : RandTape (r+innerBits 9 a)) (slot : Fin 9 ⊕ Fin 7),
        wirePairSuffix (composedSourceQueryProgram width ruler question decision slot (wirePair source (List.ofFn R))) =
          [queryFlip V () R slot]) ∧
      ∀ (R T : RandTape (r+innerBits 9 a)) (slot other : Fin 9 ⊕ Fin 7),
        wirePairPrefix (composedSourceQueryProgram width ruler question decision slot (wirePair source (List.ofFn R))) =
          wirePairPrefix (composedSourceQueryProgram width ruler question decision other (wirePair source (List.ofFn T))) ↔
        queryIndex V () R slot=queryIndex V () T other := by
  intro width ruler question
  have ha := frontierRecompressed_innerAQuery_correct decision
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  have hb := frontierRecompressed_innerBFold_correct decision
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  have hk := frontierRecompressed_innerBKey_correct decision
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  intro source a r V
  have htag (tag x y : List Bool) : wirePair tag x=wirePair tag y ↔ x=y := by
    constructor
    · intro h
      have hh := congrArg wirePairSuffix h
      simpa only [wirePairSuffix_wirePair] using hh
    · exact congrArg (wirePair tag)
  have hneq (x y : List Bool) : wirePair [false] x ≠ wirePair [true] y := by
    intro h
    have hh := congrArg wirePairPrefix h
    simp only [wirePairPrefix_wirePair] at hh
    cases hh
  constructor
  · intro R slot
    cases slot with
    | inl i =>
      simpa only [composedSourceQueryProgram, frontierComposedAQuery_eq_source, wirePairSuffix_wirePair]
        using (ha source).1 R i
    | inr k =>
      simpa only [composedSourceQueryProgram, frontierComposedBQuery_eq_source,
        wirePairSuffix_wirePair]
        using hb source R k
  · intro R T slot other
    cases slot with
    | inl i =>
      cases other with
      | inl j =>
        simpa only [composedSourceQueryProgram, frontierComposedAQuery_eq_source, wirePairPrefix_wirePair,
          htag] using (ha source).2 R T i j
      | inr k =>
        simp only [composedSourceQueryProgram,wirePairPrefix_wirePair,hneq,
          queryIndex,Sum.elim_inl,Sum.elim_inr,Sum.inl_ne_inr]
    | inr k =>
      cases other with
      | inl i =>
        simp only [composedSourceQueryProgram,wirePairPrefix_wirePair,Ne.symm (hneq _ _),
          queryIndex,Sum.elim_inl,Sum.elim_inr,Sum.inr_ne_inl]
      | inr l =>
        simpa only [composedSourceQueryProgram, frontierComposedBQuery_eq_source,
          wirePairPrefix_wirePair, htag]
          using hk source R T k l

theorem frontierRecompressed_innerDecision_correct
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
      ∀ (R : RandTape (r+innerBits 9 a)) (answers : Fin 16 → Fin (2^1)),
        composedSourceInnerDecisionProgram width ruler question decision
          (wirePair source (wirePair (List.ofFn R) (List.ofFn fun j => finTwoEquiv (answers j))))=[true] ↔
        (composedVerifier V).acceptLocal () R answers := by
  intro width ruler question
  have hpacket := frontierRecompressed_innerQuery_correct decision
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  intro source a r V R answers
  have hrow : composedSourceCorrectionRowProgram width ruler question decision (wirePair source (List.ofFn R)) =
      List.ofFn (fun j : Fin 16 => queryFlip V () R (finSumFinEquiv.symm j)) := by
    unfold composedSourceCorrectionRowProgram
    have hflags : (fun j : Fin 16 => wirePairSuffix
        (composedSourceQueryProgram width ruler question decision (finSumFinEquiv.symm j)
          (wirePair source (List.ofFn R)))) =
        (fun j : Fin 16 => [queryFlip V () R (finSumFinEquiv.symm j)]) := by
      funext j
      exact (hpacket source).1 R (finSumFinEquiv.symm j)
    rw [hflags]
    have hflat {α : Type} (xs : List α) (f : α → Bool) :
        (xs.map (fun x => [f x])).flatten=xs.map f := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [ih]
    simp only [List.ofFn_eq_map,hflat]
  simp only [composedSourceInnerDecisionProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, hrow]
  exact EncodedInnerDecision.program_composedVerifier_iff V () R answers

end BinaryPolynomial
end PCP.HarshaSudan
