import PCP.HarshaSudan.Encoded.Inner.Proof

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS
open UniqueGames.DKKMS

attribute [local irreducible] frontierRecompressedMIPVerifier
  frontierRecompressedAddress frontierRecompressedProofCount

/-- The Frontier inner verifier and its encoded proof reader accept the same tapes. -/
theorem frontierRecompressed_innerProof_transport
    (decision : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    let width := sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
    let ruler := sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
    let question := fun (i : Fin 9) bits => List.replicate
      (frontierRecompressedAddress C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ i bits) false
    ∀ source : List Bool,
      composedSourceInnerRandomnessValue 9 width source=innerBits 9 (width source) →
      let a := width source
      let r := (ruler source).length
      let Q := Fin (frontierRecompressedProofCount C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source)
      let V := frontierRecompressedMIPVerifier decision C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
      (∀ π : QueryProof (composedProofSize 9 Q r a) 1, ∃ proof : List Bool,
        proof.length=composedSourceProofCountValue width ruler question decision source ∧
        ∀ R : RandTape (r+innerBits 9 a),
          composedSourceProofDecisionProgram width ruler question decision
            (wirePair source (wirePair (List.ofFn R) proof))=[true] ↔
          (composedVerifier V).accepts () π R) ∧
      (∀ proof : List Bool, ∃ π : QueryProof (composedProofSize 9 Q r a) 1,
        ∀ R : RandTape (r+innerBits 9 a),
          composedSourceProofDecisionProgram width ruler question decision
            (wirePair source (wirePair (List.ofFn R) proof))=[true] ↔
          (composedVerifier V).accepts () π R) := by
  intro width ruler question source hcap a r Q V
  let W := composedVerifier V
  let Occ := RandTape (r+innerBits 9 a) × Fin 16
  let key : Occ → List Bool := fun x => wirePairPrefix
    (composedSourceQueryProgram width ruler question decision (finSumFinEquiv.symm x.2)
      (wirePair source (List.ofFn x.1)))
  let position : Occ → Fin (composedProofSize 9 Q r a) := fun x => W.query () x.1 x.2
  have hp := frontierRecompressed_innerQuery_correct decision
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  have hkey (x y : Occ) : key x=key y ↔ position x=position y := by
    have hh := (hp source).2 x.1 y.1 (finSumFinEquiv.symm x.2) (finSumFinEquiv.symm y.2)
    dsimp only [key]
    exact hh.trans (composedPos 9 Q r a).injective.eq_iff.symm
  have hfull : (composedSourceRandomnessProgram 9 width ruler source).length=r+innerBits 9 a := by
    simp only [composedSourceRandomnessProgram,List.length_append,List.length_replicate,hcap]
    rfl
  have htable := composedSourceProofTable_exists width ruler question decision source
  rw [hfull] at htable
  have haddresses := (composedSourceAddresses_correct width ruler question decision source).2.2
  rw [hfull] at haddresses
  have hlocal := frontierRecompressed_innerDecision_correct decision
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  have hchecker (proof : List Bool) (π : QueryProof (composedProofSize 9 Q r a) 1)
      (hrow : ∀ R : RandTape (r+innerBits 9 a),
        composedSourceProofAnswersProgram width ruler question decision
          (wirePair source (wirePair (List.ofFn R) proof)) =
        List.ofFn (fun slot => finTwoEquiv (π (position (R,slot))))) :
      ∀ R : RandTape (r+innerBits 9 a),
        composedSourceProofDecisionProgram width ruler question decision
          (wirePair source (wirePair (List.ofFn R) proof))=[true] ↔ W.accepts () π R := by
    intro R
    simp only [composedSourceProofDecisionProgram,wirePairPrefix_wirePair,wirePairSuffix_wirePair,hrow R]
    exact hlocal R (W.localView () π R)
  constructor
  · intro π
    let bit : Occ → Bool := fun x => finTwoEquiv (π (position x))
    have hfactor : bit.FactorsThrough key := by
      intro x y h
      exact congrArg (fun pos => finTwoEquiv (π pos)) ((hkey x y).mp h)
    let answer := Function.extend key bit (fun _ => false)
    obtain ⟨proof,hlen,hread⟩ := htable answer
    refine ⟨proof,hlen,hchecker proof π ?_⟩
    intro R
    rw [hread R]
    apply congrArg List.ofFn
    funext slot
    exact hfactor.extend_apply (fun _ => false) (R,slot)
  · intro proof
    let address : Occ → ℕ := fun x =>
      composedSourceAddressValue width ruler question decision x.2 (wirePair source (List.ofFn x.1))
    let bit : Occ → Bool := fun x => (proofReadBlock 1 (address x) proof).get
      ⟨0,by rw [proofReadBlock_length]; omega⟩
    have hfactor : bit.FactorsThrough position := by
      intro x y h
      have hkeys := (hkey x y).mpr h
      have ha := ((haddresses x.1 x.2).2 y.1 y.2).mpr hkeys
      change address x=address y at ha
      exact congrArg (fun i : ℕ => (proofReadBlock 1 i proof).get
        ⟨0,by rw [proofReadBlock_length]; omega⟩) ha
    let semanticBit := Function.extend position bit (fun _ => false)
    let π : QueryProof (composedProofSize 9 Q r a) 1 := fun pos => finTwoEquiv.symm (semanticBit pos)
    refine ⟨π,hchecker proof π ?_⟩
    intro R
    simp only [composedSourceProofAnswersProgram,wirePairPrefix_wirePair,wirePairSuffix_wirePair]
    have hblocks : (fun slot : Fin 16 => proofReadBlock 1 (address (R,slot)) proof) =
        (fun slot => [finTwoEquiv (π (position (R,slot)))]) := by
      funext slot
      have heq : finTwoEquiv (π (position (R,slot)))=bit (R,slot) := by
        simp only [π,Equiv.apply_symm_apply]
        exact hfactor.extend_apply (fun _ => false) (R,slot)
      rw [heq]
      exact List.eq_cons_of_length_one (proofReadBlock_length 1 (address (R,slot)) proof)
    change (List.ofFn (fun slot : Fin 16 => proofReadBlock 1 (address (R,slot)) proof)).flatten=_
    rw [hblocks]
    have hflat {α : Type} (xs : List α) (f : α → Bool) :
        (xs.map (fun x => [f x])).flatten=xs.map f := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [ih]
    simp only [List.ofFn_eq_map,hflat]

end PCP.HarshaSudan.BinaryPolynomial
