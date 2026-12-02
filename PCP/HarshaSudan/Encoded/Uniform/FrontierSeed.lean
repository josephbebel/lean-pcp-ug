import PCP.HarshaSudan.Encoded.Inner.Verifier
import PCP.HarshaSudan.Encoded.Uniform.Second

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS

attribute [local irreducible] frontierRecompressedProofCount frontierNativeRecompressedDecision
  frontierNativeRecompressedProofDecision frontierRecompressedMIPVerifier frontierRecompressedAddress in
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
/-- The sixteen-query seed verifier, compiled and certified through Frontier. -/
theorem exists_uniform_frontierInnerProofVerifier (ε : ℝ) (hε : 0 < ε) :
    ∃ (ruler : List Bool → List Bool) (count : List Bool → ℕ)
      (address : Fin 16 → List Bool → ℕ) (verdict readout : List Bool → List Bool),
      ComputableInPolyTime ruler encBits encBits ∧
      ComputableInPolyTime count encBits encUnary ∧
      (∀ slot, ComputableInPolyTime (address slot) encBits encUnary) ∧
      ComputableInPolyTime verdict encBits encBits ∧ ComputableInPolyTime readout encBits encBits ∧
      ∀ source : List Bool,
        ((ruler source).length : ℝ) ≤ (6+ε)*PCP.logInputSize source.length ∧
        (∀ tape proof : List Bool,
          readout (wirePair source (wirePair tape proof)) =
            verdict (wirePair source (wirePair tape
              (List.ofFn fun slot : Fin 16 =>
                proofReadBlock 1 (address slot (wirePair source tape)) proof).flatten))) ∧
        (∀ (R : RandTape (ruler source).length) (slot : Fin 16),
          address slot (wirePair source (List.ofFn R)) < count source) ∧
        (source ∈ frontierThreeSATLanguage →
          ∃ proof : List Bool, proof.length=count source ∧
            ∀ R : RandTape (ruler source).length,
              readout (wirePair source (wirePair (List.ofFn R) proof))=[true]) ∧
        (source ∉ frontierThreeSATLanguage → ∀ proof : List Bool,
          Probability.eventProb (fun R : RandTape (ruler source).length =>
            readout (wirePair source (wirePair (List.ofFn R) proof))=[true]) ≤ (3/4:ℝ)) := by
  classical
  let η : ℝ := (1/8)*(2*(1/8))^(2*9)
  have hη : 0 < η := by norm_num [η]
  obtain ⟨scale,c₀,c₁,t,z,floor,z₂,floor₂,c₂₀,c₂₁,t₂,n₀,ρ,ρ₂,first,second,
    hsource,hdecision,_,hcorrect⟩ :=
    exists_uniform_frontierNativeRecompressedProofDecision (η/2) (ε/2) (by positivity) (by positivity)
  let nativeWidth := sourceRecompressedProofWidthValue 40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  let nativeRuler := fun source => List.replicate
    (frontierRecompressedRandomness 40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source) false
  have hruler : nativeRuler = sourceRecompressedRandomnessProgram
      40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ := by
    funext source
    simp only [nativeRuler, frontierRecompressedRandomness_eq_source]
    simp only [sourceRecompressedRandomnessProgram, primeComposedRandomnessProgram, List.length_replicate]
  let nativeQuestion := fun (i : Fin 9) bits => List.replicate
    (frontierRecompressedAddress 40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ i bits) false
  let nativeDecision := frontierNativeRecompressedDecision first second 40 scale 2 z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  let fullRuler := composedSourceRandomnessProgram 9 nativeWidth nativeRuler
  let fullCount := composedSourceProofCountValue nativeWidth nativeRuler nativeQuestion nativeDecision
  let fullAddress := composedSourceAddressValue nativeWidth nativeRuler nativeQuestion nativeDecision
  let fullVerdict := composedSourceInnerDecisionProgram nativeWidth nativeRuler nativeQuestion nativeDecision
  let fullReadout := composedSourceProofDecisionProgram nativeWidth nativeRuler nativeQuestion nativeDecision
  have hw := sourceRecompressedProofWidthValue_computableInPolyTime
    40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  have hr : ComputableInPolyTime nativeRuler encBits encBits :=
    (bitsReplicate false).comp (frontierRecompressedRandomness_computableInPolyTime
      40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)
  have htapes : ComputableInPolyTime (fun source => 2 ^ (nativeRuler source).length)
      encBits encUnary := by
    simpa only [nativeRuler, List.length_replicate] using
      frontierRecompressedTapeCount_computableInPolyTime
        40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  have hq (i : Fin 9) : ComputableInPolyTime (nativeQuestion i) encBits encBits := by
    have ha := (frontierRecompressedAddress_computableInPolyTime
      40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ i).comp
      (wirePairPrefix_computableInPolyTime.prod wirePairSuffix_computableInPolyTime)
    apply ((bitsReplicate false).comp ha).of_enc_eq
    intro bits
    simp only [nativeQuestion, Function.comp_def, frontierRecompressedAddress,
      wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  have hd := frontierNativeRecompressedDecision_computableInPolyTime first second
    40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ hsource hdecision
  have hfullRuler := composedSourceRandomnessProgram_computableInPolyTime 9 hw hr
  have hfullCount := composedSourceProofCountValue_computableInPolyTime hw hr htapes hq hd
  have hfullAddress := composedSourceAddressValue_computableInPolyTime hw hr htapes hq hd
  have hfullVerdict := composedSourceInnerDecisionProgram_computableInPolyTime hw hr hq hd
  have hfullReadout := composedSourceProofDecisionProgram_computableInPolyTime hw hr htapes hq hd
  let large := fun source : List Bool => n₀ ≤ frontierTotalSourceSize source
  let ruler := fun source => if large source then fullRuler source else []
  let count := fun source => if large source then fullCount source else 1
  let address := fun (slot : Fin 16) bits =>
    if large (wirePairPrefix bits) then fullAddress slot bits else 0
  let verdict := fun bits => if large (wirePairPrefix bits) then fullVerdict bits
    else boundedEncodedDecision n₀ (wirePairPrefix bits)
  let readout := fun bits => if large (wirePairPrefix bits) then fullReadout bits
    else boundedEncodedDecision n₀ (wirePairPrefix bits)
  have hs := wirePairPrefix_computableInPolyTime
  have hlarge := unary_le' (const n₀) frontierTotalSourceSize_computableInPolyTime
  have hsmall := (boundedEncodedDecision_computableInPolyTime n₀).comp hs
  have hR : ComputableInPolyTime ruler encBits encBits := by
    simpa only [ruler, large, decide_eq_true_eq] using hlarge.ite hfullRuler (const [])
  have hCount : ComputableInPolyTime count encBits encUnary := by
    simpa only [count, large, decide_eq_true_eq] using hlarge.ite hfullCount (const 1)
  have hAddr (slot : Fin 16) : ComputableInPolyTime (address slot) encBits encUnary := by
    apply ((hlarge.comp hs).ite (hfullAddress slot) (const 0)).of_enc_eq
    intro bits
    simp only [address, large, fullAddress, nativeWidth, nativeRuler, nativeDecision,
      Function.comp_def, decide_eq_true_eq]
  have hVerdict : ComputableInPolyTime verdict encBits encBits := by
    apply ((hlarge.comp hs).ite hfullVerdict hsmall).of_enc_eq
    intro bits
    simp only [verdict, large, fullVerdict, nativeWidth, nativeRuler, nativeDecision,
      Function.comp_def, decide_eq_true_eq]
  have hReadout : ComputableInPolyTime readout encBits encBits := by
    apply ((hlarge.comp hs).ite hfullReadout hsmall).of_enc_eq
    intro bits
    simp only [readout, large, fullReadout, nativeWidth, nativeRuler, nativeDecision,
      Function.comp_def, decide_eq_true_eq]
  refine ⟨ruler,count,address,verdict,readout,hR,hCount,hAddr,hVerdict,hReadout,?_⟩
  intro source
  by_cases hn : large source
  · have hh := hcorrect source ((frontierTotalSourceSize_eq_decode source) ▸ hn)
    let a := nativeWidth source
    let r := (sourceRecompressedRandomnessProgram
      40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length
    let V := frontierRecompressedMIPVerifier nativeDecision 40 scale 2 z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
    have hcap := hh.2.2.2.2.1
    change composedSourceInnerRandomnessValue 9 nativeWidth source=innerBits 9 a at hcap
    have hr : (ruler source).length=r+innerBits 9 a := by
      simp only [ruler,ite_eq_left hn,fullRuler,composedSourceRandomnessProgram,
        List.length_append,List.length_replicate,hcap,hruler]
      rfl
    have htransport := frontierRecompressed_innerProof_transport nativeDecision
      40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source hcap
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [ruler, ite_eq_left hn, fullRuler, hruler, show 6+2*(ε/2)=6+ε by ring]
        using hh.2.2.2.2.2
    · intro tape proof
      simp only [readout,verdict,address,wirePairPrefix_wirePair,ite_eq_left hn]
      simp only [fullReadout,fullVerdict,fullAddress,composedSourceProofDecisionProgram,
        composedSourceProofAnswersProgram,wirePairPrefix_wirePair,wirePairSuffix_wirePair]
    · dsimp only [ruler]
      rw [ite_eq_left hn]
      intro R slot
      have hbound := ((composedSourceAddresses_correct nativeWidth nativeRuler nativeQuestion nativeDecision source).2.2
        R slot).1
      simpa only [address,count,wirePairPrefix_wirePair,ite_eq_left hn] using hbound
    · intro hsat
      obtain ⟨outerProof,_,haccept⟩ := hh.1 hsat
      let strategy := frontierRecompressedProofProvers
        40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source outerProof
      have houter (R : RandTape r) : V.accepts () strategy R := by
        apply (frontierRecompressedMIPVerifier_proof_accepts nativeDecision
          40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source outerProof R).mpr
        simpa only [frontierNativeRecompressedProofDecision, nativeDecision] using haccept R
      obtain ⟨proof,hlen,hproof⟩ := htransport.1 (honestProof V () strategy)
      refine ⟨proof,?_,?_⟩
      · simpa only [count, ite_eq_left hn, fullCount, hruler] using hlen
      · rw [hr]
        intro R
        have heq := (hproof R).mpr (composedVerifier_accepts_of_outer V () strategy R (houter (outerRand R)))
        simpa only [readout, wirePairPrefix_wirePair, ite_eq_left hn, fullReadout, hruler] using heq
    · intro hno proof
      have houterSound (strategy : MIPVerifier.Provers 9
          (Fin (frontierRecompressedProofCount 40 scale 2 z floor c₀ c₁ t ρ
            z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source)) a) : V.acceptanceProb () strategy ≤ η/2 := by
        obtain ⟨outerProof,hproof⟩ := frontierRecompressedMIPVerifier_strategy_proof nativeDecision
          40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source strategy
        have hprob : V.acceptanceProb () strategy =
            Probability.eventProb (fun R : RandTape r =>
              frontierNativeRecompressedProofDecision first second
                40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
                (source, List.ofFn R, List.ofFn outerProof)=[true]) := by
          apply congrArg Probability.eventProb
          funext R
          apply propext
          simpa only [frontierNativeRecompressedProofDecision, nativeDecision] using (hproof R).symm
        rw [hprob]
        exact hh.2.1 hno (List.ofFn outerProof)
      obtain ⟨π,hproof⟩ := htransport.2 proof
      have hcomposed : (composedVerifier V).acceptanceProb () π ≤ (3/4:ℝ) := by
        by_contra h
        have hacc : (1:ℝ)/2+2*(1/8) ≤ (composedVerifier V).acceptanceProb () π := by linarith
        obtain ⟨strategy,hstrategy⟩ := exists_provers_of_composed_acceptance
          V () (1/8) (by norm_num) (by norm_num) π hacc
        have hbound := houterSound strategy
        change η ≤ _ at hstrategy
        exact (not_le_of_gt (half_lt_self hη)) (hstrategy.trans hbound)
      have hprob (r s : ℕ) (hrs : r=s) (E : List Bool → Prop) :
          Probability.eventProb (fun R : RandTape r => E (List.ofFn R)) =
            Probability.eventProb (fun R : RandTape s => E (List.ofFn R)) := by
        subst s
        rfl
      rw [hprob _ _ hr (fun tape => readout (wirePair source (wirePair tape proof))=[true])]
      have hevent : (fun R : RandTape (r+innerBits 9 a) =>
          readout (wirePair source (wirePair (List.ofFn R) proof))=[true]) =
          (fun R => (composedVerifier V).accepts () π R) := by
        funext R
        apply propext
        simpa only [readout, wirePairPrefix_wirePair, ite_eq_left hn, fullReadout, hruler] using hproof R
      rw [hevent]
      exact hcomposed
  · have hsmall : frontierTotalSourceSize source ≤ n₀ := by
      dsimp only [large] at hn
      omega
    have hdecision : boundedEncodedDecision n₀ source=[true] ↔ source ∈ frontierThreeSATLanguage := by
      simp only [boundedEncodedDecision_eq_true_iff_frontier, and_iff_right hsmall]
    have hlog : 0 ≤ PCP.logInputSize source.length := by
      apply div_nonneg
      · apply Real.log_nonneg
        exact_mod_cast (le_trans (by decide : 1 ≤ 2) (Nat.le_max_right source.length 2))
      · exact (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp only [ruler,ite_eq_right hn,List.length_nil,Nat.cast_zero]
      exact mul_nonneg (by linarith) hlog
    · intro tape proof
      simp only [readout,verdict,wirePairPrefix_wirePair,ite_eq_right hn]
    · intro R slot
      simp only [address,count,wirePairPrefix_wirePair,ite_eq_right hn]
      decide
    · intro hsat
      refine ⟨[false],?_,?_⟩
      · simp only [count,ite_eq_right hn,List.length_cons,List.length_nil]
      · intro R
        simpa only [readout,wirePairPrefix_wirePair,ite_eq_right hn] using hdecision.mpr hsat
    · intro hno proof
      have hevent : (fun R : RandTape (ruler source).length =>
          readout (wirePair source (wirePair (List.ofFn R) proof))=[true]) =
          (fun _ => False) := by
        funext R
        apply propext
        simp only [readout,wirePairPrefix_wirePair,ite_eq_right hn,hdecision,hno]
      rw [hevent,Probability.eventProb_false]
      norm_num

end PCP.HarshaSudan.BinaryPolynomial
