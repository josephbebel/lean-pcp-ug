import PCP.HarshaSudan.Encoded.Recompression.SourceVerifier
import PCP.HarshaSudan.Encoded.Uniform.Compression
/-!
# Completeness and soundness of the second compression

The Frontier construction preserves perfect completeness and bounds soundness by
`269ρ₂ + 2^-(t₂+1)` for `ρ₂ = ε^(1/14)` and six outer provers.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS AroraSudan AroraSafra
attribute [local irreducible] compressionCubeFieldProgram compressionFieldProgram
  compressionFieldThreshold compressionFieldCoefficient compressionGeometryProgram
  cubeCircuit
  sourceComposedConfigProgram sourceComposedDegreeProgram
  sourceRecompressedConfigProgram sourceRecompressedGeometryProgram sourceRecompressedCurveProgram
  sourceRecompressedQuestionProgram
  sourceRecompressedProofWidthValue
  sourceComposedAnswerWidthValue
  sourceComposedRandomnessProgram sourceRecompressedRandomnessProgram primeWordComposedProvers
  cubeBlockProjection tapeCircuitVerifier primeCubeGridEquiv

open Cslib.Circuits.Boolean Turing.MultiTapeTM UniqueGames.DKKMS in
theorem exists_frontierNativeRecompressedProofDecision_correct
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (hf : ∀ w : List Bool, (decisionCircuits w.length).eval interpretation (fun i => w[i]) 0 =
      frontierComposedContextDecision w)
    (huniform : ComputableInPolyTime (fun n => (decisionCircuits n).code)
      encUnary encCode)
    (c₀ c₁ : ℕ) (ρ ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let ρ₂ := ε^((1 : ℝ)/(2*(6 : ℝ)+2))
    ∀ t₂ : ℕ, (1 : ℝ)/2^t₂ ≤ ρ₂^2/2 →
    ∃ c₂₀ c₂₁ z₂ floor₂ : ℕ, 4 ≤ floor₂ ∧
    ∀ (C scale u z floor t : ℕ) (source : List Bool)
      (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
      (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
        (sourceCapProgram C scale source).length)
      (hgrid : (frontierHSControl C scale source).2.1 <
        2 ^ (frontierSourceModuli C scale u source).1.length)
      (hn : 0 < (frontierHSControl C scale source).2.1)
      [Fact (Irreducible (modulus (frontierSourceModuli C scale u source).1))],
    let a := frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source
    let rr := (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length
    let rProof := (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length
    let question := fun (R : RandTape rr) i => sourceComposedQuestionProgram
      C scale u z floor c₀ c₁ t ρ i (wirePair source (List.ofFn R))
    let accept := fun (R : RandTape rr) (answers : Fin 6 → Answer a) =>
      frontierComposedContextDecision (wirePair
        (frontierComposedContextWithCube
          (frontierHSAnswerCubeContext sourceCircuits C scale u z floor c₀ c₁ ρ)
          C scale u z floor c₀ c₁ t ρ (wirePair source (List.ofFn R)))
        (List.ofFn (answerFlatten 6 a answers)))
    (∀ strategy : Fin 6 → List Bool → Answer a,
      (∀ R : RandTape rr, accept R (fun i => strategy i (question R i)) = true) →
      ∃ proof : List Bool,
        proof.length = (frontierRecompressedProofCount C scale u z floor c₀ c₁ t ρ
          z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source) *
          (sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ
            z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source) ∧
        ∀ R : RandTape rProof,
          frontierNativeRecompressedProofDecision sourceCircuits decisionCircuits
              C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (source, List.ofFn R, proof) =
          [true]) ∧
    ((∀ strategy : Fin 6 → List Bool → Answer a,
        Probability.eventProb (fun R : RandTape rr =>
          accept R (fun i => strategy i (question R i)) = true) ≤ ε) →
      ∀ proof : List Bool,
        Probability.eventProb (fun R : RandTape rProof =>
          frontierNativeRecompressedProofDecision sourceCircuits decisionCircuits
              C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (source, List.ofFn R, proof) =
          [true]) ≤ 269*ρ₂+(1 : ℝ)/2^(t₂+1)) := by
  classical
  intro ρ₂ t₂ ht₂
  obtain ⟨c₂₀,c₂₁,_,_,h11⟩ := Certificate.exists_planePointCertificate
  have hρ₂ : 0 < ρ₂ := Real.rpow_pos_of_pos hε _
  have hρ₂1 : ρ₂ ≤ 1 := Real.rpow_le_one hε.le hε1 (by positivity)
  obtain ⟨z₂, hsize⟩ := frontierNativeComposedCircuit_size_bound decisionCircuits c₀ c₁ ρ huniform
  obtain ⟨floor₂, hfloor₂, _, _, hfields⟩ :=
    exists_compressionCubeFieldProgram_resources 6 z₂ c₂₀ c₂₁ t₂ hρ₂ hρ₂1 ht₂
  refine ⟨c₂₀, c₂₁, z₂, floor₂, hfloor₂, fun C scale u z floor t source he hu hc hgrid hn _ => ?_⟩
  dsimp only
  let A := frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source
  let M := max floor₂ (Nat.clog 2 (A+2))
  let b := Nat.clog 2 M
  let v := (z₂+6)*(M/b)
  let mv := v+1
  let k := 2^(b+1)
  let qword := compressionCubeFieldProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ (List.replicate A false)
  have hr := hfields (List.replicate A false)
  simp only [List.length_replicate] at hr
  obtain ⟨hq, hsc, htags, haa, hcapacity, hcap, hseed, _, _, _, _⟩ := hr
  letI : Fact qword.length.Prime := ⟨hq⟩
  have hp : 6 < k := by
    change 6+1 ≤ k at htags
    omega
  have hk : 0 < k := by omega
  let e := primeCubeGridEquiv qword.length k hcap
  have hH : (primeCubeGrid qword.length k hcap).Nonempty := ⟨e ⟨0,hk⟩,(e ⟨0,hk⟩).property⟩
  have hresources := sourceRecompressedSamplerProgram_resources
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ hfloor₂ hρ₂ hρ₂1 ht₂ source
  dsimp only at hresources
  rw [← frontierComposedAnswerWidth_eq_source C scale u z floor c₀ c₁ t] at hresources
  obtain ⟨_, _, hcount, hrandom, hnodes, hsampler, _⟩ := hresources
  let m := 4*mv+4*mv+1
  let rr := (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length
  let r₂ := Nat.clog 2 (qword.length^(4*mv))+t₂
  have hNm : 4*mv ≤ m := by dsimp only [m]; omega
  have hfieldCard : qword.length^m ≤ primeComposedSampleCount qword.length m rr r₂ 6 5 :=
    (le_max_right _ _).trans (primeComposedPower_le_count _ _ _ _ _ _ hnodes)
  have hNc := (Nat.pow_le_pow_right hq.one_lt.le hNm).trans (hfieldCard.trans hcount)
  have hfield : mv*((primeCubeGrid qword.length k hcap).card-1) < Fintype.card (ZMod qword.length) := by
    simpa only [primeCubeGrid_card, ZMod.card] using hseed
  have ha : 0 < A := by
    rw [show A = _ from frontierComposedAnswerWidth_eq_source C scale u z floor c₀ c₁ t ρ source]
    exact sourceComposedAnswerWidthValue_pos C scale u z floor c₀ c₁ t ρ source
  let : NeZero A := ⟨Nat.ne_of_gt ha⟩
  let c (R : RandTape rr) := frontierNativeComposedCircuitAtTape sourceCircuits decisionCircuits
    C scale u z floor c₀ c₁ t ρ source (List.ofFn R)
  have hroom (R : RandTape rr) := frontierCircuitCube_capacity hk (c R)
    (hsize sourceCircuits C scale u z floor t source (List.ofFn R)) hcapacity
  have hW (R : RandTape rr) : 6 * A + (c R).code.1.length ≤ k ^ v := (hroom R).1
  constructor
  · intro strategy haccept
    obtain ⟨proof, hlen, hproof⟩ := frontierNativeRecompressedProofDecision_complete
      sourceCircuits decisionCircuits hf
      C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ hfloor₂ source he hu hc hgrid hn
      hq hcap hH hp hnodes haa hNc hrandom hsampler hW hfield hsc.forced strategy haccept
    refine ⟨proof, hlen, fun R => ?_⟩
    have hbits := List.ofFn_congr hrandom R
    rw [hbits]
    exact hproof _
  intro houterNative proof
  obtain ⟨answer, hphysicalProb⟩ := frontierNativeRecompressedProofDecision_eventProb sourceCircuits decisionCircuits C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ hfloor₂ source proof he hu hc hgrid hn
    hq hcap hH hp hnodes haa hNc hsampler
    hW
  let N := 4*mv
  let d := 6*(N*(k-1))+1
  let D := 11*d
  let : NeZero A := ⟨Nat.ne_of_gt ha⟩
  let : Nonempty (NonForcedParam (ZMod qword.length) 11) := hsc.nonempty
  let eqv := primeCubeGridEquiv qword.length k hcap
  let tag : Fin 6 → primeCubeGrid qword.length k hcap := fun i => eqv ⟨i.val,i.isLt.trans hp⟩
  let rho : BlockProjection (ZMod qword.length) m 6 := cubeBlockProjection (u := v) tag
  let V := tapeCircuitVerifier (m := m) (h := N*((primeCubeGrid qword.length k hcap).card-1))
    (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t₂)
  let question := fun (R : RandTape rr) (i : Fin 6) =>
    sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ i (wirePair source (List.ofFn R))
  let family : RandTape rr → ArithCircuit (ZMod qword.length) m N
      (N*((primeCubeGrid qword.length k hcap).card-1)) (primeCubeGrid qword.length k hcap).card :=
    fun outer => cubeCircuit (primeCubeGrid qword.length k hcap) hH mv
      (fun j addr => cubeWireLocation eqv hp haa (hW outer)
        ((frontierCircuitThreeCNF (c outer)).lit j (frontierCircuitCNFClauseAtRank (c outer)
          (cubeRankEquiv eqv mv addr).val)))
      (fun j addr => polVal ((frontierCircuitThreeCNF (c outer)).pol j
        (frontierCircuitCNFClauseAtRank (c outer) (cubeRankEquiv eqv mv addr).val)))
  let π := primeWordComposedProvers (m := m) (r := rr) (a₂ := 5) (p := 6) qword d D answer
  let keys := Finset.univ.image (fun x : RandTape rr × Fin 6 => question x.1 x.2)
  let Q : Type := ↥keys
  let qfin : RandTape rr → Fin 6 → Q := fun R i =>
    ⟨question R i,Finset.mem_image.mpr ⟨(R,i),Finset.mem_univ _,rfl⟩⟩
  let πfin : ComposedProvers (ZMod qword.length) Q m rr 5 6 :=
    ⟨(fun i key => π.block i key.val),π.point,π.planes,π.curves⟩
  let outerAccept := fun (R : RandTape rr) (answers : Fin 6 → Answer A) =>
    frontierComposedContextDecision (wirePair
        (frontierComposedContextWithCube
          (frontierHSAnswerCubeContext sourceCircuits C scale u z floor c₀ c₁ ρ)
          C scale u z floor c₀ c₁ t ρ (wirePair source (List.ofFn R)))
        (List.ofFn (answerFlatten 6 A answers)))
  have houter : ∀ σ : Fin 6 → Q → Answer A,
      Probability.eventProb (fun R : RandTape rr =>
        outerAccept R (fun i => σ i (qfin R i)) = true) ≤ ε := by
    intro σ
    let word := fun i => Function.extend (Subtype.val : Q → List Bool) (σ i) (fun _ _ => false)
    have hword (R : RandTape rr) (i : Fin 6) : word i (question R i) = σ i (qfin R i) :=
      Subtype.val_injective.extend_apply (σ i) (fun _ _ => false) (qfin R i)
    have hh := houterNative word
    convert hh using 1
    apply congrArg Probability.eventProb
    funext R
    simp only [outerAccept]
    simp only [question] at hword
    simp only [← hword, A]
  have hVspec := tapeCircuitVerifier_spec (m := m)
    (h := N*((primeCubeGrid qword.length k hcap).card-1))
    (k := (primeCubeGrid qword.length k hcap).card)
    (primePointSampler_eventProb qword.length N t₂) d
  have hgdeg : ∀ (R : RandTape rr) (forced : Fin 11 → (Fin m → ZMod qword.length))
      (t₀ : NonForcedParam (ZMod qword.length) 11) (w : Fin m → ZMod qword.length),
      (πfin.curves R (curveOf forced t₀.1 w)).totalDegree ≤ d*11 := by
    intro R forced t₀ w
    exact ((primeWordComposedProvers_degreeLE qword d D answer).2 R _).trans_eq (by
      dsimp only [D]
      omega)
  have hplanes : ∀ R : RandTape rr, PlanesOracleDegreeLE (πfin.planes R) d :=
    (primeWordComposedProvers_degreeLE qword d D answer).1
  have harith (R : RandTape rr) (P : MvPolynomial (Fin m) (ZMod qword.length))
      (hvalid : V.Satisfies (family R) P) :
      outerAccept R (fun i b => boolOf
        (MvPolynomial.eval (blockBitLoc (cubeTailCode eqv haa) b) (rho.pullback i P))) = true := by
    have h := frontierNativeCubeCircuit_accepts hH eqv hp haa (c R) (hW R) (hroom R).2 P
      (by simpa only [V, tapeCircuitVerifier] using hvalid)
    have heval := frontierNativeComposedCircuitAtTape_eval sourceCircuits decisionCircuits
      C scale u z floor c₀ c₁ t ρ source (List.ofFn R) frontierComposedContextDecision hf
      (answerFlatten 6 A (fun i b => boolOf
        (MvPolynomial.eval (blockBitLoc (cubeTailCode eqv haa) b) (rho.pullback i P))))
    exact heval.symm.trans h
  have hinner : (errorDegree (N*((primeCubeGrid qword.length k hcap).card-1)) d
      (primeCubeGrid qword.length k hcap).card : ℝ)/(Fintype.card (ZMod qword.length) : ℝ)+
      1/2^t₂ ≤ ρ₂^2 := by
    rw [primeCubeGrid_card]
    exact hsc.inner
  have hbound := composedAcceptanceProb_le_of_outerSoundness c₂₀ c₂₁ h11 V hVspec
    (by positivity) rho qfin family outerAccept ε hε houter πfin hsc.rho_le_one
    (by dsimp only [d]; positivity) hsc.nonempty.some hsc.forced hgdeg hplanes
    hsc.field hsc.mean hsc.union hsc.beta hsc.betab
    (fun _ P b => boolOf (MvPolynomial.eval (blockBitLoc (cubeTailCode eqv haa) b) P))
    (fun R P _ hvalid => harith R P hvalid)
    hsc.curve hinner
  have hboundNative : composedAcceptanceProb V rho question family π ≤ 269*ρ₂ := by
    convert hbound using 1
    · rfl
    · norm_num [ρ₂]
  have htransfer := hphysicalProb.trans (add_le_add hboundNative (le_refl _))
  rw [congrArg (fun n => Probability.eventProb (fun R : RandTape n =>
    frontierNativeRecompressedProofDecision sourceCircuits decisionCircuits
        C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (source, List.ofFn R, proof) = [true])) hrandom]
  exact htransfer

open Cslib.Circuits.Boolean in
theorem exists_frontierNativeTwoCompressions_correct
    (first second : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z : ℕ)
    (hfirst : ∀ w : List Bool, (first w.length).eval interpretation (fun i => w[i]) 0 =
      frontierHSFramedDecision scale w)
    (hsecond : ∀ w : List Bool, (second w.length).eval interpretation (fun i => w[i]) 0 =
      frontierComposedContextDecision w)
    (huniform : Turing.MultiTapeTM.ComputableInPolyTime (fun n => (second n).code)
      Turing.MultiTapeTM.encUnary encCode)
    (ε η : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) :
    let ρ := ε^((1 : ℝ)/(2*(3 : ℝ)+2))
    let ρ₂ := η^((1 : ℝ)/(2*(6 : ℝ)+2))
    ∀ t t₂ : ℕ, (1 : ℝ)/2^t ≤ ρ^2/2 → (1 : ℝ)/2^t₂ ≤ ρ₂^2/2 →
    45*ρ+(1 : ℝ)/2^(t+1) ≤ η →
    ∃ c₀ c₁ floor c₂₀ c₂₁ z₂ floor₂ : ℕ, 4 ≤ floor ∧ 4 ≤ floor₂ ∧
    ∀ (source : List Bool),
      0 < (sourceEProgram C scale (sourceSizeRuler source)).length → 0 < u →
      2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
        (sourceCapProgram C scale source).length →
      (frontierHSControl C scale source).2.1 <
        2 ^ (frontierSourceModuli C scale u source).1.length →
      0 < (frontierHSControl C scale source).2.1 →
      ∀ [Fact (Irreducible (modulus (frontierSourceModuli C scale u source).1))],
      let a := frontierHSPaddedAnswerWidth C scale u source
      let rr := (sourceHSOuterRandomRuler C scale u source).length
      (∀ R : RandTape rr, (frontierHSAnswerCircuit first C scale u source (List.ofFn R)).code.1.length ≤
        (a + 2) ^ z) →
      let rProof := (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length
      let accept := fun (R : RandTape rr) (strategy : Fin 3 → List Bool → Answer a) =>
        frontierHSContextDecision scale (frontierHSContext C scale u source (List.ofFn R))
          (List.ofFn (answerFlatten 3 a (fun i => strategy i
            (sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R))))))
      let verify := fun (R : RandTape rProof) (proof : List Bool) =>
        frontierNativeRecompressedProofDecision first second
          C scale u z floor c₀ c₁ t ρ
          z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (source, List.ofFn R, proof) = [true]
      ((∃ strategy, ∀ R, accept R strategy = true) →
        ∃ proof : List Bool,
          proof.length = frontierRecompressedProofCount C scale u z floor c₀ c₁ t ρ
            z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source *
            sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ
              z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source ∧
          ∀ R, verify R proof) ∧
      ((∀ strategy, Probability.eventProb (fun R => accept R strategy = true) ≤ ε) →
        ∀ proof, Probability.eventProb (fun R => verify R proof) ≤ 269*ρ₂+(1 : ℝ)/2^(t₂+1)) := by
  intro ρ ρ₂ t t₂ ht ht₂ hslack
  have h₁ := exists_frontierNativeComposedContext_correct first C scale u z hfirst ε hε hε1
  obtain ⟨c₀,c₁,floor,hfloor,hcompleteSound⟩ := h₁ t ht
  have h₂ := exists_frontierNativeRecompressedProofDecision_correct
    first second hsecond huniform c₀ c₁ ρ η hη hη1
  obtain ⟨c₂₀,c₂₁,z₂,floor₂,hfloor₂,hrecompress⟩ := h₂ t₂ ht₂
  refine ⟨c₀,c₁,floor,c₂₀,c₂₁,z₂,floor₂,hfloor,hfloor₂,?_⟩
  intro source he hu hc hgrid hn _
  dsimp only
  intro hcode
  have hstage₁ := hcompleteSound source hcode
  have hstage₂ := hrecompress C scale u z floor t source he hu hc hgrid hn
  let a := frontierHSPaddedAnswerWidth C scale u source
  let M := max floor (Nat.clog 2 (a+2))
  let b := Nat.clog 2 M
  let d₀ := (z+6)*(M/b)
  let k := 2^(b+1)
  let d := 6*(4*(d₀+1)*(k-1))+1
  let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ (List.replicate a false)
  have hwidth :
      frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source =
        composedAnswerBitBudget (Nat.clog 2 qword.length) d (8*d) := by
    rw [frontierComposedAnswerWidth_eq_source C scale u z floor c₀ c₁ t]
    have ha := (frontierHSPaddedAnswerWidth_eq_source C scale u source).symm
    simp only [sourceComposedAnswerWidthValue, sourceComposedDegreeProgram_eq C scale u z floor source ha, ha,
      sourceComposedConfigProgram, wirePairPrefix_wirePair,wirePairSuffix_wirePair,List.length_replicate]
    rfl
  dsimp only at hstage₁
  dsimp only [qword,d,k,d₀,b,M,a] at hwidth
  rw [hwidth] at hstage₂
  constructor
  · rintro ⟨strategy,haccept⟩
    obtain ⟨answer,hall⟩ := hstage₁.1 strategy haccept
    have hnext := hstage₂.1 answer
    have hnext' := hnext (fun R => hall R)
    obtain ⟨proof, hlen, hproof⟩ := hnext'
    exact ⟨proof, hlen, hproof⟩
  · intro houter
    apply hstage₂.2
    intro answer
    exact (hstage₁.2 houter answer).trans hslack

end PCP.HarshaSudan.BinaryPolynomial
