import PCP.HarshaSudan.Encoded.Composition.Recompression
import PCP.HarshaSudan.AroraSudan.Lemma5CS

/-!
# Completeness and soundness of the first compression

`exists_sourceComposedDecisionProgram_correct`: the composition of Lemma 5 of Harsha–Sudan
(Arora–Sudan's construction, §B.2), applied to the three-prover verifier on the encoded 3SAT input, gives a six-prover verifier computed by
polynomial-time programs. A three-prover strategy accepted on every tape yields six-prover answers
accepted on every tape, and if the three-prover verifier has soundness `ε`, the six-prover verifier
has soundness `45ρ + 2^-(t+1)` with `ρ = ε^(1/8)`. The circuit compiler, the floor and the field
schedule are chosen before the input.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS AroraSudan AroraSafra
attribute [local irreducible] sourceHSAnswerWidthProgram
  sourceHSFullAcceptProgram cubeCircuit primeCubeGridEquiv

attribute [local irreducible] compressionCubeFieldProgram compressionGeometryProgram compressionFieldProgram
  compressionFieldCoefficient compressionFieldThreshold sourceComposedGeometryProgram
  sourceComposedSamplerProgram sourceComposedRandomnessProgram sourceHSOuterRandomRuler
  primeCurveInterpolationProgram primeCurveNodeProgram sourceComposedCurveProgram primeCurveQuestionBits
  primePointChecksProgram primeComposedAnswerDecode
  sourceComposedCapProgram composedMIPVerifier constComposedProvers tapeCircuitVerifier
  primeWordComposedProvers cubeBlockProjection

open Cslib.Circuits.Boolean UniqueGames.DKKMS in
theorem exists_frontierNativeComposedContext_correct
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1) (C scale u z : ℕ)
    (hf : ∀ w : List Bool, (circuits w.length).eval interpretation (fun i => w[i]) 0 =
      frontierHSFramedDecision scale w)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let ρ := ε^((1 : ℝ)/(2*(3 : ℝ)+2))
    ∀ t : ℕ, (1 : ℝ)/2^t ≤ ρ^2/2 →
    ∃ c₀ c₁ floor : ℕ, 4 ≤ floor ∧ ∀ source : List Bool,
      let a := frontierHSPaddedAnswerWidth C scale u source
      let rr := (sourceHSOuterRandomRuler C scale u source).length
      (∀ R : RandTape rr, (frontierHSAnswerCircuit circuits C scale u source (List.ofFn R)).code.1.length ≤
        (a + 2) ^ z) →
      let M := max floor (Nat.clog 2 (a+2))
      let b := Nat.clog 2 M
      let d₀ := (z+6)*(M/b)
      let k := 2^(b+1)
      let d := 6*(4*(d₀+1)*(k-1))+1
      let D := 8*d
      let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ (List.replicate a false)
      let B := composedAnswerBitBudget (Nat.clog 2 qword.length) d D
      let rComp := (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length
      let acceptOuter := fun (R : RandTape rr) (strategy : Fin 3 → List Bool → Answer a) =>
        frontierHSContextDecision scale (frontierHSContext C scale u source (List.ofFn R))
          (List.ofFn (answerFlatten 3 a (fun i => strategy i
            (sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R))))))
      let acceptInner := fun (R : RandTape rComp) (answer : Fin 6 → List Bool → Answer B) =>
        frontierComposedContextDecision (wirePair (frontierComposedContextWithCube
          (frontierHSAnswerCubeContext circuits C scale u z floor c₀ c₁ ρ)
          C scale u z floor c₀ c₁ t ρ
          (wirePair source (List.ofFn R))) (List.ofFn (answerFlatten 6 B (fun i => answer i
            (sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ i
              (wirePair source (List.ofFn R)))))))
      (∀ strategy, (∀ R, acceptOuter R strategy = true) →
        ∃ answer, ∀ R, acceptInner R answer = true) ∧
      ((∀ strategy, Probability.eventProb (fun R => acceptOuter R strategy = true) ≤ ε) →
        ∀ answer, Probability.eventProb (fun R => acceptInner R answer = true) ≤
          45*ρ+(1 : ℝ)/2^(t+1)) := by
  classical
  intro ρ t ht
  obtain ⟨c₀,c₁,_,_,h11⟩ := Certificate.exists_planePointCertificate
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hε _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one hε.le hε1 (by positivity)
  obtain ⟨floor,hfloor,_,_,_,hfields⟩ :=
    exists_sourceComposedCurveProgram C scale u z c₀ c₁ t hρ hρ1 ht
  refine ⟨c₀, c₁, floor, hfloor, ?_⟩
  intro source a rr hcodeAll M b d₀ k d D qword B rComp acceptOuter acceptInner
  have ha : (sourceHSAnswerWidthProgram C scale u true source).length = a :=
    (frontierHSPaddedAnswerWidth_eq_source C scale u source).symm
  let : NeZero a := ⟨Nat.ne_of_gt (ha ▸ sourceComposedAnswerWidth_pos C scale u source)⟩
  let mv := d₀+1
  let N := 4*mv
  let m := 4*mv+4*mv+1
  let r₂ := Nat.clog 2 (qword.length^N)+t
  let count := primeComposedSampleCount qword.length m rr r₂ 3 5
  have hresources := hfields source
  dsimp only at hresources
  rw [ha] at hresources
  obtain ⟨hq,hcap,hH,hp,hsc,haa,hgrid,hseed,hcount,hrandom,hnodes,hsample,hcurveLaw⟩ := hresources
  let : Fact qword.length.Prime := ⟨hq⟩
  let : Nonempty (NonForcedParam (ZMod qword.length) 8) := hsc.nonempty
  let eqv := primeCubeGridEquiv qword.length k hcap
  let tag : Fin 3 → primeCubeGrid qword.length k hcap := fun i => eqv ⟨i.val,i.isLt.trans hp⟩
  let rho : BlockProjection (ZMod qword.length) m 3 := cubeBlockProjection (u := d₀) tag
  let V := tapeCircuitVerifier (m := m) (h := N*((primeCubeGrid qword.length k hcap).card-1))
    (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t)
  let question := fun (R : RandTape rr) (i : Fin 3) => sourceHSQuestionKeyProgram C scale u i
    (wirePair source (List.ofFn R))
  let c (R : RandTape rr) := frontierHSAnswerCircuit circuits C scale u source (List.ofFn R)
  have hW (R : RandTape rr) : 3 * a + (c R).code.1.length ≤ k ^ d₀ :=
    (frontierCircuitCube_capacity (by positivity) (c R) (hcodeAll R) hgrid).1
  let family : RandTape rr → ArithCircuit (ZMod qword.length) m N
      (N*((primeCubeGrid qword.length k hcap).card-1)) (primeCubeGrid qword.length k hcap).card :=
    fun R => cubeCircuit (primeCubeGrid qword.length k hcap) hH mv
      (fun j addr => cubeWireLocation eqv hp haa (hW R) ((frontierCircuitThreeCNF (c R)).lit j
        (frontierCircuitCNFClauseAtRank (c R) (cubeRankEquiv eqv mv addr).val)))
      (fun j addr => polVal ((frontierCircuitThreeCNF (c R)).pol j
        (frontierCircuitCNFClauseAtRank (c R) (cubeRankEquiv eqv mv addr).val)))
  have hNm : N ≤ m := by dsimp only [N,m]; omega
  have hcover : qword.length^N ≤ (sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source).length :=
    (Nat.pow_le_pow_right hq.one_lt.le hNm).trans
      (((le_max_right _ _).trans (primeComposedPower_le_count qword.length m rr r₂ 3 5 hnodes)).trans hcount)
  have hfield : mv*((primeCubeGrid qword.length k hcap).card-1) < Fintype.card (ZMod qword.length) := by
    simpa only [primeCubeGrid_card,ZMod.card] using hseed
  have hcircuit (R : RandTape rr) :
      (∀ answers : Fin 3 → Answer a,
        frontierHSContextDecision scale (frontierHSContext C scale u source (List.ofFn R))
          (List.ofFn (answerFlatten 3 a answers)) = true →
        ∃ P : MvPolynomial (Fin m) (ZMod qword.length),
          P.totalDegree ≤ d ∧ (family R).ValidProof P ∧
          ∀ i, rho.pullback i P =
            cubeBlockPolynomial (primeCubeGrid qword.length k hcap) (cubeTailCode eqv haa) (answers i)) ∧
      (∀ P : MvPolynomial (Fin m) (ZMod qword.length), (family R).ValidProof P →
        frontierHSContextDecision scale (frontierHSContext C scale u source (List.ofFn R))
          (List.ofFn (answerFlatten 3 a (fun i b => boolOf
            (MvPolynomial.eval (blockBitLoc (cubeTailCode eqv haa) b) (rho.pullback i P))))) = true) := by
    exact frontierNativeSourceComposedCircuit_correct circuits C scale u hf source (List.ofFn R)
      hcap hH hp haa ((a+2)^z) (hcodeAll R) hgrid hfield
  have hsampleLaw (answer : Fin 6 → List Bool → Answer B) :=
    frontierNativeComposedContext_sampler circuits C scale u z floor c₀ c₁ t ρ hfloor source
      hq hcap hH hp hnodes haa hcover hsample hcurveLaw hW answer
  constructor
  · intro strategy haccept
    let blockPoly : Fin 3 → List Bool → MvPolynomial (Fin m) (ZMod qword.length) := fun i query =>
      cubeBlockPolynomial (primeCubeGrid qword.length k hcap) (cubeTailCode eqv haa) (strategy i query)
    have hhonest (R : RandTape rr) :
        ∃ P : MvPolynomial (Fin m) (ZMod qword.length), P.totalDegree ≤ d ∧
          (family R).ValidProof P ∧ ∀ i, rho.pullback i P = blockPoly i (question R i) := by
      exact (hcircuit R).1 (fun i => strategy i (question R i)) (haccept R)
    choose f hfdeg hfvalid hfpull using hhonest
    have hV : ∀ c P, V.Satisfies c P → ∀ R, V.accept c R (V.transcript c R P) = true := by
      simpa only [V,tapeCircuitVerifier] using tapeCircuitVerifier_completeness (m := m)
        (h := N*((primeCubeGrid qword.length k hcap).card-1))
        (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t)
    have hsat : ∀ R, V.Satisfies (family R) (f R) := by
      simpa only [V,tapeCircuitVerifier] using hfvalid
    obtain ⟨answer,hall⟩ := primeWordStrategy_honest qword d V hV rho question family blockPoly f
      hfdeg (fun R i => (hfpull R i).symm) hsat hsc.forced
    refine ⟨answer,fun R => ?_⟩
    let T := fun j : Fin (Nat.clog 2 count+(t+1)) => R (Fin.cast hrandom.symm j)
    have hbits : List.ofFn T = List.ofFn R := (List.ofFn_congr hrandom R).symm
    let s := primeComposedSampler qword.length m rr r₂ 3 5 (t+1) hnodes T
    have hequiv := (hsampleLaw answer).1 T
    change acceptInner R answer = true
    dsimp only [acceptInner]
    rw [← hbits]
    exact hequiv.2 (hall s)
  · intro houterNative answer
    let π := primeWordComposedProvers (m := m) (r := rr) (a₂ := 5) (p := 3) qword d D answer
    let keys := Finset.univ.image (fun x : RandTape rr × Fin 3 => question x.1 x.2)
    let Q := ↑keys
    let qfin : RandTape rr → Fin 3 → Q := fun R i =>
      ⟨question R i,Finset.mem_image.mpr ⟨(R,i),Finset.mem_univ _,rfl⟩⟩
    let πfin : ComposedProvers (ZMod qword.length) Q m rr 5 3 :=
      ⟨(fun i key => π.block i key.val),π.point,π.planes,π.curves⟩
    let outerAccept := fun (R : RandTape rr) (answers : Fin 3 → Answer a) =>
      frontierHSContextDecision scale (frontierHSContext C scale u source (List.ofFn R))
        (List.ofFn (answerFlatten 3 a answers))
    have houter : ∀ σ : Fin 3 → Q → Answer a,
        Probability.eventProb (fun R : RandTape rr =>
          outerAccept R (fun i => σ i (qfin R i)) = true) ≤ ε := by
      intro σ
      let word := fun i => Function.extend (Subtype.val : Q → List Bool) (σ i) (fun _ _ => false)
      have hword (R : RandTape rr) (i : Fin 3) : word i (question R i) = σ i (qfin R i) :=
        Subtype.val_injective.extend_apply (σ i) (fun _ _ => false) (qfin R i)
      have hh := houterNative word
      convert hh using 1
      apply congrArg Probability.eventProb
      funext R
      simp only [outerAccept, acceptOuter]
      simp only [question] at hword
      simp only [← hword]
    have hVspec := tapeCircuitVerifier_spec (m := m)
      (h := N*((primeCubeGrid qword.length k hcap).card-1))
      (k := (primeCubeGrid qword.length k hcap).card)
      (primePointSampler_eventProb qword.length N t) d
    have hgdeg : ∀ (R : RandTape rr) (forced : Fin 8 → (Fin m → ZMod qword.length))
        (t₀ : NonForcedParam (ZMod qword.length) 8) (w : Fin m → ZMod qword.length),
        (πfin.curves R (curveOf forced t₀.1 w)).totalDegree ≤ d*8 := by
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
      exact (hcircuit R).2 P (by simpa only [V,tapeCircuitVerifier] using hvalid)
    have hinner : (errorDegree (N*((primeCubeGrid qword.length k hcap).card-1)) d
        (primeCubeGrid qword.length k hcap).card : ℝ)/(Fintype.card (ZMod qword.length) : ℝ)+
        1/2^t ≤ ρ^2 := by
      rw [primeCubeGrid_card]
      exact hsc.inner
    have hbound := composedAcceptanceProb_le_of_outerSoundness c₀ c₁ h11 V hVspec
      (by positivity) rho qfin family outerAccept ε hε houter πfin hsc.rho_le_one
      (by dsimp only [d]; positivity) hsc.nonempty.some hsc.forced hgdeg hplanes
      hsc.field hsc.mean hsc.union hsc.beta hsc.betab
      (fun _ P b => boolOf (MvPolynomial.eval (blockBitLoc (cubeTailCode eqv haa) b) P))
      (fun R P _ hvalid => harith R P hvalid)
      hsc.curve hinner
    have hboundNative : composedAcceptanceProb V rho question family π ≤ 45*ρ := by
      convert hbound using 1
      · rfl
      · norm_num [ρ]
    have hprob := (hsampleLaw answer).2.trans (add_le_add hboundNative (le_refl _))
    dsimp only [acceptInner]
    rw [congrArg (fun n => Probability.eventProb (fun R : RandTape n =>
      frontierComposedContextDecision (wirePair (frontierComposedContextWithCube
        (frontierHSAnswerCubeContext circuits C scale u z floor c₀ c₁ ρ)
        C scale u z floor c₀ c₁ t ρ (wirePair source (List.ofFn R)))
        (List.ofFn (answerFlatten 6 B (fun i => answer i
          (sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ i
            (wirePair source (List.ofFn R))))))) = true)) hrandom]
    exact hprob

end PCP.HarshaSudan.BinaryPolynomial
