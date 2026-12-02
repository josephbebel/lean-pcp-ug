import PCP.HarshaSudan.Encoded.Composition.Profiles
import PCP.HarshaSudan.Encoded.Composition.Context
import PCP.HarshaSudan.Encoded.Cube.Honest
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierDecisionCircuit

/-!
# The composed decision as `composedAccept`

The native circuit and cube construction implement the composed verifier's acceptance predicate.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS AroraSudan AroraSafra

open Cslib.Circuits.Boolean UniqueGames.DKKMS in
theorem frontierNativeComposedContext_global
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (hfloor : 4 ≤ floor) (source tape : List Bool) [NeZero (frontierHSPaddedAnswerWidth C scale u source)] :
    let a := frontierHSPaddedAnswerWidth C scale u source
    let M := max floor (Nat.clog 2 (a+2))
    let b := Nat.clog 2 M
    let d₀ := (z+6)*(M/b)
    let mv := d₀+1
    let N := 4*mv
    let m := 4*mv+4*mv+1
    let k := 2^(b+1)
    let d := 6*(N*(k-1))+1
    let D := 8*d
    let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ (List.replicate a false)
    let rr := (sourceHSOuterRandomRuler C scale u source).length
    let r₂ := Nat.clog 2 (qword.length^N)+t
    ∀ hq : qword.length.Prime,
      letI : Fact qword.length.Prime := ⟨hq⟩
      ∀ (hcap : k ≤ qword.length) (hH : (primeCubeGrid qword.length k hcap).Nonempty) (hp : 3 < k)
        (haa : a ≤ k^d₀) (s : ComposedSample (ZMod qword.length) m rr r₂ 3 5),
        sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ (wirePair source tape) =
          wirePair qword (primeComposedSampleBits s) →
        qword.length^N ≤ (sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source).length →
        let c (outer : RandTape rr) := frontierHSAnswerCircuit circuits C scale u source (List.ofFn outer)
        ∀ hW : ∀ outer, 3 * a + (c outer).code.1.length ≤ k ^ d₀,
        let e := primeCubeGridEquiv qword.length k hcap
        let tag : Fin 3 → primeCubeGrid qword.length k hcap := fun j => e ⟨j.val,j.isLt.trans hp⟩
        let clause (outer : RandTape rr) (addr : Cube.Addr (primeCubeGrid qword.length k hcap) mv) :=
          frontierCircuitCNFClauseAtRank (c outer) (cubeRankEquiv e mv addr).val
        let family (outer : RandTape rr) := cubeCircuit (primeCubeGrid qword.length k hcap) hH mv
          (fun j addr => cubeWireLocation e hp haa (hW outer)
            ((frontierCircuitThreeCNF (c outer)).lit j (clause outer addr)))
          (fun j addr => polVal ((frontierCircuitThreeCNF (c outer)).pol j (clause outer addr)))
        let circuit := fun _ : RandTape rr => family s.outer
        let V := tapeCircuitVerifier (m := m) (h := N*((primeCubeGrid qword.length k hcap).card-1))
          (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t)
        sourceComposedCurveProgram C scale u z floor c₀ c₁ t ρ (wirePair source tape) =
          wirePair qword (primeCurveQuestionBits (s.outer,curveCoeffs 8 (composedCurve V (cubeBlockProjection tag) circuit s))) →
        ∀ answer : Fin 6 → List Bool → Answer (composedAnswerBitBudget (Nat.clog 2 qword.length) d D),
          let answers := (List.ofFn fun i : Fin 6 => List.ofFn (answer i
            (sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ i (wirePair source tape)))).flatten
          composedContextDecisionProgram (wirePair (sourceComposedContextWithCube
            (frontierHSAnswerCubeContext circuits C scale u z floor c₀ c₁ ρ)
            C scale u z floor c₀ c₁ t ρ (wirePair source tape)) answers) = [true] ↔
            composedAccept V (cubeBlockProjection tag)
              (fun R i => sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R)))
              family
              (primeWordComposedProvers qword d D answer) s := by
  dsimp only
  let a := frontierHSPaddedAnswerWidth C scale u source
  intro hq hcap hH hp haa s hsample hcover hW hcurve
  let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ (List.replicate a false)
  let : Fact qword.length.Prime := ⟨hq⟩
  let M := max floor (Nat.clog 2 (a+2))
  let b := Nat.clog 2 M
  let d₀ := (z+6)*(M/b)
  let mv := d₀+1
  let N := 4*mv
  let m := 4*mv+4*mv+1
  let k := 2^(b+1)
  let d := 6*(N*(k-1))+1
  let D := 8*d
  let rr := (sourceHSOuterRandomRuler C scale u source).length
  let e := primeCubeGridEquiv qword.length k hcap
  let tag : Fin 3 → primeCubeGrid qword.length k hcap := fun j => e ⟨j.val,j.isLt.trans hp⟩
  let V := tapeCircuitVerifier (m := m) (h := N*((primeCubeGrid qword.length k hcap).card-1))
    (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t)
  let c (outer : RandTape rr) := frontierHSAnswerCircuit circuits C scale u source (List.ofFn outer)
  let clause (outer : RandTape rr) (addr : Cube.Addr (primeCubeGrid qword.length k hcap) mv) :=
    frontierCircuitCNFClauseAtRank (c outer) (cubeRankEquiv e mv addr).val
  let family (outer : RandTape rr) := cubeCircuit (primeCubeGrid qword.length k hcap) hH mv
    (fun j addr => cubeWireLocation e hp haa (hW outer)
      ((frontierCircuitThreeCNF (c outer)).lit j (clause outer addr)))
    (fun j addr => polVal ((frontierCircuitThreeCNF (c outer)).pol j (clause outer addr)))
  let circuit := fun _ : RandTape rr => family s.outer
  let question := fun (R : RandTape rr) (i : Fin 3) => sourceHSQuestionKeyProgram C scale u i
    (wirePair source (List.ofFn R))
  have ha : (sourceHSAnswerWidthProgram C scale u true source).length = a :=
    (frontierHSPaddedAnswerWidth_eq_source C scale u source).symm
  have hqconfig : wirePairPrefix (sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source) = qword := by
    simp only [sourceComposedConfigProgram, wirePairPrefix_wirePair,ha]
    rfl
  have hmword : (wirePairPrefix (wirePairSuffix (sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source))).length = m := by
    simp only [sourceComposedConfigProgram, compressionGeometryProgram_reflect, ha,
      wirePairPrefix_wirePair,wirePairSuffix_wirePair,List.length_replicate]
    change 8*mv+1 = m
    dsimp only [m]
    omega
  have hqueries := fun slot => sourceComposedQuestionProgram_correct C scale u z floor c₀ c₁ t ρ
    source tape qword V (cubeBlockProjection tag) circuit s hqconfig hmword hsample hcurve slot
  intro answer
  have hn := frontierNativeComposedContext_accepts circuits C scale u z floor c₀ c₁ t ρ hfloor
    source tape hq hcap hH hp haa s hsample hcover (hW s.outer) (List Bool) question
    ((List.ofFn fun i : Fin 6 => List.ofFn (answer i
      (sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ i (wirePair source tape)))).flatten)
  have hprofile := primeWordComposedProvers_accepts_flatten qword d D V (cubeBlockProjection tag)
    question circuit answer s (fun slot => sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ slot
      (wirePair source tape)) hqueries
  have hlast := composedAccept_circuit_congr V (cubeBlockProjection tag) question circuit family
    (primeWordComposedProvers qword d D answer) s rfl
  exact (hn.trans hprofile).trans hlast

theorem composedContextDecisionProgram_getD_true_iff (bits : List Bool) :
    (composedContextDecisionProgram bits).getD 0 false = true ↔
      composedContextDecisionProgram bits = [true] := by
  simp only [composedContextDecisionProgram, List.getD_cons_zero, List.cons.injEq, and_true]

open Cslib.Circuits.Boolean UniqueGames.DKKMS in
theorem frontierNativeComposedContext_sampler
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (hfloor : 4 ≤ floor) (source : List Bool) [NeZero (frontierHSPaddedAnswerWidth C scale u source)] :
    let a := frontierHSPaddedAnswerWidth C scale u source
    let M := max floor (Nat.clog 2 (a+2))
    let b := Nat.clog 2 M
    let d₀ := (z+6)*(M/b)
    let mv := d₀+1
    let N := 4*mv
    let m := 4*mv+4*mv+1
    let k := 2^(b+1)
    let d := 6*(N*(k-1))+1
    let D := 8*d
    let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ (List.replicate a false)
    let rr := (sourceHSOuterRandomRuler C scale u source).length
    let r₂ := Nat.clog 2 (qword.length^N)+t
    ∀ hq : qword.length.Prime,
      letI : Fact qword.length.Prime := ⟨hq⟩
      ∀ (hcap : k ≤ qword.length) (hH : (primeCubeGrid qword.length k hcap).Nonempty)
        (hp : 3 < k) (hnodes : 5+3 < qword.length) (haa : a ≤ k^d₀),
        qword.length^N ≤ (sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source).length →
        let rComp := Nat.clog 2 (primeComposedSampleCount qword.length m rr r₂ 3 5)+(t+1)
        let sample := primeComposedSampler qword.length m rr r₂ 3 5 (t+1) hnodes
        let e := primeCubeGridEquiv qword.length k hcap
        let tag : Fin 3 → primeCubeGrid qword.length k hcap := fun j => e ⟨j.val,j.isLt.trans hp⟩
        let V := tapeCircuitVerifier (m := m) (h := N*((primeCubeGrid qword.length k hcap).card-1))
          (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t)
        (∀ R : RandTape rComp,
          sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ (wirePair source (List.ofFn R)) =
            wirePair qword (primeComposedSampleBits (sample R))) →
        (∀ (R : RandTape rComp)
          (lit : Fin 3 → Cube.Addr (primeCubeGrid qword.length k hcap) mv →
            Cube.Addr (primeCubeGrid qword.length k hcap) mv)
          (pol : Fin 3 → Cube.Addr (primeCubeGrid qword.length k hcap) mv → ZMod qword.length),
          sourceComposedCurveProgram C scale u z floor c₀ c₁ t ρ (wirePair source (List.ofFn R)) =
            wirePair qword (primeCurveQuestionBits ((sample R).outer, curveCoeffs 8
              (composedCurve V (cubeBlockProjection tag)
                (fun _ : RandTape rr => cubeCircuit (primeCubeGrid qword.length k hcap) hH mv lit pol)
                (sample R))))) →
        let c (outer : RandTape rr) := frontierHSAnswerCircuit circuits C scale u source (List.ofFn outer)
        ∀ hW : ∀ outer, 3 * a + (c outer).code.1.length ≤ k ^ d₀,
        ∀ answer : Fin 6 → List Bool → Answer (composedAnswerBitBudget (Nat.clog 2 qword.length) d D),
          let question := fun (R : RandTape rComp) i =>
            sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ i (wirePair source (List.ofFn R))
          let accept := fun R : RandTape rComp =>
            frontierComposedContextDecision (wirePair (frontierComposedContextWithCube
              (frontierHSAnswerCubeContext circuits C scale u z floor c₀ c₁ ρ)
              C scale u z floor c₀ c₁ t ρ (wirePair source (List.ofFn R)))
              (List.ofFn (answerFlatten 6 _ (fun i => answer i (question R i))))) = true
          let outerQuestion := fun (R : RandTape rr) i =>
            sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R))
          let family (outer : RandTape rr) := cubeCircuit (primeCubeGrid qword.length k hcap) hH mv
            (fun j addr => cubeWireLocation e hp haa (hW outer) ((frontierCircuitThreeCNF (c outer)).lit j
              (frontierCircuitCNFClauseAtRank (c outer) (cubeRankEquiv e mv addr).val)))
            (fun j addr => polVal ((frontierCircuitThreeCNF (c outer)).pol j
              (frontierCircuitCNFClauseAtRank (c outer) (cubeRankEquiv e mv addr).val)))
          let provers := primeWordComposedProvers qword d D answer
          (∀ R : RandTape rComp,
            accept R ↔ composedAccept V (cubeBlockProjection tag) outerQuestion family provers (sample R)) ∧
          Probability.eventProb accept ≤
            composedAcceptanceProb V (cubeBlockProjection tag) outerQuestion family provers +
              (1 : ℝ)/2^(t+1) := by
  dsimp only
  intro hq hcap hH hp hnodes haa hcover hsample hcurve hW answer
  let : Fact _ := Fact.mk hq
  constructor
  · intro R
    have hglobal := frontierNativeComposedContext_global circuits C scale u z floor c₀ c₁ t ρ hfloor
      source (List.ofFn R) hq hcap hH hp haa _ (hsample R) hcover hW (hcurve R _ _) answer
    dsimp only at hglobal
    rw [← hglobal, frontierComposedContextDecision_eq_bit, frontierComposedContextWithCube_eq_source]
    rw [← answerFlatten_ofFn 6 _ (answerFlatten 6 _ (fun i => answer i
      (sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ i (wirePair source (List.ofFn R)))))]
    simp only [Equiv.symm_apply_apply]
    exact composedContextDecisionProgram_getD_true_iff _
  · unfold composedAcceptanceProb
    refine le_trans (le_of_eq (congrArg Probability.eventProb (funext fun R => ?_)))
      (primeComposedSampler_eventProb _ _ _ _ _ _ _ hnodes _)
    have hglobal := frontierNativeComposedContext_global circuits C scale u z floor c₀ c₁ t ρ hfloor
      source (List.ofFn R) hq hcap hH hp haa _ (hsample R) hcover hW (hcurve R _ _) answer
    dsimp only at hglobal
    apply propext
    rw [← hglobal, frontierComposedContextDecision_eq_bit, frontierComposedContextWithCube_eq_source]
    rw [← answerFlatten_ofFn 6 _ (answerFlatten 6 _ (fun i => answer i
      (sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ i (wirePair source (List.ofFn R)))))]
    simp only [Equiv.symm_apply_apply]
    exact composedContextDecisionProgram_getD_true_iff _

open Cslib.Circuits.Boolean UniqueGames.DKKMS in
/-- The native first-compression cube verifies the compact source decision. -/
theorem frontierNativeSourceComposedCircuit_correct
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u : ℕ)
    (hf : ∀ w : List Bool, (circuits w.length).eval interpretation (fun i => w[i]) 0 =
      frontierHSFramedDecision scale w)
    (source tape : List Bool) {q k v : ℕ} [Fact q.Prime]
    [NeZero (frontierHSPaddedAnswerWidth C scale u source)]
    (hcap : k ≤ q) (hH : (primeCubeGrid q k hcap).Nonempty) (hp : 3 < k)
    (haa : frontierHSPaddedAnswerWidth C scale u source ≤ k ^ v)
    (s : ℕ) (hs : (frontierHSAnswerCircuit circuits C scale u source tape).code.1.length ≤ s)
    (hgrid : tseitinBound (3 * frontierHSPaddedAnswerWidth C scale u source) s ≤ k ^ v)
    (hfield : (v + 1) * ((primeCubeGrid q k hcap).card - 1) < Fintype.card (ZMod q)) :
    let a := frontierHSPaddedAnswerWidth C scale u source
    let c := frontierHSAnswerCircuit circuits C scale u source tape
    let hW := (frontierCircuitCube_capacity (by omega : 0 < k) c hs hgrid).1
    let grid := primeCubeGrid q k hcap
    let e := primeCubeGridEquiv q k hcap
    let clause (y : Cube.Addr grid (v + 1)) :=
      frontierCircuitCNFClauseAtRank c (cubeRankEquiv e (v + 1) y).val
    let lit := fun j y => cubeWireLocation e hp haa hW ((frontierCircuitThreeCNF c).lit j (clause y))
    let pol := fun j y => polVal ((frontierCircuitThreeCNF c).pol j (clause y))
    let circuit := cubeCircuit grid hH (v + 1) lit pol
    let tag : Fin 3 → grid := fun i => e ⟨i.val, i.isLt.trans hp⟩
    let accept (answers : Fin 3 → Answer a) :=
      frontierHSContextDecision scale (frontierHSContext C scale u source tape)
        (List.ofFn (answerFlatten 3 a answers))
    (∀ answers, accept answers = true →
      ∃ P : MvPolynomial (Fin (4 * (v + 1) + 4 * (v + 1) + 1)) (ZMod q),
        P.totalDegree ≤ 6 * (4 * (v + 1) * (k - 1)) + 1 ∧ circuit.ValidProof P ∧
        ∀ i, (cubeBlockProjection tag).pullback i P =
          cubeBlockPolynomial grid (cubeTailCode e haa) (answers i)) ∧
    (∀ P, circuit.ValidProof P →
      accept (fun i b => boolOf (MvPolynomial.eval (blockBitLoc (cubeTailCode e haa) b)
        ((cubeBlockProjection tag).pullback i P))) = true) := by
  dsimp only
  let c := frontierHSAnswerCircuit circuits C scale u source tape
  have hroom := frontierCircuitCube_capacity (by omega : 0 < k) c hs hgrid
  constructor
  · intro answers haccept
    have he := frontierHSAnswerCircuit_eval_decision circuits C scale u hf source tape
      (answerFlatten 3 _ answers)
    obtain ⟨P, hdeg, hvalid, hpull⟩ := frontierNativeCubeCircuit_honest hH
      (primeCubeGridEquiv q k hcap) hp haa c hroom.1 hfield answers (he.trans haccept)
    exact ⟨P, by simpa only [primeCubeGrid_card] using hdeg, hvalid, hpull⟩
  · intro P hvalid
    have h := frontierNativeCubeCircuit_accepts hH (primeCubeGridEquiv q k hcap)
      hp haa c hroom.1 hroom.2 P hvalid
    exact (frontierHSAnswerCircuit_eval_decision circuits C scale u hf source tape _).symm.trans h

end PCP.HarshaSudan.BinaryPolynomial
