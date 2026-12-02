import PCP.HarshaSudan.Encoded.Composition.Curve
import PCP.HarshaSudan.Encoded.Composition.FrontierCurve
import PCP.HarshaSudan.Encoded.Composition.SourceGeometry

/-!
# The curve question computed from the source

`sourceComposedCurveProgram` computes, from the source and the composed random tape, the curve
question of the first composed verifier: the outer random string and every coefficient of the
curve through the nine interpolation points of `sourceComposedGeometryProgram`. The curve parameter
`t₁` fixes the last node but is not part of the question. The program is in `FP`, and
`exists_sourceComposedCurveProgram` chooses one `floor` for which, for every source and tape, the
output is the code of the curve question of `composedCurve` at the sampled point.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS AroraSudan AroraSafra

/-- The curve question on `wirePair source tape`: the field ruler paired with the outer random string
and the coefficient matrix of the curve through the nine points of
`sourceComposedGeometryProgram`, at the nodes `1, …, 8, t₁`. -/
noncomputable def sourceComposedCurveProgram (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (bits : List Bool) : List Bool :=
  let config := sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ (wirePairPrefix bits)
  let qword := wirePairPrefix config
  let mword := wirePairPrefix (wirePairSuffix config)
  let sample := wirePairSuffix (sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ bits)
  let tCode := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample))))
  let nodes := primeCurveNodeProgram 8 (wirePair qword tCode)
  let table := (List.ofFn (fun slot : Fin 9 =>
    wirePairSuffix (sourceComposedGeometryProgram C scale u z floor c₀ c₁ t ρ slot bits))).flatten
  wirePair qword (wirePair (wirePairPrefix sample)
    (primeCurveCoefficientsProgram 9 (wirePair qword (wirePair mword (wirePair nodes table)))))

open UniqueGames.DKKMS in
theorem frontierComposedCurve_eq_program (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (source tape : List Bool) :
    frontierComposedCurve C scale u z floor c₀ c₁ t ρ source tape =
      sourceComposedCurveProgram C scale u z floor c₀ c₁ t ρ (wirePair source tape) := by
  simp only [frontierComposedCurve, frontierSampleCurve, sourceComposedCurveProgram,
    sourceComposedGeometryProgram, sourceComposedSamplerProgram, frontierComposedConfig_eq_source,
    frontierHSPaddedAnswerWidth_eq_source, compressionGeometryProgram_reflect,
    frontierComposedGeometry_eq_program, frontierCurveNodes_eq_program, frontierCurveCoefficients_eq_program,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceComposedCurveProgram_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceComposedCurveProgram C scale u z floor c₀ c₁ t ρ (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits :=
  (frontierComposedCurve_computableInPolyTime C scale u z floor c₀ c₁ t ρ).of_enc_eq fun x =>
    congrArg encBits (frontierComposedCurve_eq_program C scale u z floor c₀ c₁ t ρ x.1 x.2).symm

attribute [local irreducible] sourceComposedConfigProgram sourceComposedSamplerProgram
  sourceComposedGeometryProgram primeCurveNodeProgram primeCurveCoefficientsProgram


attribute [local irreducible] sourceComposedCurveProgram sourceHSAnswerWidthProgram
  compressionCubeFieldProgram compressionGeometryProgram sourceComposedCapProgram

open Turing.MultiTapeTM in
/-- For fixed parameters with `0 < ρ ≤ 1` and `1/2^t ≤ ρ²/2` there is one `floor ≥ 4` such that,
for every source and tape `R`, the curve program outputs the code of the curve question of
`composedCurve` at the sample `primeComposedSampler … R`, for every cube circuit. -/
theorem exists_sourceComposedCurveProgram (C scale u z c₀ c₁ t : ℕ)
    {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ≤1) (ht : (1 : ℝ)/2^t≤ρ^2/2) :
    ∃ floor : ℕ, 4 ≤ floor ∧
      ComputableInPolyTime (fun x : List Bool × List Bool =>
        sourceComposedCurveProgram C scale u z floor c₀ c₁ t ρ (wirePair x.1 x.2))
        (Turing.MultiTapeTM.encPair encBits encBits) encBits ∧
      ComputableInPolyTime (fun x : List Bool × List Bool =>
        sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ (wirePair x.1 x.2))
        (Turing.MultiTapeTM.encPair encBits encBits) encBits ∧
      ComputableInPolyTime (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ)
        encBits encBits ∧
      ∀ source : List Bool,
        let width := (sourceHSAnswerWidthProgram C scale u true source).length
        let M := max floor (Nat.clog 2 (width+2))
        let b := Nat.clog 2 M
        let d₀ := (z+6)*(M/b)
        let mv := d₀+1
        let N := 4*mv
        let m := 4*mv+4*mv+1
        let k := 2^(b+1)
        let h := 4*mv*(k-1)
        let d := 6*h+1
        let E := errorDegree h d k
        let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ (List.replicate width false)
        let rr := (sourceHSOuterRandomRuler C scale u source).length
        let r₂ := Nat.clog 2 (qword.length^N)+t
        let count := primeComposedSampleCount qword.length m rr r₂ 3 5
        ∃ hq : qword.length.Prime,
          letI : Fact qword.length.Prime := ⟨hq⟩
          ∃ (hcap : k≤qword.length) (hH : (primeCubeGrid qword.length k hcap).Nonempty) (hp : 3<k),
            SideConditions (ZMod qword.length) 3 5 m d c₀ c₁ E t ρ ∧
            width≤k^d₀ ∧ tseitinBound (3*width) ((width+2)^z)≤k^d₀ ∧
            mv*(k-1)<qword.length ∧
            count≤(sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source).length ∧
            (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length =
              Nat.clog 2 count+(t+1) ∧
            ∃ hnodes : 5+3<qword.length,
              (∀ R : RandTape (Nat.clog 2 count+(t+1)),
                sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ (wirePair source (List.ofFn R)) =
                  wirePair qword (primeComposedSampleBits
                    (primeComposedSampler qword.length m rr r₂ 3 5 (t+1) hnodes R))) ∧
              ∀ (R : RandTape (Nat.clog 2 count+(t+1)))
                (lit : Fin 3 → Cube.Addr (primeCubeGrid qword.length k hcap) mv →
                  Cube.Addr (primeCubeGrid qword.length k hcap) mv)
                (pol : Fin 3 → Cube.Addr (primeCubeGrid qword.length k hcap) mv → ZMod qword.length),
                let tag : Fin 3 → primeCubeGrid qword.length k hcap := fun j =>
                  primeCubeGridEquiv qword.length k hcap ⟨j.val,j.isLt.trans hp⟩
                let s := primeComposedSampler qword.length m rr r₂ 3 5 (t+1) hnodes R
                sourceComposedCurveProgram C scale u z floor c₀ c₁ t ρ (wirePair source (List.ofFn R)) =
                  wirePair qword (primeCurveQuestionBits (s.outer,curveCoeffs 8 (composedCurve
                      (tapeCircuitVerifier (m := m) (h := N*((primeCubeGrid qword.length k hcap).card-1))
                        (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t))
                      (cubeBlockProjection tag)
                      (fun _ : RandTape rr => cubeCircuit (primeCubeGrid qword.length k hcap) hH mv lit pol) s))) := by
  obtain ⟨floor, hfloor, _, hsampler, hruler, hfields⟩ :=
    exists_sourceComposedGeometryProgram C scale u z c₀ c₁ t hρ hρ1 ht
  refine ⟨floor, hfloor, sourceComposedCurveProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ,
    hsampler, hruler, fun source => ?_⟩
  obtain ⟨hq,hcap,hH,hp,hsc,haa,hgrid,hseed,hcount,hrandom,hnodes,hsample,hgeometry⟩ := hfields source
  let width := (sourceHSAnswerWidthProgram C scale u true source).length
  let M := max floor (Nat.clog 2 (width+2))
  let b := Nat.clog 2 M
  let d₀ := (z+6)*(M/b)
  let mv := d₀+1
  let N := 4*mv
  let m := 4*mv+4*mv+1
  let k := 2^(b+1)
  let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ (List.replicate width false)
  let : Fact qword.length.Prime := ⟨hq⟩
  let rr := (sourceHSOuterRandomRuler C scale u source).length
  let r₂ := Nat.clog 2 (qword.length^N)+t
  let tag : Fin 3 → primeCubeGrid qword.length k hcap := fun j =>
    primeCubeGridEquiv qword.length k hcap ⟨j.val,j.isLt.trans hp⟩
  refine ⟨hq,hcap,hH,hp,hsc,haa,hgrid,hseed,hcount,hrandom,hnodes,hsample,fun R lit pol => ?_⟩
  let s := primeComposedSampler qword.length m rr r₂ 3 5 (t+1) hnodes R
  let V := tapeCircuitVerifier (m := m) (h := N*((primeCubeGrid qword.length k hcap).card-1))
    (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t)
  let circuit : RandTape rr → _ := fun _ => cubeCircuit (primeCubeGrid qword.length k hcap) hH mv lit pol
  let mword := wirePairPrefix (wirePairSuffix (sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source))
  have hqconfig : wirePairPrefix (sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source) = qword := by
    simp only [sourceComposedConfigProgram, wirePairPrefix_wirePair]
    rfl
  have hmword : mword.length=m := by
    simp only [mword,sourceComposedConfigProgram, compressionGeometryProgram_reflect,
      wirePairPrefix_wirePair,wirePairSuffix_wirePair,List.length_replicate]
    change 8*mv+1=m
    dsimp only [m]
    omega
  have htable : (List.ofFn (fun slot : Fin 9 =>
      wirePairSuffix (sourceComposedGeometryProgram C scale u z floor c₀ c₁ t ρ slot
        (wirePair source (List.ofFn R))))).flatten =
      (List.ofFn (fun slot => primeVectorBits (composedCurvePoints V (cubeBlockProjection tag) circuit s slot))).flatten := by
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext slot
    rw [hgeometry R lit pol slot,wirePairSuffix_wirePair]
  change sourceComposedCurveProgram C scale u z floor c₀ c₁ t ρ (wirePair source (List.ofFn R)) =
    wirePair qword (wirePair (List.ofFn s.outer)
      (List.ofFn (fun j : Fin m => primeVectorBits (curveCoeffs 8
        (composedCurve V (cubeBlockProjection tag) circuit s) j))).flatten)
  simp only [sourceComposedCurveProgram,wirePairPrefix_wirePair]
  rw [hqconfig,hsample R]
  simp only [primeComposedSampleBits_eq_wirePair, wirePairSuffix_wirePair,wirePairPrefix_wirePair]
  rw [primeCurveNodeProgram_eq 8 qword rfl s.t₁,htable]
  exact congrArg (fun rows => wirePair qword (wirePair (List.ofFn s.outer) rows))
    (primeCurveCoefficientsProgram_composed V (cubeBlockProjection tag) circuit s qword mword rfl hmword)

end PCP.HarshaSudan.BinaryPolynomial
