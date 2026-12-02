import PCP.HarshaSudan.Encoded.Recompression.Sampler
import PCP.HarshaSudan.Encoded.Recompression.FrontierCurve
import PCP.HarshaSudan.Encoded.Composition.Geometry
import PCP.HarshaSudan.Encoded.Composition.Curve

/-!
# The curve of the second compression

In the second application of the Arora–Sudan composition (§B.2), with six block provers and five
inner queries, the curve question is the degree-11 curve through twelve points determined by the
sample. This file gives polynomial-time programs computing, from the source word and the random
tape, each of the twelve interpolation points (`sourceRecompressedGeometryProgram`) and the
coefficients of the curve together with the outer tape (`sourceRecompressedCurveProgram`), and
proves they agree with `composedCurvePoints` and `composedCurve`. The curve question contains the
outer tape but not the interpolation parameter.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS AroraSudan AroraSafra

/-- Interpolation point `slot` of the second compression's curve, as fixed-width field words,
paired with the field modulus. It is computed from the source configuration and the sample
produced by `sourceRecompressedSamplerProgram`. -/
noncomputable def sourceRecompressedGeometryProgram (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (slot : Fin 12) (bits : List Bool) : List Bool :=
  let source := wirePairPrefix bits
  let a := List.replicate (sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source) false
  let geometry := compressionGeometryProgram floor₂ z₂ a
  let kword := List.replicate (wirePairSuffix (wirePairPrefix (wirePairSuffix geometry))).length false
  let mvword := List.replicate ((wirePairPrefix (wirePairPrefix (wirePairSuffix geometry))).length+1) false
  let config := sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  let sample := wirePairSuffix (sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ bits)
  wirePair (wirePairPrefix config) (primeComposedGeometryProgram 6 t₂ slot
    (wirePair config (wirePair kword (wirePair mvword sample))))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem sourceRecompressedGeometryProgram_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (slot : Fin 12) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceRecompressedGeometryProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hsource := fst encBits encBits
  have ha := (sourceComposedAnswerWidthValue_computableInPolyTime C scale u z floor c₀ c₁ t ρ).comp hsource
  have hk := (bitsReplicate false).comp ((compressionCubeGridWidth_computableInPolyTime floor₂).comp ha)
  have hv := (bitsReplicate false).comp (unary_add'
    ((compressionGeometryAddressWidth_computableInPolyTime floor₂ z₂).comp ha) (const 1))
  have hc := (sourceRecompressedConfigProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).comp hsource
  have hs := wirePairSuffix_computableInPolyTime.comp
    (sourceRecompressedSamplerProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)
  have hg := primeComposedGeometryProgram_computableInPolyTime 6 t₂ slot hc hk hv hs
  have h := wirePair_computableInPolyTime.comp
    ((wirePairPrefix_computableInPolyTime.comp hc).prod hg)
  simpa only [sourceRecompressedGeometryProgram, compressionGeometryProgram_reflect,
    List.length_replicate, wirePairPrefix_wirePair, wirePairSuffix_wirePair, Function.comp_def] using h

attribute [local irreducible] sourceComposedAnswerWidthValue compressionGeometryProgram
  compressionCubeFieldProgram sourceRecompressedConfigProgram sourceRecompressedSamplerProgram
  sourceRecompressedCapProgram compressionPointCapProgram primeComposedGeometryProgram

attribute [local irreducible] sourceRecompressedGeometryProgram

theorem sourceRecompressedGeometryProgram_correct (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source tape : List Bool) :
    let A := sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source
    let M := max floor₂ (Nat.clog 2 (A+2))
    let b := Nat.clog 2 M
    let d₀ := (z₂+6)*(M/b)
    let mv := d₀+1
    let m := 4*mv+4*mv+1
    let k := 2^(b+1)
    let qword := compressionCubeFieldProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ (List.replicate A false)
    let rr := (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length
    let r₂ := Nat.clog 2 (qword.length^(4*mv))+t₂
    ∀ hq : qword.length.Prime,
      letI : Fact qword.length.Prime := ⟨hq⟩
      ∀ (hcap : k≤qword.length) (hH : (primeCubeGrid qword.length k hcap).Nonempty) (hp : 6<k)
        (s : ComposedSample (ZMod qword.length) m rr r₂ 6 5),
        sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source tape) =
          wirePair qword (primeComposedSampleBits s) →
        qword.length^(4*mv)≤(sourceRecompressedCapProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length →
        ∀ (lit : Fin 3 → Cube.Addr (primeCubeGrid qword.length k hcap) mv → Cube.Addr (primeCubeGrid qword.length k hcap) mv)
          (pol : Fin 3 → Cube.Addr (primeCubeGrid qword.length k hcap) mv → ZMod qword.length) (slot : Fin 12),
          let tag : Fin 6 → primeCubeGrid qword.length k hcap := fun j =>
            primeCubeGridEquiv qword.length k hcap ⟨j.val,j.isLt.trans hp⟩
          sourceRecompressedGeometryProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot (wirePair source tape) =
            wirePair qword (primeVectorBits (composedCurvePoints
              (tapeCircuitVerifier (m := m) (h := 4*mv*((primeCubeGrid qword.length k hcap).card-1))
                (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length (4*mv) t₂))
              (cubeBlockProjection tag)
              (fun _ : RandTape rr => cubeCircuit (primeCubeGrid qword.length k hcap) hH mv lit pol) s slot)) := by
  let A := sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source
  let M := max floor₂ (Nat.clog 2 (A+2))
  let b := Nat.clog 2 M
  let d₀ := (z₂+6)*(M/b)
  let mv := d₀+1
  let m := 4*mv+4*mv+1
  let k := 2^(b+1)
  let a := List.replicate A false
  let qword := compressionCubeFieldProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ a
  dsimp only
  intro hq
  let : Fact qword.length.Prime := ⟨hq⟩
  intro hcap hH hp s hsample hc lit pol slot
  simp only [sourceRecompressedGeometryProgram,wirePairPrefix_wirePair]
  rw [hsample]
  simp only [wirePairSuffix_wirePair]
  simp only [sourceRecompressedConfigProgram,compressionGeometryProgram_reflect,
    wirePairPrefix_wirePair,wirePairSuffix_wirePair,List.length_replicate]
  let rword := sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source
  let r₂word := primeSamplerRandomnessProgram t₂
    (wirePair qword (wirePair (List.replicate (4*mv) false) (compressionPointCapProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ a)))
  let cap := sourceRecompressedCapProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  have hG := primeComposedGeometryProgram_eq hcap hH hp t₂ qword (List.replicate (8*mv+1) false)
    rword r₂word cap (List.replicate k false) (List.replicate mv false) rfl
    (by simp only [List.length_replicate]; dsimp only [mv,d₀,b,M,A]; omega)
    (by simp only [List.length_replicate]; rfl) (by simp only [List.length_replicate]; rfl) hc lit pol s slot
  exact congrArg (wirePair qword) hG

/-- The curve question of the second compression: the field modulus, the outer random tape, and
the coefficients of the degree-11 curve through the twelve points of
`sourceRecompressedGeometryProgram`. -/
noncomputable def sourceRecompressedCurveProgram (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (bits : List Bool) : List Bool :=
  let config := sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePairPrefix bits)
  let qword := wirePairPrefix config
  let mword := wirePairPrefix (wirePairSuffix config)
  let sample := wirePairSuffix (sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ bits)
  let tCode := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample))))
  let nodes := primeCurveNodeProgram 11 (wirePair qword tCode)
  let table := (List.ofFn (fun slot : Fin 12 =>
    wirePairSuffix (sourceRecompressedGeometryProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot bits))).flatten
  wirePair qword (wirePair (wirePairPrefix sample)
    (primeCurveCoefficientsProgram 12 (wirePair qword (wirePair mword (wirePair nodes table)))))

open UniqueGames.DKKMS in
theorem frontierRecompressedCurve_eq_program (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source tape : List Bool) :
    frontierRecompressedCurve C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source tape =
      sourceRecompressedCurveProgram C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source tape) := by
  simp only [frontierRecompressedCurve, frontierSampleCurve, sourceRecompressedCurveProgram, sourceRecompressedGeometryProgram,
    sourceRecompressedSamplerProgram, frontierRecompressedConfig_eq_source,
    frontierComposedAnswerWidth_eq_source C scale u z floor c₀ c₁ t, compressionGeometryProgram_reflect,
    frontierComposedGeometry_eq_program, frontierCurveNodes_eq_program, frontierCurveCoefficients_eq_program,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceRecompressedCurveProgram_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceRecompressedCurveProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits :=
  (frontierRecompressedCurve_computableInPolyTime C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).of_enc_eq fun x =>
      congrArg encBits (frontierRecompressedCurve_eq_program C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ x.1 x.2).symm

attribute [local irreducible] primeCurveNodeProgram primeCurveCoefficientsProgram

attribute [local irreducible] sourceRecompressedCurveProgram

theorem sourceRecompressedCurveProgram_correct (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source tape qword : List Bool)
    [Fact qword.length.Prime] {m r r₂ : ℕ} {Stmt : Type*}
    (V : CircuitVerifier (ZMod qword.length) Stmt m 5 r₂)
    (rho : BlockProjection (ZMod qword.length) m 6) (circuit : RandTape r → Stmt)
    (s : ComposedSample (ZMod qword.length) m r r₂ 6 5)
    (hq : wirePairPrefix (sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source)=qword)
    (hm : (wirePairPrefix (wirePairSuffix (sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source))).length=m)
    (hsample : sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source tape)=
      wirePair qword (primeComposedSampleBits s))
    (hgeometry : ∀ slot : Fin 12,
      sourceRecompressedGeometryProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot (wirePair source tape)=
        wirePair qword (primeVectorBits (composedCurvePoints V rho circuit s slot))) :
    sourceRecompressedCurveProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source tape)=
      wirePair qword (primeCurveQuestionBits (s.outer,curveCoeffs 11 (composedCurve V rho circuit s))) := by
  let mword := wirePairPrefix (wirePairSuffix (sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source))
  have htable : (List.ofFn (fun slot : Fin 12 =>
      wirePairSuffix (sourceRecompressedGeometryProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot
        (wirePair source tape)))).flatten =
      (List.ofFn (fun slot => primeVectorBits (composedCurvePoints V rho circuit s slot))).flatten := by
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext slot
    rw [hgeometry slot,wirePairSuffix_wirePair]
  change _ = wirePair qword (wirePair (List.ofFn s.outer)
    (List.ofFn (fun j : Fin m => primeVectorBits (curveCoeffs 11 (composedCurve V rho circuit s) j))).flatten)
  simp only [sourceRecompressedCurveProgram,wirePairPrefix_wirePair]
  rw [hq,hsample]
  simp only [primeComposedSampleBits_eq_wirePair, wirePairSuffix_wirePair,wirePairPrefix_wirePair]
  have hnodes := primeCurveNodeProgram_eq 11 qword rfl s.t₁
  rw [hnodes, htable]
  exact
    congrArg (fun rows => wirePair qword (wirePair (List.ofFn s.outer) rows))
      (primeCurveCoefficientsProgram_composed V rho circuit s qword mword rfl hm)

end PCP.HarshaSudan.BinaryPolynomial
