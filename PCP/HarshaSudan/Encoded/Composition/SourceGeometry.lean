import PCP.HarshaSudan.Encoded.Composition.Geometry
import PCP.HarshaSudan.Encoded.Composition.Source

/-!
# The interpolation points computed from the source

`sourceComposedGeometryProgram` computes, from the source and the composed random tape, each of the
nine points through which the first composed verifier's curve passes: the five cube query points,
the three block points and the low-degree-test point. It is in `FP`, and
`exists_sourceComposedGeometryProgram` chooses one `floor` for which, for every source and tape, the
field, grid and circuit capacities hold and each output is the code of `composedCurvePoints` at the
sampled point. The curve's coefficients are computed from these points in
`PCP.HarshaSudan.Encoded.Composition.SourceCurve`.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS AroraSudan AroraSafra

/-- Interpolation point `slot` of the composed curve on `wirePair source tape`, paired with the field
ruler; the point is computed by `primeComposedGeometryProgram` from the sampler configuration, the
cube geometry and the decoded sample. -/
noncomputable def sourceComposedGeometryProgram (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (slot : Fin 9) (bits : List Bool) : List Bool :=
  let source := wirePairPrefix bits
  let a := List.replicate (sourceHSAnswerWidthProgram C scale u true source).length false
  let geometry := compressionGeometryProgram floor z a
  let kword := List.replicate (wirePairSuffix (wirePairPrefix (wirePairSuffix geometry))).length false
  let mvword := List.replicate ((wirePairPrefix (wirePairPrefix (wirePairSuffix geometry))).length+1) false
  let config := sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source
  let sample := wirePairSuffix (sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ bits)
  wirePair (wirePairPrefix config) (primeComposedGeometryProgram 3 t slot
    (wirePair config (wirePair kword (wirePair mvword sample))))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem sourceComposedGeometryProgram_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (slot : Fin 9) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceComposedGeometryProgram C scale u z floor c₀ c₁ t ρ slot (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hsource := fst encBits encBits
  have ha := (sourceHSPaddedAnswerWidth_computableInPolyTime C scale u).comp hsource
  have hk := (bitsReplicate false).comp ((compressionCubeGridWidth_computableInPolyTime floor).comp ha)
  have hv := (bitsReplicate false).comp (unary_add'
    ((compressionGeometryAddressWidth_computableInPolyTime floor z).comp ha) (const 1))
  have hc := (sourceComposedConfigProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ).comp hsource
  have hs := wirePairSuffix_computableInPolyTime.comp
    (sourceComposedSamplerProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ)
  have hg := primeComposedGeometryProgram_computableInPolyTime 3 t slot hc hk hv hs
  have h := wirePair_computableInPolyTime.comp
    ((wirePairPrefix_computableInPolyTime.comp hc).prod hg)
  simpa only [sourceComposedGeometryProgram, compressionGeometryProgram_reflect,
    List.length_replicate, wirePairPrefix_wirePair, wirePairSuffix_wirePair, Function.comp_def] using h

attribute [local irreducible] sourceHSAnswerWidthProgram compressionGeometryProgram
  compressionCubeFieldProgram sourceComposedConfigProgram sourceComposedSamplerProgram
  primeComposedGeometryProgram sourceComposedCapProgram compressionPointCapProgram


attribute [local irreducible] sourceComposedGeometryProgram

open Turing.MultiTapeTM in
/-- For fixed parameters with `0 < ρ ≤ 1` and `1/2^t ≤ ρ²/2` there is one `floor ≥ 4` such that,
for every source, the field, grid and side conditions hold, the sampler outputs the code of
`primeComposedSampler`, and on every tape each geometry program outputs the code of the
corresponding point `composedCurvePoints`, for every cube circuit. -/
theorem exists_sourceComposedGeometryProgram (C scale u z c₀ c₁ t : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ht : (1 : ℝ)/2^t ≤ ρ^2/2) :
    ∃ floor : ℕ, 4 ≤ floor ∧
      (∀ slot, ComputableInPolyTime
        (fun x : List Bool × List Bool => sourceComposedGeometryProgram C scale u z floor c₀ c₁ t ρ
          slot (wirePair x.1 x.2)) (Turing.MultiTapeTM.encPair encBits encBits) encBits) ∧
      ComputableInPolyTime
        (fun x : List Bool × List Bool => sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ
          (wirePair x.1 x.2)) (Turing.MultiTapeTM.encPair encBits encBits) encBits ∧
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
          ∃ (hcap : k ≤ qword.length) (hH : (primeCubeGrid qword.length k hcap).Nonempty) (hp : 3 < k),
            SideConditions (ZMod qword.length) 3 5 m d c₀ c₁ E t ρ ∧
            width ≤ k^d₀ ∧ tseitinBound (3*width) ((width+2)^z) ≤ k^d₀ ∧
            mv*(k-1) < qword.length ∧
            count ≤ (sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source).length ∧
            (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length =
              Nat.clog 2 count+(t+1) ∧
            ∃ hnodes : 5+3 < qword.length,
              (∀ R : RandTape (Nat.clog 2 count+(t+1)),
                sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ (wirePair source (List.ofFn R)) =
                  wirePair qword (primeComposedSampleBits
                    (primeComposedSampler qword.length m rr r₂ 3 5 (t+1) hnodes R))) ∧
              ∀ (R : RandTape (Nat.clog 2 count+(t+1)))
                (lit : Fin 3 → Cube.Addr (primeCubeGrid qword.length k hcap) mv →
                  Cube.Addr (primeCubeGrid qword.length k hcap) mv)
                (pol : Fin 3 → Cube.Addr (primeCubeGrid qword.length k hcap) mv → ZMod qword.length)
                (slot : Fin 9),
                let tag : Fin 3 → primeCubeGrid qword.length k hcap := fun j =>
                  primeCubeGridEquiv qword.length k hcap ⟨j.val,j.isLt.trans hp⟩
                let s := primeComposedSampler qword.length m rr r₂ 3 5 (t+1) hnodes R
                sourceComposedGeometryProgram C scale u z floor c₀ c₁ t ρ slot (wirePair source (List.ofFn R)) =
                  wirePair qword (primeVectorBits (composedCurvePoints
                    (tapeCircuitVerifier (m := m) (h := N*((primeCubeGrid qword.length k hcap).card-1))
                      (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t))
                    (cubeBlockProjection tag)
                    (fun _ : RandTape rr => cubeCircuit (primeCubeGrid qword.length k hcap) hH mv lit pol) s slot)) := by
  obtain ⟨floor,hfloor,hsampler,hruler,hsource⟩ := exists_sourceComposedSamplerProgram C scale u z c₀ c₁ t hρ hρ1 ht
  refine ⟨floor,hfloor,sourceComposedGeometryProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ,
    hsampler,hruler,fun source => ?_⟩
  obtain ⟨hq,hsc,hk4,haa,hgrid,hfield,hseed,hcount,hrandom,hnodes,hsample⟩ := hsource source
  let width := (sourceHSAnswerWidthProgram C scale u true source).length
  let a := List.replicate width false
  let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ a
  let : Fact qword.length.Prime := ⟨hq⟩
  let M := max floor (Nat.clog 2 (width+2))
  let b := Nat.clog 2 M
  let d₀ := (z+6)*(M/b)
  let mv := d₀+1
  let N := 4*mv
  let m := 4*mv+4*mv+1
  let k := 2^(b+1)
  let cap := sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source
  change 4 ≤ k at hk4
  have hp : 3 < k := by omega
  have hH : (primeCubeGrid qword.length k hfield).Nonempty :=
    ⟨primeCubeGridEquiv qword.length k hfield ⟨0,by omega⟩,
      (primeCubeGridEquiv qword.length k hfield ⟨0,by omega⟩).property⟩
  have hNm : N ≤ m := by dsimp only [N,m]; omega
  have hfieldCard : qword.length^m ≤
      primeComposedSampleCount qword.length m (sourceHSOuterRandomRuler C scale u source).length
        (Nat.clog 2 (qword.length^N)+t) 3 5 :=
    (le_max_right _ _).trans (primeComposedPower_le_count _ _ _ _ _ _ hnodes)
  have hNc : qword.length^N ≤ cap.length :=
    (Nat.pow_le_pow_right (by have := (Fact.out : qword.length.Prime).two_le; omega) hNm).trans
      (hfieldCard.trans hcount)
  refine ⟨hq,hfield,hH,hp,hsc,?_,?_,hseed,hcount,hrandom,hnodes,hsample,fun R lit pol slot => ?_⟩
  · simpa only [Nat.add_sub_cancel] using haa
  · simpa only [Nat.add_sub_cancel] using hgrid
  · simp only [sourceComposedGeometryProgram, wirePairPrefix_wirePair]
    rw [hsample R]
    simp only [wirePairSuffix_wirePair]
    simp only [sourceComposedConfigProgram, compressionGeometryProgram_reflect,
      wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
    let rword := sourceHSOuterRandomRuler C scale u source
    let r₂word := primeSamplerRandomnessProgram t
      (wirePair qword (wirePair (List.replicate N false) (compressionPointCapProgram 3 z floor c₀ c₁ ρ a)))
    have hG := primeComposedGeometryProgram_eq hfield hH hp t qword (List.replicate (8*mv+1) false)
      rword r₂word cap (List.replicate k false) (List.replicate mv false) rfl
      (by simp only [List.length_replicate]; dsimp only [mv,d₀,b,M,width]; omega)
      (by simp only [List.length_replicate]; rfl)
      (by simp only [List.length_replicate]; rfl) hNc lit pol
      (primeComposedSampler qword.length m rword.length (Nat.clog 2 (qword.length^N)+t) 3 5 (t+1) hnodes R) slot
    exact congrArg (wirePair qword) hG

end PCP.HarshaSudan.BinaryPolynomial
