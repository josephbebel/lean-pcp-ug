import PCP.HarshaSudan.Encoded.Composition.FrontierWidth
import PCP.HarshaSudan.Encoded.Cube.FrontierVerdict
import PCP.HarshaSudan.Encoded.Cube.FrontierDecision

namespace PCP.HarshaSudan.BinaryPolynomial

open UniqueGames.DKKMS

/-- The cube-circuit check of the second compression: it builds the parameter packet of the cube
circuit for the source circuit at the outer tape (six blocks, the answer width, field, grid size,
dimension, size cap and circuit code) and runs `frontierCubeVerdict` on the given point and
answers. -/
noncomputable def frontierRecompressedCubeWithCode (emit : List Bool → List Bool)
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ : ℕ) (ρ₂ : ℝ)
    (bits : List Bool) : List Bool :=
  let sourceTape := wirePairPrefix bits
  let rest := wirePairSuffix bits
  let a := frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ (wirePairPrefix sourceTape)
  let packet := frontierCubePacket 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ a
    (emit sourceTape) (wirePairPrefix rest)
  frontierCubeVerdict (wirePair packet (wirePairSuffix rest))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierRecompressedCubeWithCode_computableInPolyTime
    (emit : List Bool → List Bool)
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ : ℕ) (ρ₂ : ℝ)
    (hcode : ComputableInPolyTime emit encBits encBits) :
    ComputableInPolyTime
      (frontierRecompressedCubeWithCode emit C scale u z floor c₀ c₁ ρ
        z₂ floor₂ c₂₀ c₂₁ ρ₂) encBits encBits := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have pack := wirePair_computableInPolyTime
  have hwidth := (frontierComposedAnswerWidth_computableInPolyTime C scale u z floor c₀ c₁ ρ).comp
    (head.comp head)
  have hp := frontierCubePacket_computableInPolyTime 6 z₂ floor₂ c₂₀ c₂₁ ρ₂
    hwidth (hcode.comp head) (head.comp tail)
  have h := frontierCubeVerdict_computableInPolyTime.comp
    (pack.comp (hp.prod (tail.comp tail)))
  apply h.of_enc_eq
  intro a
  simp only [frontierRecompressedCubeWithCode, Function.comp_def]

/-- Check the five recompression answers against the native composed circuit's cube. -/
noncomputable def frontierNativeRecompressedCube (emit : List Bool → List Bool)
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ : ℕ) (ρ₂ : ℝ)
    (bits : List Bool) : List Bool :=
  let sourceTape := wirePairPrefix bits
  let rest := wirePairSuffix bits
  let width := frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ (wirePairPrefix sourceTape)
  let packet := frontierCubePacket 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ width
    (emit sourceTape) (wirePairPrefix rest)
  [frontierPrimeCubeDecision
    (wirePair (frontierCubeContext packet frontierNativeCubeLiteral) (wirePairSuffix rest))]

open Turing.MultiTapeTM ComputableInPolyTime in
theorem frontierNativeRecompressedCube_computableInPolyTime (emit : List Bool → List Bool)
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ : ℕ) (ρ₂ : ℝ)
    (hemit : ComputableInPolyTime emit encBits encBits) :
    ComputableInPolyTime (frontierNativeRecompressedCube emit C scale u z floor c₀ c₁
      ρ z₂ floor₂ c₂₀ c₂₁ ρ₂) encBits encBits := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have hw := (frontierComposedAnswerWidth_computableInPolyTime C scale u z floor c₀ c₁ ρ).comp
    (head.comp head)
  have hp := frontierCubePacket_computableInPolyTime 6 z₂ floor₂ c₂₀ c₂₁ ρ₂
    hw (hemit.comp head) (head.comp tail)
  have hcontext := (frontierCubeContext_withReader_computableInPolyTime
    frontierNativeCubeLiteral_computableInPolyTime).comp hp
  have h := frontierPrimeCubeDecision_computableInPolyTime.comp
    (wirePair_computableInPolyTime.comp (hcontext.prod (tail.comp tail)))
  apply (ComputableInPolyTime.ite' h (const (encOut := encBits) [true]) (const [false])).of_enc_eq
  intro bits
  simp only [frontierNativeRecompressedCube, Function.comp_def]
  split <;> simp_all

end PCP.HarshaSudan.BinaryPolynomial
