import PCP.HarshaSudan.Encoded.Composition.FrontierSourceSampler
import PCP.HarshaSudan.Encoded.Composition.FrontierGeometry
import PCP.HarshaSudan.Encoded.Composition.FrontierInterpolation

namespace PCP.HarshaSudan.BinaryPolynomial

open UniqueGames.DKKMS

/-- Encode the outer tape and interpolation coefficients from a composed sample. -/
def frontierSampleCurve (p z floor t width : ℕ) (config sample : List Bool) : List Bool :=
  let q := wirePairPrefix config
  let m := wirePairPrefix (wirePairSuffix config)
  let M := max floor (Nat.clog 2 (width + 2))
  let b := Nat.clog 2 M
  let k := List.replicate (2 ^ (b + 1)) false
  let mv := List.replicate ((z + 6) * (M / b) + 1) false
  let tcode := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample))))
  let table := (List.ofFn fun slot : Fin (5 + p + 1) => frontierComposedGeometry p t slot config k mv sample).flatten
  wirePair q (wirePair (wirePairPrefix sample) (frontierCurveCoefficients (5 + p + 1) q m (frontierCurveNodes (5 + p) q tcode) table))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSampleCurve_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (p z floor t : ℕ) {width : α → ℕ} {config sample : α → List Bool}
    (a : ComputableInPolyTime width enc encUnary) (hc : ComputableInPolyTime config enc encBits)
    (hs : ComputableInPolyTime sample enc encBits) :
    ComputableInPolyTime (fun x => frontierSampleCurve p z floor t (width x) (config x) (sample x)) enc encBits := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have q := head.comp hc
  have m := head.comp (tail.comp hc)
  have k := (bitsReplicate false).comp ((compressionCubeGridWidth_computableInPolyTime floor).comp a)
  have mv := (bitsReplicate false).comp
    (unary_add' ((compressionAddressDimension_computableInPolyTime floor z).comp a) (const 1))
  have tcode := tail.comp (tail.comp (tail.comp (tail.comp (tail.comp hs))))
  have nodes := (frontierCurveNodes_computableInPolyTime (5 + p)).comp (q.prod tcode)
  have table := bitsFlatten (mapConst (List.finRange (5 + p + 1)) fun i _ =>
    frontierComposedGeometry_computableInPolyTime p t i hc k mv hs)
  have coeff := frontierCurveCoefficients_computableInPolyTime (5 + p + 1) q m nodes table
  have h := wirePair_computableInPolyTime.comp
    (q.prod (wirePair_computableInPolyTime.comp ((head.comp hs).prod coeff)))
  exact h.of_enc_eq fun _ => by
    simp only [frontierSampleCurve, Function.comp_def, List.finRange, List.map_ofFn]

noncomputable def frontierComposedCurve (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (source tape : List Bool) : List Bool :=
  let config := frontierComposedConfig C scale u z floor c₀ c₁ t ρ source
  frontierSampleCurve 3 z floor t (frontierHSPaddedAnswerWidth C scale u source)
    config (frontierComposedSampler 3 5 (t + 1) config tape)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierComposedCurve_computableInPolyTime (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierComposedCurve C scale u z floor c₀ c₁ t ρ x.1 x.2) (encPair encBits encBits) encBits := by
  have source := fst encBits encBits
  have cfg := (frontierComposedConfig_computableInPolyTime C scale u z floor c₀ c₁ t ρ).comp source
  have sample := (frontierComposedSampler_computableInPolyTime 3 5 (t + 1)).comp (cfg.prod (snd encBits encBits))
  have width := (frontierHSPaddedAnswerWidth_computableInPolyTime C scale u).comp source
  exact (frontierSampleCurve_computableInPolyTime 3 z floor t width cfg sample).of_enc_eq fun _ => by
    simp only [frontierComposedCurve, Function.comp_def]

def frontierTagCurve (curve : List Bool) : List Bool :=
  wirePair (wirePairPrefix curve) (wirePair [false, false] (wirePairSuffix curve))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierTagCurve_computableInPolyTime :
    ComputableInPolyTime frontierTagCurve encBits encBits := by
  have pack := wirePair_computableInPolyTime
  exact (pack.comp (wirePairPrefix_computableInPolyTime.prod
    (pack.comp ((const [false, false]).prod wirePairSuffix_computableInPolyTime)))).of_enc_eq
      fun _ => by simp only [frontierTagCurve, Function.comp_def]

end PCP.HarshaSudan.BinaryPolynomial
