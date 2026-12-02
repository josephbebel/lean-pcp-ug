import PCP.HarshaSudan.Encoded.PrimeField.FrontierAffine
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierQuestionKey
import PCP.HarshaSudan.Encoded.Composition.FrontierCurve
import PCP.HarshaSudan.Encoded.Composition.FrontierSourceSampler

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

/-- Form a point or plane question from the second compression's decoded sample. -/
noncomputable def frontierSamplePlaneQuestion (point : Bool)
    (config sample : List Bool) : List Bool :=
  let q := wirePairPrefix config
  let m := wirePairPrefix (wirePairSuffix config)
  let rest := wirePairSuffix (wirePairSuffix (wirePairSuffix sample))
  let plane := wirePairPrefix rest
  let value := if point then frontierPlanePoint q m plane (wirePairPrefix (wirePairSuffix rest)) else plane
  wirePair q (wirePair [!point] (wirePair (wirePairPrefix sample) value))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSamplePlaneQuestion_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (point : Bool) {config sample : α → List Bool}
    (cfg : ComputableInPolyTime config enc encBits)
    (sampleCode : ComputableInPolyTime sample enc encBits) :
    ComputableInPolyTime (fun x => frontierSamplePlaneQuestion point (config x) (sample x)) enc encBits := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have hq := head.comp cfg
  have hm := head.comp (tail.comp cfg)
  have rest := tail.comp (tail.comp (tail.comp sampleCode))
  have plane := head.comp rest
  have hv := frontierPlanePoint_computableInPolyTime hq hm plane (head.comp (tail.comp rest))
  have value := ComputableInPolyTime.ite' (const (encOut := encBool) point) hv plane
  have pack {f g : α → List Bool}
      (hf : ComputableInPolyTime f enc encBits)
      (hg : ComputableInPolyTime g enc encBits) :=
    wirePair_computableInPolyTime.comp (hf.prod hg)
  exact (pack hq (pack (const [!point]) (pack (head.comp sampleCode) value))).of_enc_eq fun _ => by
    simp only [frontierSamplePlaneQuestion, Function.comp_def]

namespace BinaryPolynomial

/-- Pair the selected anchor with its outer verifier question. -/
def frontierSampleAnchorQuestion (slot : ℕ) (key : List Bool → List Bool → List Bool)
    (source config sample : List Bool) : List Bool :=
  let qword := wirePairPrefix config
  let width := (wirePairPrefix (wirePairSuffix config)).length * Nat.clog 2 (max 2 qword.length)
  let anchors := wirePairPrefix (wirePairSuffix (wirePairSuffix sample))
  let anchor := (anchors.drop (slot * width)).take width
  wirePair qword (wirePair [] (wirePair (key source (wirePairPrefix sample)) anchor))


open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSampleAnchorQuestion_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (slot : ℕ) {key : List Bool → List Bool → List Bool} {source config sampleCode : α → List Bool}
    (hkey : ComputableInPolyTime (fun x : List Bool × List Bool => key x.1 x.2)
      (encPair encBits encBits) encBits)
    (hsource : ComputableInPolyTime source enc encBits) (hc : ComputableInPolyTime config enc encBits)
    (sample : ComputableInPolyTime sampleCode enc encBits) :
    ComputableInPolyTime (fun x => frontierSampleAnchorQuestion slot key (source x) (config x) (sampleCode x))
      enc encBits := by
  have tail := wirePairSuffix_computableInPolyTime
  have head := wirePairPrefix_computableInPolyTime
  have hq := head.comp hc
  have hm := head.comp (tail.comp hc)
  have hwidth := unary_mul' (length_bits.comp hm)
    (binary_clog_two.comp (unary_to_binary.comp (unary_max' (const 2) (length_bits.comp hq))))
  have hanchor := bitsTakeWithInput (bitsDropWithInput (head.comp (tail.comp (tail.comp sample)))
    (unary_mul' (const slot) hwidth)) hwidth
  have hquestion := hkey.comp (hsource.prod (head.comp sample))
  have pack {f g : α → List Bool}
      (hf : ComputableInPolyTime f enc encBits)
      (hg : ComputableInPolyTime g enc encBits) :=
    wirePair_computableInPolyTime.comp (hf.prod hg)
  exact (pack hq (pack (const []) (pack hquestion hanchor))).of_enc_eq fun _ => by
    simp only [frontierSampleAnchorQuestion, Function.comp_def]

noncomputable def frontierComposedPlaneQuestion (point : Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (source tape : List Bool) : List Bool :=
  let config := frontierComposedConfig C scale u z floor c₀ c₁ t ρ source
  frontierSamplePlaneQuestion point config (frontierComposedSampler 3 5 (t + 1) config tape)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierComposedPlaneQuestion_computableInPolyTime (point : Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierComposedPlaneQuestion point C scale u z floor c₀ c₁ t ρ x.1 x.2)
      (encPair encBits encBits) encBits := by
  have cfg := (frontierComposedConfig_computableInPolyTime C scale u z floor c₀ c₁ t ρ).comp (fst encBits encBits)
  have sample := (frontierComposedSampler_computableInPolyTime 3 5 (t + 1)).comp
    (cfg.prod (snd encBits encBits))
  exact (frontierSamplePlaneQuestion_computableInPolyTime point cfg sample).of_enc_eq fun _ => by
    simp only [frontierComposedPlaneQuestion, Function.comp_def]

/-- The first compression with Frontier outer question keys. -/
noncomputable def frontierSourceComposedQuestion (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (slot : Fin 6) (source tape : List Bool) : List Bool :=
  if h : slot.val < 3 then
    let config := frontierComposedConfig C scale u z floor c₀ c₁ t ρ source
    frontierSampleAnchorQuestion slot.val (frontierHSOuterQuestionKey C scale u ⟨slot.val, h⟩)
      source config (frontierComposedSampler 3 5 (t + 1) config tape)
  else if slot.val = 3 then frontierComposedPlaneQuestion true C scale u z floor c₀ c₁ t ρ source tape
  else if slot.val = 4 then frontierComposedPlaneQuestion false C scale u z floor c₀ c₁ t ρ source tape
  else frontierTagCurve (frontierComposedCurve C scale u z floor c₀ c₁ t ρ source tape)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceComposedQuestion_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (slot : Fin 6) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierSourceComposedQuestion C scale u z floor c₀ c₁ t ρ slot x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  by_cases hs : slot.val < 3
  · have hsource := fst encBits encBits
    have cfg := (frontierComposedConfig_computableInPolyTime C scale u z floor c₀ c₁ t ρ).comp hsource
    have sample := (frontierComposedSampler_computableInPolyTime 3 5 (t + 1)).comp (cfg.prod (snd encBits encBits))
    simpa only [frontierSourceComposedQuestion, dite_eq_left hs, Function.comp_def] using
      frontierSampleAnchorQuestion_computableInPolyTime slot.val
        (frontierHSOuterQuestionKey_computableInPolyTime C scale u ⟨slot.val, hs⟩) hsource cfg sample
  simp only [frontierSourceComposedQuestion, dite_eq_right hs]
  fin_cases slot
  · exact False.elim (hs (by decide))
  · exact False.elim (hs (by decide))
  · exact False.elim (hs (by decide))
  · exact frontierComposedPlaneQuestion_computableInPolyTime true C scale u z floor c₀ c₁ t ρ
  · exact frontierComposedPlaneQuestion_computableInPolyTime false C scale u z floor c₀ c₁ t ρ
  · exact frontierTagCurve_computableInPolyTime.comp
      (frontierComposedCurve_computableInPolyTime C scale u z floor c₀ c₁ t ρ)

end BinaryPolynomial
end PCP.HarshaSudan
