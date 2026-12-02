import PCP.HarshaSudan.Encoded.Recompression.FrontierSampler
import PCP.HarshaSudan.Encoded.Recompression.FrontierCurve
import PCP.HarshaSudan.Encoded.Composition.FrontierQuestions

namespace PCP.HarshaSudan.BinaryPolynomial

open UniqueGames.DKKMS

/-- Pair the selected anchor with its outer verifier question. -/
noncomputable def frontierRecompressedAnchorWith
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (slot : Fin 6)
    (key : List Bool → List Bool → List Bool) (source tape : List Bool) : List Bool :=
  let config := frontierRecompressedConfig C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  frontierSampleAnchorQuestion slot.val key source config (frontierComposedSampler 6 5 (t₂ + 1) config tape)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierRecompressedAnchorWith_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (slot : Fin 6)
    {key : List Bool → List Bool → List Bool}
    (hkey : ComputableInPolyTime (fun x : List Bool × List Bool => key x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierRecompressedAnchorWith C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot key x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hsource := fst encBits encBits
  have hc := (frontierRecompressedConfig_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).comp hsource
  have sample := (frontierComposedSampler_computableInPolyTime 6 5 (t₂ + 1)).comp
    (hc.prod (snd encBits encBits))
  exact (frontierSampleAnchorQuestion_computableInPolyTime slot.val hkey hsource hc sample).of_enc_eq fun _ => by
    simp only [frontierRecompressedAnchorWith, Function.comp_def]

/-- Form a point or plane question from the second compression's decoded sample. -/
noncomputable def frontierRecompressedPlaneQuestion (point : Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (source tape : List Bool) : List Bool :=
  let config := frontierRecompressedConfig C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  let sample := frontierComposedSampler 6 5 (t₂ + 1) config tape
  frontierSamplePlaneQuestion point config sample

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRecompressedPlaneQuestion_computableInPolyTime (point : Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierRecompressedPlaneQuestion point C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ x.1 x.2) (encPair encBits encBits) encBits := by
  have cfg := (frontierRecompressedConfig_computableInPolyTime C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).comp (fst encBits encBits)
  have sample := (frontierComposedSampler_computableInPolyTime 6 5 (t₂ + 1)).comp
    (cfg.prod (snd encBits encBits))
  exact (frontierSamplePlaneQuestion_computableInPolyTime point cfg sample).of_enc_eq fun _ => by
    simp only [frontierRecompressedPlaneQuestion, Function.comp_def]


/-- The second compression with Frontier first-stage questions. -/
noncomputable def frontierSourceRecompressedQuestion (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (slot : Fin 9) (source tape : List Bool) : List Bool :=
  if h : slot.val < 6 then
    frontierRecompressedAnchorWith C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ ⟨slot.val, h⟩
      (frontierSourceComposedQuestion C scale u z floor c₀ c₁ t ρ ⟨slot.val, h⟩) source tape
  else if slot.val = 6 then
    frontierRecompressedPlaneQuestion true C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source tape
  else if slot.val = 7 then
    frontierRecompressedPlaneQuestion false C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source tape
  else frontierRecompressedCurveQuestion C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source tape

open Turing.MultiTapeTM in
theorem frontierSourceRecompressedQuestion_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (slot : Fin 9) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  by_cases hs : slot.val < 6
  · simpa only [frontierSourceRecompressedQuestion, dite_eq_left hs] using
      frontierRecompressedAnchorWith_computableInPolyTime C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ ⟨slot.val, hs⟩
        (frontierSourceComposedQuestion_computableInPolyTime C scale u z floor c₀ c₁ t ρ ⟨slot.val, hs⟩)
  simp only [frontierSourceRecompressedQuestion, dite_eq_right hs]
  fin_cases slot
  · exact False.elim (hs (by decide))
  · exact False.elim (hs (by decide))
  · exact False.elim (hs (by decide))
  · exact False.elim (hs (by decide))
  · exact False.elim (hs (by decide))
  · exact False.elim (hs (by decide))
  · exact frontierRecompressedPlaneQuestion_computableInPolyTime true C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  · exact frontierRecompressedPlaneQuestion_computableInPolyTime false C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  · exact frontierRecompressedCurveQuestion_computableInPolyTime C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂

end PCP.HarshaSudan.BinaryPolynomial
