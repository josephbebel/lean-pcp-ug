import PCP.DHK.Machine.Splice.Packed
import UniqueGames.DKKMS.WirePairReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

/-! Frontier polynomial-time certificates for the packed outer decoder call. -/

namespace PCP.DHK.Encoding

open UniqueGames.DKKMS Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Validate all four framing prefixes before retaining the first three component words. -/
theorem packedModularOuterCallInput_computableInPolyTime :
    ComputableInPolyTime packedModularOuterCallInput encBits encBits := by
  have h₀ := id' (encIn := encBits)
  have h₁ := wirePairSuffix_computableInPolyTime
  have h₂ := wirePairSuffix_computableInPolyTime.comp h₁
  have h₃ := wirePairSuffix_computableInPolyTime.comp h₂
  let valid := fun {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits) =>
    optionIsSome (decodeWirePair_computableInPolyTime.comp hf)
  have hvalid := bool_and' (valid h₀) (bool_and' (valid h₁) (bool_and' (valid h₂) (valid h₃)))
  have hword₀ := wirePairPrefix_computableInPolyTime
  have hword₁ := wirePairPrefix_computableInPolyTime.comp h₁
  have hword₂ := wirePairPrefix_computableInPolyTime.comp h₂
  have hpacked := wirePair_computableInPolyTime.comp
    (hword₀.prod (wirePair_computableInPolyTime.comp (hword₁.prod hword₂)))
  apply (ite' hvalid hpacked (const [])).of_enc_eq
  intro bits
  unfold packedModularOuterCallInput decodeModularGenerateInput
  simp only [encBits_apply, Function.comp_apply]
  cases hfirst : decodeWirePair? bits with
  | none => simp
  | some first =>
    obtain ⟨statement, tail₁⟩ := first
    have hbits := eq_wirePair_of_decodeWirePair hfirst
    cases hsecond : decodeWirePair? tail₁ with
    | none => simp [hbits, hsecond]
    | some second =>
      obtain ⟨rand, tail₂⟩ := second
      have htail₁ := eq_wirePair_of_decodeWirePair hsecond
      cases hthird : decodeWirePair? tail₂ with
      | none => simp [hbits, htail₁, hthird]
      | some third =>
        obtain ⟨index, tail₃⟩ := third
        have htail₂ := eq_wirePair_of_decodeWirePair hthird
        cases hfourth : decodeWirePair? tail₃ with
        | none => simp [hbits, htail₁, htail₂, hfourth]
        | some fourth =>
          obtain ⟨innerRand, innerIndex⟩ := fourth
          simp [hbits, htail₁, htail₂, hfourth, encodeDecoderGenerateInput]

theorem packedModularOuterStage_computableInPolyTime
    {outerPacked : List Bool → List Bool} (houter : ComputableInPolyTime outerPacked encBits encBits) :
    ComputableInPolyTime (packedModularOuterStage outerPacked) encBits encBits :=
  wirePair_computableInPolyTime.comp
    ((houter.comp packedModularOuterCallInput_computableInPolyTime).prod id')

end PCP.DHK.Encoding
