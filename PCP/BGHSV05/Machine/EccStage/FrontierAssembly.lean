import PCP.BGHSV05.EccStar.FrontierAdapter
import PCP.BGHSV05.Machine.EccStage.FrontierCompare
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp

/-! CSLib Frontier assembly for the ECC extraction pass. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM UniqueGames.DKKMS

/-- Each generator pass sees the original input. The request's cost is the sum of
the three passes, and the word contains the same layer and program terminators. -/
theorem computableInO_eccStarRequest_of_segments
    {D : Codes.Spielman.StrongRecursiveData}
    {Tp Sp : List Bool → ℕ}
    (hprogram : ComputableInO (eccStarProgramSegment D) encBits encBits Tp Sp) :
    ∃ d : ℕ, ComputableInO (eccStarRequest D) encBits encBits
      (fun bits => Tp bits + (bits.length + 1) * (bits.length.log2 + 1) ^ d + bits.length)
      (fun bits => Sp bits + (bits.length + 1) * (bits.length.log2 + 1) ^ d + bits.length) := by
  obtain ⟨d, hadapter⟩ := computableInO_eccStarAdapterSegment D
  have hprefix := hprogram.append (encOut := encBits) hadapter
    (g := fun bits => eccStarProgramSegment D bits ++ eccStarAdapterSegment D bits) (fun _ => rfl)
  exact ⟨d, hprefix.append (computableInO_eccStarTailSegment D) fun bits =>
    congrArg encBits (eccStarRequest_eq_segments D bits)⟩

/-- The live-node request generator followed by the layered evaluator computes the padded
Spielman encoder. The evaluator is charged at the actual request word. -/
theorem computableInO_eccStarEncodeList_of_layered
    {D : Codes.Spielman.StrongRecursiveData}
    {generateTime generateSpace evalTime evalSpace : List Bool → ℕ}
    (hgenerate : ComputableInO (eccStarRequest D) encBits encBits generateTime generateSpace)
    (heval : ComputableInO layeredEvalList encBits encBits evalTime evalSpace) :
    ComputableInO (eccStarEncodeList D) encBits encBits
      (fun bits => generateTime bits + evalTime (eccStarRequest D bits))
      (fun bits => generateSpace bits + evalSpace (eccStarRequest D bits)) := by
  refine (heval.comp' hgenerate).of_enc_eq fun bits => ?_
  rw [layeredEvalList_eccStarRequest]

/-- The linear request and comparison passes add only linear overhead to the encoder.
The comparison takes a pair in Frontier's encoding and returns the original extraction
result, including on malformed inputs. -/
theorem computableInO_eccExtract_of_encoder {T S : List Bool → ℕ}
    (hencode : ComputableInO (eccStarEncodeList bghsv2EccData) encBits encBits T S) :
    ComputableInO bghsv2EccExtractExplicit encBits encBits
      (fun bits => bits.length + T (bghsv2EccRequestWord bits) + bits.length)
      (fun bits => bits.length + S (bghsv2EccRequestWord bits) + bits.length) := by
  have hcopy : ComputableInO (fun bits : List Bool => bits) encBits encBits
      List.length List.length := by
    simpa [encBits] using (ComputableInDegree.id' (enc := encBits)).inO_one
  have hpair := (hencode.comp' computableInO_bghsv2EccRequestWord).prod hcopy
  refine (computableInO_bghsv2EccCompare.comp_linear hpair).of_enc_eq fun bits => ?_
  rw [bghsv2EccExtractExplicit_factor]
  rfl

end PCP.BGHSV05
