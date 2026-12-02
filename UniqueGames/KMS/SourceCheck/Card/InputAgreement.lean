import UniqueGames.KMS.SourceCheck.Materialization
import UniqueGames.KMS.SourceCheck.Card.Universal

/-!
# UniqueGames.KMS: self-delimiting input boundary for source-card validation

The source-card machine consumes the binary encoding of the tagged row tape, while the
paper-facing thinness input carries dimensions and the source word in a self-delimiting form.
This leaf composes those two representation boundaries and exposes the exact loaded universal
configuration and acceptance result.  The materialized row tape remains explicit; no source
promise is passed as an assumption.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding

noncomputable section

theorem rawSourceRowBinaryUniversalRun_materializedInput_config {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    universalTableRun rawSourceRowBinaryUniversalTable
        (3 * (rawSourceRowsTapeWord bits).length)
        (UniversalTableConfig.load rawSourceRowBinaryUniversalTable
          ((rawSourceRowsBinaryMaterializeInput (rawSourceThinInputWord bits)).getD []) []) =
      rawSourceRowBinaryUniversalConfig
        { tape := rawSourceRowBinaryTape (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits))
          head := 3 * (rawSourceRowsTapeWord bits).length
          state := .first (rawSourceRowFold .start (rawSourceRowsTapeWord bits)) } := by
  rw [rawSourceRowsBinaryMaterializeInput_rawSourceThinInputWord]
  simp only [Option.getD_some]
  exact rawSourceRowBinaryUniversalRun_sourceWord_config bits

theorem rawSourceRowBinaryUniversalMachine_materializedInput_accept_iff
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) :
    universalMachine
        (universalEncodeProgram
          (universalTableProgram rawSourceRowBinaryUniversalTable) ++
          universalEncodeWord
            ((rawSourceRowsBinaryMaterializeInput (rawSourceThinInputWord bits)).getD []))
        (3 * (rawSourceRowsTapeWord bits).length) 0 (fun i => Fin.elim0 i) ↔
      ExecutableSourceEncoding.Raw.sourceCardValid? bits = true := by
  rw [rawSourceRowsBinaryMaterializeInput_rawSourceThinInputWord]
  simp only [Option.getD_some]
  exact rawSourceRowBinaryUniversalMachine_accept_iff bits

end
end ComputationalEncoding
end UniqueGames.KMS
