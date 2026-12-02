import PCP.HarshaSudan.Encoded.FrontierARows
import UniqueGames.DKKMS.WirePairReader

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

/-- The tagged outer question and normalized table, paired with its folding bit. -/
def frontierComposedAQuery {p : ℕ} (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (question : Fin p → List Bool → List Bool)
    (i : Fin p) (bits : List Bool) : List Bool :=
  let source := wirePairPrefix bits
  let tape := wirePairSuffix bits
  let r := (ruler source).length
  let folded := frontierFoldARow (frontierComposedARow i.val tape r (width source))
  wirePair (wirePair (List.replicate i.val false)
    (wirePair (question i (wirePair source (tape.take r))) folded.1)) [folded.2]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierComposedAQuery_computableInPolyTime {p : ℕ} {width : List Bool → ℕ}
    {ruler : List Bool → List Bool} {question : Fin p → List Bool → List Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hr : ComputableInPolyTime ruler encBits encBits)
    (hq : ∀ i, ComputableInPolyTime (question i) encBits encBits) (i : Fin p) :
    ComputableInPolyTime (frontierComposedAQuery width ruler question i) encBits encBits := by
  have hsource := wirePairPrefix_computableInPolyTime
  have htape := wirePairSuffix_computableInPolyTime
  have houter := length_bits.comp (hr.comp hsource)
  have hanswer := hw.comp hsource
  have hfold := frontierFoldARow_computableInPolyTime.comp
    ((frontierComposedARow_computableInPolyTime i.val).comp (htape.prod (houter.prod hanswer)))
  have hpack := wirePair_computableInPolyTime
  have hquestion := (hq i).comp (hpack.comp (hsource.prod (bitsTakeWithInput htape houter)))
  have hkey := hpack.comp ((const (List.replicate i.val false)).prod
    (hpack.comp (hquestion.prod hfold.fst')))
  have hflag : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by
    exact (ComputableInPolyTime.id' (encIn := encBool)).of_enc_eq (fun _ => rfl)
  apply (hpack.comp (hkey.prod (hflag.comp hfold.snd'))).of_enc_eq
  intro bits
  simp only [frontierComposedAQuery, Function.comp_def]

end PCP.HarshaSudan
