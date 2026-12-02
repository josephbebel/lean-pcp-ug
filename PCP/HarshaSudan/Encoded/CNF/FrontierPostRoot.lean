import PCP.HarshaSudan.Encoded.CNF.FrontierCube
import UniqueGames.DKKMS.WirePair

/-! Rule ports for the layers following the root check. -/

namespace PCP.HarshaSudan

/-- Emit the post-root tags and the constant accepting truth table. -/
def frontierSourcePostRootRulePorts (C scale : ℕ) (source : List Bool) (i : ℕ)
    (word : List Bool) : List Bool :=
  let final := decide (i = 5 * frontierSourceCubeDimension C scale source - 1)
  UniqueGames.DKKMS.wirePair
    [final, word.getD 0 false, if final then false else word.reverse.getD 0 false]
    (List.replicate 8 true)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourcePostRootRulePorts_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ × List Bool =>
      frontierSourcePostRootRulePorts C scale p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBits)) encBits := by
  let query := Turing.MultiTapeTM.encPair encUnary encBits
  have hk := (frontierSourceCubeDimension_computableInPolyTime C scale).comp (fst encBits query)
  have hq := snd encBits query
  have hf := unary_eq' hq.fst' (unary_sub' (unary_mul' (const 5) hk) (const 1))
  have hw := hq.snd'
  have hfirst := bitsGetDWithInput hw (const 0) false
  have hlast := bitsGetDWithInput (bitsReverse.comp hw) (const 0) false
  have htags := bitsCons hf (bitsCons hfirst
    (bitsCons (ComputableInPolyTime.ite hf (const false) hlast) (const [])))
  exact (UniqueGames.DKKMS.wirePair_computableInPolyTime.comp
    (htags.prod (const (List.replicate 8 true)))).of_enc_eq fun _ => rfl

end PCP.HarshaSudan
