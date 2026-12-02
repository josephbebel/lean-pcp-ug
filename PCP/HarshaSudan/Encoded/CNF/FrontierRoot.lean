import PCP.HarshaSudan.Encoded.CNF.FrontierCube
import PCP.HarshaSudan.Encoded.CNF.FrontierAllocation
import UniqueGames.DKKMS.WirePair

/-! Root acceptance and rule-port serialization for Frontier source layouts. -/

namespace PCP.HarshaSudan

/-- Check the root value only at an occupied half of the evaluation tree. -/
def frontierRootAccept (C scale : ℕ) (source word : List Bool) (answer : Bool) : Bool :=
  let count := 2 ^ frontierSourceCubeDimension C scale source
  let address := Cslib.BitString.boundedBinaryValue count word
  if answer then true
  else !(decide (address = 0) && frontierTreeUsage source (count / 2) 0) &&
    !(decide (address = 1) && frontierTreeUsage source (count / 2) 1)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRootAccept_computableInPolyTime (C scale : ℕ) (answer : Bool) :
    ComputableInPolyTime (fun p : List Bool × List Bool => frontierRootAccept C scale p.1 p.2 answer)
      (Turing.MultiTapeTM.encPair encBits encBits) encBool := by
  let hs := fst encBits encBits
  have hn := (frontierSourceCubeCount_computableInPolyTime C scale).comp hs
  have haddr := bitsBoundedBinaryValueWithInput hn (snd encBits encBits)
  have hsize := unary_div' hn (const 2)
  have hused (i : ℕ) := frontierTreeUsage_computableInPolyTime.comp (hs.prod (hsize.prod (const i)))
  have hskip (i : ℕ) := bool_not.comp (bool_and' (unary_eq' haddr (const i)) (hused i))
  have h := bool_or.comp ((const answer).prod (bool_and' (hskip 0) (hskip 1)))
  exact h.of_enc_eq fun _ => by cases answer <;> simp [frontierRootAccept]

/-- Serialize the root acceptance table and the cube address tags. -/
def frontierSourceRootRulePorts (C scale : ℕ) (source word : List Bool) : List Bool :=
  let r0 := frontierRootAccept C scale source word false
  let r1 := frontierRootAccept C scale source word true
  UniqueGames.DKKMS.wirePair [false, word.getD 0 false, word.reverse.getD 0 false]
    [r0, r0, r0, r0, r1, r1, r1, r1]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceRootRulePorts_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool => frontierSourceRootRulePorts C scale p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hw := snd encBits encBits
  have hfirst := bitsGetDWithInput hw (const 0) false
  have hlast := bitsGetDWithInput (bitsReverse.comp hw) (const 0) false
  have htags := bitsCons (const false) (bitsCons hfirst (bitsCons hlast (const [])))
  have h0 := frontierRootAccept_computableInPolyTime C scale false
  have h1 := frontierRootAccept_computableInPolyTime C scale true
  have htail := bitsCons h1 (bitsCons h1 (bitsCons h1 (bitsCons h1 (const []))))
  have htable := bitsCons h0 (bitsCons h0 (bitsCons h0 (bitsCons h0 htail)))
  exact (UniqueGames.DKKMS.wirePair_computableInPolyTime.comp (htags.prod htable)).of_enc_eq fun _ => rfl

end PCP.HarshaSudan
