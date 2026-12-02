import PCP.HarshaSudan.Encoded.BooleanRule.FieldCode
import PCP.HarshaSudan.Encoded.Graph.FrontierTheoremColor
import UniqueGames.DKKMS.WirePairReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Theorem colors of tagged local rules

In the de Bruijn coloring problem of Harsha–Sudan, *Small PCPs with low query complexity*
(Proposition 23), a theorem color is either a wildcard or a Boolean local rule: three tag bits
(`unary`, `selfTag`, `falseTag`) and an eight-entry truth table (`BooleanRuleTheoremColor`).
`encodedRuleTheoremCode` computes the 12-bit little-endian code `booleanRuleTheoremCode` of such a
rule (code zero is the wildcard), and `encodedRuleTheoremFieldWord` computes the coefficient word
`booleanRuleTheoremWord` that embeds the color in a binary field. Both are in `FP`, and the
`_reflect` lemmas show they agree with the mathematical encodings.
-/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS

/-- The 12-bit word of `booleanRuleTheoremCode` of a tagged local rule, on input `pair tags table`
with the three tag bits and the eight truth-table entries: the value of the bits, plus one so that
zero stays free for the wildcard (`encodedRuleTheoremCode_reflect`). -/
def encodedRuleTheoremCode : List Bool → List Bool :=
  frontierRuleTheoremCode

/-- On the tag bits and the truth table listed in the order of `boolFunIndex 3`,
`encodedRuleTheoremCode` outputs the 12-bit little-endian word of `booleanRuleTheoremCode`. -/
theorem encodedRuleTheoremCode_reflect (unary selfTag falseTag : Bool)
    (table : (Fin 3 → Bool) → Bool) :
    encodedRuleTheoremCode
      (wirePair (List.ofFn ![unary, selfTag, falseTag])
        (List.ofFn (fun i : Fin 8 => table ((boolFunIndex 3).symm i)))) =
      Cslib.BitString.lowBits 12
        (booleanRuleTheoremCode (some (unary, selfTag, falseTag, table))) := by
  change frontierRuleTheoremCode
    (UniqueGames.DKKMS.wirePair [unary, selfTag, falseTag]
      (List.ofFn (fun i : Fin 8 => table ((boolFunIndex 3).symm i)))) = _
  exact frontierRuleTheoremCode_eq_booleanRuleTheoremCode unary selfTag falseTag table

open UniqueGames.DKKMS in
/-- The coefficient word of a tagged local rule's theorem color in a field of `2 ^ lower.length`
elements, on input `pair lower (pair tags table)`. -/
def encodedRuleTheoremFieldWord (z : List Bool) : List Bool :=
  encodedColorFieldWord
    (wirePair (wirePairPrefix z) (encodedRuleTheoremCode (wirePairSuffix z)))

theorem encodedRuleTheoremFieldWord_pair (lower rule : List Bool) :
    encodedRuleTheoremFieldWord (wirePair lower rule) =
      encodedColorFieldWord (UniqueGames.DKKMS.wirePair lower (encodedRuleTheoremCode rule)) := by
  simp only [encodedRuleTheoremFieldWord, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem encodedRuleTheoremFieldWord_computableInPolyTime :
    ComputableInPolyTime encodedRuleTheoremFieldWord encBits encBits :=
  encodedColorFieldWord_computableInPolyTime.comp
    (wirePair_computableInPolyTime.comp (wirePairPrefix_computableInPolyTime.prod
      (frontierRuleTheoremCode_computableInPolyTime.comp wirePairSuffix_computableInPolyTime)))

/-- `encodedRuleTheoremFieldWord` outputs `booleanRuleTheoremWord` of the tagged rule, when the
width `lower.length` is at least 12. -/
theorem encodedRuleTheoremFieldWord_reflect (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (unary selfTag falseTag : Bool) (table : (Fin 3 → Bool) → Bool) :
    encodedRuleTheoremFieldWord
      (wirePair lower (wirePair (List.ofFn ![unary, selfTag, falseTag])
        (List.ofFn (fun i : Fin 8 => table ((boolFunIndex 3).symm i))))) =
      List.ofFn (booleanRuleTheoremWord lower.length hcap
        (some (unary, selfTag, falseTag, table))) := by
  rw [encodedRuleTheoremFieldWord_pair, encodedRuleTheoremCode_reflect]
  exact encodedTheoremFieldWord lower he hcap _

end
end PCP.HarshaSudan
