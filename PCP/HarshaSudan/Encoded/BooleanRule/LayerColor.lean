import PCP.HarshaSudan.Encoded.BooleanRule.ColorTable
import PCP.BenSassonSudan.DeBruijn.Embedding

/-! Boolean truth-table colors for layered de Bruijn rules. -/

namespace PCP.HarshaSudan

/-- Index the eight entries of an executable ternary Boolean rule. -/
def localRuleTable (R : Bool → Bool → Bool → Bool) :
    (Fin 3 → Bool) → Bool :=
  fun args => R (args 0) (args 1) (args 2)

/-- The theorem color encoding a ternary rule `R`, with self tag `selfTag` and with `falseTag`
marking the neighbor that is passed to `R` as its second argument. -/
def localRuleColor (selfTag falseTag : Bool)
    (R : Bool → Bool → Bool → Bool) : BooleanRuleTheoremColor :=
  some (false, selfTag, falseTag, localRuleTable R)

/-- The theorem color encoding a rule `R` that reads only the vertex's own value, with self tag
`selfTag`. -/
def unaryRuleColor (selfTag : Bool) (R : Bool → Bool) :
    BooleanRuleTheoremColor :=
  some (true, selfTag, false, fun args => R (args 0))

/-- The theorem color at layer `i` and word `u` that encodes a layered rule family `Rule`: the unary
color of `Rule i u · false false` on the last layer `5n - 1`, and the ternary color of `Rule i u`
elsewhere, tagged by the first and last bits of `u`. -/
def ruleTheoremColor {n : ℕ} [NeZero n]
    (Rule : Fin (5 * n) → (Fin n → Bool) → Bool → Bool → Bool → Bool)
    (i : Fin (5 * n)) (u : Fin n → Bool) : BooleanRuleTheoremColor :=
  if i.val + 1 = 5 * n then
    unaryRuleColor (u PCP.BenSassonSudan.firstBit) (fun a => Rule i u a false false)
  else
    localRuleColor (u PCP.BenSassonSudan.firstBit) (u PCP.BenSassonSudan.lastBit) (Rule i u)

end PCP.HarshaSudan
