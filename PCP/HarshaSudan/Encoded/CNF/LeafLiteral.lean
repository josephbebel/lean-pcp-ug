import PCP.HarshaSudan.Encoded.CNF.FrontierRoutingAddresses
import UniqueGames.DKKMS.WirePair

/-! Encoded lookup of a literal at a leaf of the Frontier CNF layout. -/

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

/-- Return the variable and sign of the literal at a unary leaf address, or the empty word
if the leaf holds no literal. -/
def sourceLeafLiteral (z : List Bool) : List Bool :=
  match frontierLeafLiteral (wirePairPrefix z) (wirePairSuffix z).length with
  | none => []
  | some (sign, var) => wirePair (List.replicate var true) [sign]

theorem sourceLeafLiteral_reflect (source : List Bool) (n : ℕ) :
    sourceLeafLiteral (wirePair source (List.replicate n true)) =
      match PCP.BenSassonSudan.CnfAlloc.leafLit (frontierLayoutCNF source) n with
      | none => []
      | some (var, sign) => wirePair (List.replicate var true) [sign] := by
  simp only [sourceLeafLiteral, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, frontierLeafLiteral_eq_layout]
  cases PCP.BenSassonSudan.CnfAlloc.leafLit (frontierLayoutCNF source) n <;> rfl

end PCP.HarshaSudan
