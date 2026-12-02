import PCP.HarshaSudan.Encoded.Graph.RuleTheoremColor

/-!
# The theorem-color word after a graph lookup

`encodedGraphTheoremColorWord` computes the theorem-color coefficient word at a point after the
graph search: when the search found a vertex, the field word of that vertex's tagged local rule;
otherwise the wildcard word. It is in `FP`. The `_hit` and `_miss` lemmas give its output in the two
cases, `_nonfinal` and `_final` identify the hit word with `ruleTheoremColor` on the non-final and
final layers of the CNF rule, and the `_field` lemmas state the same in the field
`GF(2)[X]/(lower)` through the color embedding `colorPsiCanonicalCA`.
-/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS

open UniqueGames.DKKMS in
/-- The theorem-color coefficient word after a graph lookup, on input
`wirePair lower (wirePair graphResult ruleBits)`, where `graphResult` is the output of
`graphSourceSearchProgram`. If its found flag is set, the output is the field word of the tagged
local rule `ruleBits`; otherwise it is the word of the wildcard (code zero). -/
def encodedGraphTheoremColorWord (z : List Bool) : List Bool :=
  let lower := wirePairPrefix z
  let resultAndPorts := wirePairSuffix z
  let flag := wirePairPrefix (wirePairPrefix (wirePairPrefix resultAndPorts))
  match flag.head? with
  | some true => encodedRuleTheoremFieldWord (wirePair lower (wirePairSuffix resultAndPorts))
  | some false => encodedColorFieldWord (wirePair lower (List.replicate 12 false))
  | none => []

open UniqueGames.DKKMS in
theorem encodedGraphTheoremColorWord_wirePair (lower flag metadata payload ports : List Bool) :
    encodedGraphTheoremColorWord
      (wirePair lower (wirePair (wirePair (wirePair flag metadata) payload) ports)) =
      match flag.head? with
      | some true => encodedRuleTheoremFieldWord (wirePair lower ports)
      | some false => encodedColorFieldWord (wirePair lower (List.replicate 12 false))
      | none => [] := by
  simp only [encodedGraphTheoremColorWord, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem encodedGraphTheoremColorWord_computableInPolyTime :
    ComputableInPolyTime encodedGraphTheoremColorWord encBits encBits := by
  have readPrefix := wirePairPrefix_computableInPolyTime
  have suffix := wirePairSuffix_computableInPolyTime
  have flag := readPrefix.comp (readPrefix.comp (readPrefix.comp suffix))
  have pack := wirePair_computableInPolyTime
  have hit := encodedRuleTheoremFieldWord_computableInPolyTime.comp
    (pack.comp (readPrefix.prod (suffix.comp suffix)))
  have miss := encodedColorFieldWord_computableInPolyTime.comp
    (pack.comp (readPrefix.prod (const (List.replicate 12 false))))
  have h := ComputableInPolyTime.ite (bitsIsEmpty.comp flag) (const [])
    (ComputableInPolyTime.ite (bitsGetDWithInput flag (const 0) false) hit miss)
  refine h.of_enc_eq fun z => ?_
  simp only [encodedGraphTheoremColorWord, Function.comp_def]
  cases wirePairPrefix (wirePairPrefix (wirePairPrefix (wirePairSuffix z))) with
  | nil => rfl
  | cons b bs => cases b <;> rfl

/-- When the search found a vertex, the output is the field word `booleanRuleTheoremWord` of the
tagged local rule. -/
theorem encodedGraphTheoremColorWord_hit (lower payload : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (unary selfTag falseTag : Bool) (table : (Fin 3 → Bool) → Bool) :
    encodedGraphTheoremColorWord
      (wirePair lower (wirePair (wirePair (wirePair [true] [true]) payload)
        (wirePair (List.ofFn ![unary, selfTag, falseTag])
          (List.ofFn (fun i : Fin 8 => table ((boolFunIndex 3).symm i)))))) =
      List.ofFn (booleanRuleTheoremWord lower.length hcap
        (some (unary, selfTag, falseTag, table))) := by
  rw [encodedGraphTheoremColorWord_wirePair]
  exact encodedRuleTheoremFieldWord_reflect lower he hcap unary selfTag falseTag table

/-- A graph miss emits the wildcard theorem-color word. -/
theorem encodedGraphTheoremColorWord_miss (lower payload ports : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length) :
    encodedGraphTheoremColorWord
      (wirePair lower (wirePair (wirePair (wirePair [false] [true]) payload) ports)) =
      List.ofFn (booleanRuleTheoremWord lower.length hcap none) := by
  simp only [encodedGraphTheoremColorWord,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.head?_cons]
  have hzero : Cslib.BitString.lowBits 12 (booleanRuleTheoremCode none) =
      List.replicate 12 false := by
    decide
  rw [← hzero]
  exact encodedTheoremFieldWord lower he hcap none

/-- At a vertex `(u, i)` on a non-final layer (`i + 1 ≠ 5n`), the hit word of the local rule built
from `Rule i u` is the field word of `ruleTheoremColor Rule i u`. -/
theorem encodedGraphTheoremColorWord_nonfinal {n : ℕ} [NeZero n]
    (lower payload : List Bool) (he : 12 ≤ lower.length)
    (hcap : 2049 ≤ 2 ^ lower.length)
    (Rule : Fin (5 * n) → (Fin n → Bool) → Bool → Bool → Bool → Bool)
    (i : Fin (5 * n)) (u : Fin n → Bool) (hi : i.val + 1 ≠ 5 * n) :
    encodedGraphTheoremColorWord
      (wirePair lower (wirePair (wirePair (wirePair [true] [true]) payload)
        (wirePair (List.ofFn ![false, u PCP.BenSassonSudan.firstBit, u PCP.BenSassonSudan.lastBit])
          (List.ofFn (fun j : Fin 8 =>
            let a := (boolFunIndex 3).symm j
            Rule i u (a 0) (a 1) (a 2)))))) =
      List.ofFn (booleanRuleTheoremWord lower.length hcap (ruleTheoremColor Rule i u)) := by
  have hcolor : ruleTheoremColor Rule i u =
      some (false, u PCP.BenSassonSudan.firstBit, u PCP.BenSassonSudan.lastBit,
        fun a => Rule i u (a 0) (a 1) (a 2)) := by
    simp [ruleTheoremColor, hi, localRuleColor]
    rfl
  rw [hcolor]
  exact encodedGraphTheoremColorWord_hit lower payload he hcap false
    (u PCP.BenSassonSudan.firstBit) (u PCP.BenSassonSudan.lastBit)
    (fun a => Rule i u (a 0) (a 1) (a 2))

/-- At a vertex `(u, i)` on the final layer (`i + 1 = 5n`), the hit word of the unary rule built
from `Rule i u` is the field word of `ruleTheoremColor Rule i u`. -/
theorem encodedGraphTheoremColorWord_final {n : ℕ} [NeZero n]
    (lower payload : List Bool) (he : 12 ≤ lower.length)
    (hcap : 2049 ≤ 2 ^ lower.length)
    (Rule : Fin (5 * n) → (Fin n → Bool) → Bool → Bool → Bool → Bool)
    (i : Fin (5 * n)) (u : Fin n → Bool) (hi : i.val + 1 = 5 * n) :
    encodedGraphTheoremColorWord
      (wirePair lower (wirePair (wirePair (wirePair [true] [true]) payload)
        (wirePair (List.ofFn ![true, u PCP.BenSassonSudan.firstBit, false])
          (List.ofFn (fun j : Fin 8 =>
            let a := (boolFunIndex 3).symm j
            Rule i u (a 0) false false))))) =
      List.ofFn (booleanRuleTheoremWord lower.length hcap (ruleTheoremColor Rule i u)) := by
  have hcolor : ruleTheoremColor Rule i u =
      some (true, u PCP.BenSassonSudan.firstBit, false,
        fun a => Rule i u (a 0) false false) := by
    simp [ruleTheoremColor, hi, unaryRuleColor]
  rw [hcolor]
  exact encodedGraphTheoremColorWord_hit lower payload he hcap true
    (u PCP.BenSassonSudan.firstBit) false (fun a => Rule i u (a 0) false false)

end
end PCP.HarshaSudan
