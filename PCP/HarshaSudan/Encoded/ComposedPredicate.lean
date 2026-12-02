import PCP.HarshaSudan.Encoded.FrontierBRows
import PCP.HarshaSudan.Encoded.ComposedRows
import UniqueGames.DKKMS.WirePair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-!
# The predicate row of the outer circuit

In the composition of Harsha–Sudan, *Small PCPs with low query complexity* (Lemma 6), the inner
verifier needs, for every answer tuple, whether the outer verifier's decision circuit accepts it.
`composedPredicateRowProgram` lists these bits from the source statement and the full random tape,
over all `2 ^ (p a)` answer tuples in the `Encodable` order of `Fin p → Answer a`
(`composedPredicateRowProgram_reflect`). The parameters are an answer-width function `width`, a
function `ruler` whose output length is the outer randomness length, and the outer decision
program `decision`; on malformed inputs the number of entries is capped by the tape length.
-/

namespace PCP.HarshaSudan
open UniqueGames.DKKMS

/-- The acceptance bit of one answer tuple: on input `wirePair (wirePair source tape) j` (with `j` in
unary), whether `decision` outputs `[true]` on the source, the outer-randomness prefix of the tape,
and the `j`-th answer tuple (`composedPredicateEntryProgram_reflect`). -/
def composedPredicateEntryProgram (p : ℕ) (width : List Bool → ℕ)
    (ruler decision : List Bool → List Bool) (bits : List Bool) : List Bool :=
  let input := wirePairPrefix bits
  let source := wirePairPrefix input
  let tape := wirePairSuffix input
  let j := (wirePairSuffix bits).length
  let word := (List.range (p * width source)).map (Nat.testBit j)
  [decide (decision (wirePair source (wirePair (tape.take (ruler source).length) word)) = [true])]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem composedPredicateEntryProgram_computableInPolyTime (p : ℕ) {width : List Bool → ℕ}
    {ruler decision : List Bool → List Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hr : ComputableInPolyTime ruler encBits encBits)
    (hd : ComputableInPolyTime decision encBits encBits) :
    ComputableInPolyTime (composedPredicateEntryProgram p width ruler decision) encBits encBits := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have hs := head.comp head
  have ht := tail.comp head
  have hj := length_bits.comp tail
  have hn := unary_mul' (const p) (hw.comp hs)
  have hword := mapToBitsWithInput (range.comp hn)
    (f := fun z i => (wirePairSuffix z).length.testBit i)
    (unary_testBit' (hj.comp (fst encBits encUnary)) (snd encBits encUnary))
  have houter := bitsTakeWithInput ht (length_bits.comp (hr.comp hs))
  have hpair := wirePair_computableInPolyTime
  have hdec := hd.comp (hpair.comp (hs.prod (hpair.comp (houter.prod hword))))
  exact bitsCons (decide_eq' hdec (const [true])) (const [])

/-- The acceptance bits of all `2 ^ (p a)` answer tuples, in order; the number of entries is
capped by the length of the tape. -/
def composedPredicateRowProgram (p : ℕ) (width : List Bool → ℕ)
    (ruler decision : List Bool → List Bool) (bits : List Bool) : List Bool :=
  frontierSourcePredicateRow p width ruler decision bits

theorem composedPredicateEntryProgram_reflect (p : ℕ) (width : List Bool → ℕ)
    (ruler decision : List Bool → List Bool) (source : List Bool) :
    let a := width source
    let r := (ruler source).length
    ∀ R : RandTape (r+innerBits p a), ∀ j : Fin (2^(p*a)),
      composedPredicateEntryProgram p width ruler decision
        (wirePair (wirePair source (List.ofFn R)) (List.replicate j.val true)) =
      [decide (decision (wirePair source
        (wirePair (List.ofFn ((splitTape r (innerBits p a) R).1))
          (List.ofFn fun i : Fin p => List.ofFn ((parentTupleLittleIndex p a).symm j i)).flatten))=[true])] := by
  dsimp only
  intro R j
  have htape : (List.ofFn R).take (ruler source).length =
      List.ofFn ((splitTape (ruler source).length (innerBits p (width source)) R).1) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_take,List.getElem_ofFn]
      rfl
  have hword : (List.range (p * width source)).map (Nat.testBit j.val) =
      (List.ofFn fun i : Fin p =>
        List.ofFn ((parentTupleLittleIndex p (width source)).symm j i)).flatten := by
    exact (parentTupleLittleIndex_lowBits j).symm
  simp only [composedPredicateEntryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, htape, hword]

theorem frontierComposedPredicateRow_reflect (p : ℕ) (width randomWidth : List Bool → ℕ)
    (decision : List Bool → List Bool → List Bool → Bool) (source : List Bool) :
    let a := width source
    let r := randomWidth source
    ∀ R : RandTape (r + innerBits p a),
      frontierComposedPredicateRow p width randomWidth decision source (List.ofFn R) =
        (Encodable.sortedUniv (Fin p → Answer a)).map (fun x =>
          decision source (List.ofFn ((splitTape r (innerBits p a) R).1))
            (List.ofFn fun i : Fin p => List.ofFn (x i)).flatten) := by
  dsimp only
  intro R
  let a := width source
  let r := randomWidth source
  have hcap : 2 ^ (p * a) ≤ r + innerBits p a := by unfold innerBits; omega
  have htape : (List.ofFn R).take r = List.ofFn ((splitTape r (innerBits p a) R).1) := by
    apply List.ext_getElem
    · simp [r]
    · intro i hi hi'
      simp only [List.getElem_take, List.getElem_ofFn]
      rfl
  have hrange : (List.finRange (2 ^ (p * a))).map Fin.val = List.range (2 ^ (p * a)) := by
    apply List.ext_getElem <;> simp
  have hword (j : Fin (2 ^ (p * a))) :
      (List.range (p * a)).map (Nat.testBit j.val) =
        (List.ofFn fun i : Fin p => List.ofFn ((parentTupleLittleIndex p a).symm j i)).flatten := by
    exact (parentTupleLittleIndex_lowBits j).symm
  change (List.range (min (List.ofFn R).length (2 ^ (p * a)))).map _ = _
  rw [List.length_ofFn, min_eq_right hcap, ← hrange, List.map_map,
    sortedUniv_parentTuple_eq_littleIndex, List.map_ofFn]
  conv_rhs => rw [List.ofFn_eq_map]
  apply List.map_congr_left
  intro j _
  change decision source ((List.ofFn R).take r) ((List.range (p * a)).map (Nat.testBit j.val)) =
    decision source (List.ofFn ((splitTape r (innerBits p a) R).1))
      (List.ofFn fun i : Fin p => List.ofFn ((parentTupleLittleIndex p a).symm j i)).flatten
  rw [htape, hword]

open UniqueGames.DKKMS in
/-- On a well-formed input `wirePair source R`, the predicate row is the list, over all answer tuples
`x` in `Encodable` order, of whether `decision` outputs `[true]` on the source, the outer part of
`R`, and the concatenated answer words of `x`. -/
theorem composedPredicateRowProgram_reflect (p : ℕ) (width : List Bool → ℕ)
    (ruler decision : List Bool → List Bool) (source : List Bool) :
    let a := width source
    let r := (ruler source).length
    ∀ R : RandTape (r+innerBits p a),
      composedPredicateRowProgram p width ruler decision (wirePair source (List.ofFn R)) =
      (Encodable.sortedUniv (Fin p → Answer a)).map (fun x =>
        decide (decision (wirePair source
          (wirePair (List.ofFn ((splitTape r (innerBits p a) R).1))
            (List.ofFn fun i : Fin p => List.ofFn (x i)).flatten))=[true])) := by
  dsimp only
  intro R
  rw [composedPredicateRowProgram, frontierSourcePredicateRow,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [frontierComposedPredicateRow_reflect]

theorem composedPredicateRowProgram_eq_frontier (p : ℕ) (width : List Bool → ℕ)
    (ruler decision : List Bool → List Bool) (bits : List Bool) :
    composedPredicateRowProgram p width ruler decision bits =
      frontierSourcePredicateRow p width ruler decision bits := rfl

open Turing.MultiTapeTM in
theorem composedPredicateRowProgram_computableInPolyTime (p : ℕ) {width : List Bool → ℕ}
    {ruler decision : List Bool → List Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hr : ComputableInPolyTime ruler encBits encBits)
    (hd : ComputableInPolyTime decision encBits encBits) :
    ComputableInPolyTime (composedPredicateRowProgram p width ruler decision) encBits encBits :=
  frontierSourcePredicateRow_computableInPolyTime p hw hr hd

end PCP.HarshaSudan
