import PCP.HarshaSudan.Encoded.VerifierSource.PredicateRows

/-!
# The folding bit of the B queries

The composed verifier of Harsha–Sudan (TR00-061, §4) reads each B query in folded form: the
query pair `{f, −f}` is represented by the member that is `false` at the first satisfying tuple
(`canonQuery`), so it needs the folding bit `canonFlip f`, the value of `f` at that tuple. This
file computes that bit from the source: the predicate row and the B-bit row are both computed
from the source and the random tape, and a bounded search (`composedFirstSatBit`) reads the B bit
at the first tuple whose predicate bit is set. The search is in `FP` on all inputs, and on a
well-formed tape it returns `canonFlip` (`composedSourceBFoldProgram_reflect`).
-/

namespace PCP.HarshaSudan
section
open UniqueGames.DKKMS

attribute [local irreducible] composedBRowProgram composedBFullTapeBitProgram
  composedFirstSatBit
  BinaryPolynomial.sourceHSOuterRandomRuler
  sourceHSAnswerWidthProgram
  BinaryPolynomial.sourceHSPredicateRowProgram

theorem composedFirstSatBit_value (flags bits : List Bool) :
    composedFirstSatBit (wirePair flags bits) =
      if flags.getD (flags.findIdx id) false then
        [bits.getD (flags.findIdx id) false] else [false] :=
  composedFirstSatBit_wireValue flags bits

theorem frontierComposedFirstSatBit_eq_legacy (flags bits : List Bool) :
    [frontierComposedFirstSatBit flags bits] = composedFirstSatBit (wirePair flags bits) := by
  rw [composedFirstSatBit_wirePair]

theorem composedBFullTapeBitProgram_pair (p : ℕ) (tape random query : List Bool) :
    composedBFullTapeBitProgram p (wirePair tape (wirePair random query)) =
      composedBQueryBitProgram p (wirePair (tape.drop random.length) query) :=
  composedBFullTapeBitProgram_wirePair p tape random query

theorem frontierComposedBRow_eq_legacy (p : ℕ) (k : Fin 7) (tape : List Bool) (r a : ℕ) :
    frontierComposedBRow p k tape r a =
      composedBRowProgram p (wirePair tape (wirePair (List.replicate r false)
        (wirePair (List.replicate a false) (List.replicate k.val false)))) :=
  frontierComposedBRow_eq_program p k tape r a

/-- Steps 4–5 of TR00-061, §4: the B bit at the first satisfying tuple is the folding bit
`canonFlip` of the `k`-th B query. -/
theorem composedBRowProgram_canonFlip {p r a : ℕ} (hp : 1 ≤ p)
    (C : (Fin p → Answer a) → Bool)
    (R : RandTape (r + innerBits p a)) (k : Fin 7) :
    composedFirstSatBit (wirePair
      ((Encodable.sortedUniv (Fin p → Answer a)).map (fun x => decide (C x = true)))
      (composedBRowProgram p (wirePair (List.ofFn R)
        (wirePair (List.replicate r false)
          (wirePair (List.replicate a false) (List.replicate k.val false)))))) =
      [canonFlip (bQueries C
        (toInnerRand C (innerTapeEquiv p a ((splitTape r (innerBits p a) R).2))) k)] := by
  rw [composedBRowProgram_reflect]
  erw [composedFirstSatBit_map]
  rw [canonFlip_eq_sortedHead]
  rw [← sortedUniv_subtype_filter (fun x : Fin p → Answer a => C x = true)]
  have hdrop : (List.ofFn R).drop r =
      List.ofFn ((splitTape r (innerBits p a) R).2) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_drop, List.getElem_ofFn]
      rfl
  cases hh : ((Encodable.sortedUniv (Inner.SatSet C)).head?) with
  | none => simp only [List.head?_map, hh, Option.map_none, Option.getD_none]
  | some x =>
    have hb := composedBQueryBitProgram_reflect hp
      ((splitTape r (innerBits p a) R).2) C x k
    simp only [List.head?_map, hh, Option.map_some, Option.getD_some,
      composedBFullTapeBitProgram_wirePair,
      List.length_replicate, hdrop, hb, List.headD_cons]

/-- The B-bit row of the `k`-th B query on input `wirePair source tape`, with the outer tape length
and the answer width computed from `source` by `ruler` and `width`. -/
def composedSourceBRowProgram (p : ℕ) (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (k : Fin 7) (bits : List Bool) : List Bool :=
  frontierComposedBRow p k (UniqueGames.DKKMS.wirePairSuffix bits)
    (ruler (UniqueGames.DKKMS.wirePairPrefix bits)).length
    (width (UniqueGames.DKKMS.wirePairPrefix bits))

theorem composedSourceBRowProgram_eq_legacy (p : ℕ) (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (k : Fin 7) (bits : List Bool) :
    composedSourceBRowProgram p width ruler k bits =
  composedBRowProgram p (wirePair (wirePairSuffix bits)
    (wirePair (List.replicate (ruler (wirePairPrefix bits)).length false)
      (wirePair (List.replicate (width (wirePairPrefix bits)) false) (List.replicate k.val false)))) := by
  simp only [composedSourceBRowProgram, frontierComposedBRow_eq_legacy]

attribute [local irreducible] composedSourceBRowProgram
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem composedSourceBRowProgram_computableInPolyTime (p : ℕ) {width : List Bool → ℕ}
    {ruler : List Bool → List Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hr : ComputableInPolyTime ruler encBits encBits) (k : Fin 7) :
    ComputableInPolyTime (composedSourceBRowProgram p width ruler k) encBits encBits := by
  have hs := wirePairPrefix_computableInPolyTime
  have ht := wirePairSuffix_computableInPolyTime
  apply ((frontierComposedBRow_computableInPolyTime p k).comp
    (ht.prod ((length_bits.comp (hr.comp hs)).prod (hw.comp hs)))).of_enc_eq
  intro bits
  simp only [composedSourceBRowProgram, Function.comp_def]
/-- The folding bit of the `k`-th B query (TR00-061, §4): the B bit at the first tuple whose
predicate bit is set, with the predicate and B-bit rows computed from the source. -/
def composedSourceBFoldProgram (p : ℕ) (width : List Bool → ℕ)
    (ruler decision : List Bool → List Bool) (k : Fin 7) (bits : List Bool) : List Bool :=
  [frontierComposedFirstSatBit (composedPredicateRowProgram p width ruler decision bits)
    (composedSourceBRowProgram p width ruler k bits)]

theorem composedSourceBFoldProgram_eq_legacy (p : ℕ) (width : List Bool → ℕ)
    (ruler decision : List Bool → List Bool) (k : Fin 7) (bits : List Bool) :
    composedSourceBFoldProgram p width ruler decision k bits =
      composedFirstSatBit (wirePair (composedPredicateRowProgram p width ruler decision bits)
        (composedSourceBRowProgram p width ruler k bits)) :=
  frontierComposedFirstSatBit_eq_legacy _ _

attribute [local irreducible] composedSourceBFoldProgram
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem composedSourceBFoldProgram_computableInPolyTime (p : ℕ) {width : List Bool → ℕ}
    {ruler decision : List Bool → List Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hr : ComputableInPolyTime ruler encBits encBits)
    (hd : ComputableInPolyTime decision encBits encBits) (k : Fin 7) :
    ComputableInPolyTime (composedSourceBFoldProgram p width ruler decision k) encBits encBits := by
  have hflag : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    (ComputableInPolyTime.id' (encIn := encBool)).of_enc_eq (fun _ => rfl)
  have hfold := frontierComposedFirstSatBit_computableInPolyTime.comp
    ((composedPredicateRowProgram_computableInPolyTime p hw hr hd).prod
      (composedSourceBRowProgram_computableInPolyTime p hw hr k))
  apply (hflag.comp hfold).of_enc_eq
  intro bits
  simp only [Function.comp_def, composedSourceBFoldProgram]
theorem composedSourceBFoldProgram_reflect (p : ℕ) (hp : 1≤p)
    (width : List Bool → ℕ) (ruler decision : List Bool → List Bool) (source : List Bool) :
    let a := width source
    let r := (ruler source).length
    ∀ (R : RandTape (r+innerBits p a)) (k : Fin 7),
      let C := fun x : Fin p → Answer a => decide (decision (wirePair source
        (wirePair (List.ofFn ((splitTape r (innerBits p a) R).1))
          (List.ofFn fun i : Fin p => List.ofFn (x i)).flatten))=[true])
      composedSourceBFoldProgram p width ruler decision k (wirePair source (List.ofFn R)) =
        [canonFlip (bQueries C (toInnerRand C (innerTapeEquiv p a
          ((splitTape r (innerBits p a) R).2))) k)] := by
  dsimp only
  intro R k
  let C := fun x : Fin p → Answer (width source) => decide (decision (wirePair source
    (wirePair (List.ofFn ((splitTape (ruler source).length (innerBits p (width source)) R).1))
      (List.ofFn fun i : Fin p => List.ofFn (x i)).flatten))=[true])
  have hrow : composedPredicateRowProgram p width ruler decision (wirePair source (List.ofFn R)) =
      (Encodable.sortedUniv (Fin p → Answer (width source))).map (fun x => decide (C x=true)) := by
    have hrow := composedPredicateRowProgram_reflect p width ruler decision source R
    rw [hrow]
    simp only [C,decide_eq_true_eq]
  simp only [composedSourceBFoldProgram, hrow, composedSourceBRowProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, frontierComposedBRow_eq_program]
  rw [composedFirstSatBit_wirePair]
  exact composedBRowProgram_canonFlip hp C R k


namespace BinaryPolynomial

/-- Fold the B query at the first tuple accepted by the Frontier outer verifier. -/
def frontierHSBFoldBit (C scale u : ℕ) (k : Fin 7) (source tape : List Bool) : Bool :=
  frontierComposedFirstSatBit (frontierHSPredicateRow C scale u source tape)
    (frontierComposedBRow 3 k tape (frontierHSOuterRandomWidth C scale u source)
      (frontierHSPaddedAnswerWidth C scale u source))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSBFoldBit_computableInPolyTime (C scale u : ℕ) (k : Fin 7) :
    ComputableInPolyTime (fun x : List Bool × List Bool => frontierHSBFoldBit C scale u k x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBool := by
  have hs := fst encBits encBits
  have ht := snd encBits encBits
  have hr := (frontierHSOuterRandomWidth_computableInPolyTime C scale u).comp hs
  have ha := (frontierHSPaddedAnswerWidth_computableInPolyTime C scale u).comp hs
  have hb := (frontierComposedBRow_computableInPolyTime 3 k).comp (ht.prod (hr.prod ha))
  simpa only [frontierHSBFoldBit, Function.comp_def] using
    frontierComposedFirstSatBit_computableInPolyTime.comp
      ((frontierHSPredicateRow_computableInPolyTime C scale u).prod hb)

/-- `composedSourceBRowProgram` at the Harsha–Sudan parameters: three answers of padded width,
and the outer random tape of length `sourceHSOuterRandomRuler`. -/
noncomputable def sourceHSBRowProgram (C scale u : ℕ) (k : Fin 7) : List Bool → List Bool :=
  composedSourceBRowProgram 3
    (fun source => (sourceHSAnswerWidthProgram C scale u true source).length)
    (sourceHSOuterRandomRuler C scale u) k

attribute [local irreducible] sourceHSBRowProgram

/-- The folding bit of the `k`-th B query at the Harsha–Sudan parameters. -/
noncomputable def sourceHSBFoldBitProgram (C scale u : ℕ) (k : Fin 7)
    (z : List Bool) : List Bool :=
  composedSourceBFoldProgram 3
    (fun source => (sourceHSAnswerWidthProgram C scale u true source).length)
    (sourceHSOuterRandomRuler C scale u) (sourceHSFullAcceptProgram C scale u) k z

theorem sourceHSBFoldBitProgram_eq_legacy (C scale u : ℕ) (k : Fin 7) (z : List Bool) :
    sourceHSBFoldBitProgram C scale u k z =
      composedFirstSatBit (wirePair (sourceHSPredicateRowProgram C scale u z)
        (sourceHSBRowProgram C scale u k z)) := by
  simp only [sourceHSBFoldBitProgram, composedSourceBFoldProgram_eq_legacy,
    sourceHSPredicateRowProgram, sourceHSBRowProgram]

theorem sourceHSBRowProgram_controls (C scale u : ℕ) (source tape : List Bool)
    (k : Fin 7) :
    sourceHSBRowProgram C scale u k (wirePair source tape) =
      composedBRowProgram 3 (wirePair tape
        (wirePair (List.replicate (sourceHSOuterRandomRuler C scale u source).length false)
          (wirePair (List.replicate (sourceHSAnswerWidthProgram C scale u true source).length false)
            (List.replicate k.val false)))) := by
  simp only [sourceHSBRowProgram, composedSourceBRowProgram_eq_legacy, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

end BinaryPolynomial
end
end PCP.HarshaSudan
