import PCP.HarshaSudan.Encoded.ComposedPredicate
import PCP.HarshaSudan.Encoded.Composition.FrontierWidth
import PCP.HarshaSudan.Encoded.VerifierSource.FullAccept

/-!
# Predicate rows of the composed verifier

In the composition step of Harsha–Sudan (TR00-061, Lemma 6), the predicate row of the composed
verifier lists, for every triple of answers in the `Encodable` order, whether the outer
Harsha–Sudan verifier accepts that triple on the given outer random tape. The answer width
(padded) and the outer random-tape width are computed from the source. Each entry runs the
acceptance program `sourceHSFullAcceptProgram` on one answer triple and the outer part of the
tape. The rows are in `FP` on all inputs, and the `_reflect` lemmas identify them, on a random
tape of the composed length, with the list of acceptance bits.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open UniqueGames.DKKMS Polynomial


/-- The composed verifier's outer acceptance table. -/
def frontierHSPredicateRow (C scale u : ℕ) : List Bool → List Bool → List Bool :=
  frontierComposedPredicateRow 3 (frontierHSPaddedAnswerWidth C scale u)
    (frontierHSOuterRandomWidth C scale u) (frontierHSFullAccept C scale u)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSPredicateRow_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierHSPredicateRow C scale u x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits :=
  frontierComposedPredicateRow_computableInPolyTime 3
    (frontierHSPaddedAnswerWidth_computableInPolyTime C scale u)
    (frontierHSOuterRandomWidth_computableInPolyTime C scale u)
    (frontierHSFullAccept_computableInPolyTime C scale u)

/-- The outer random tape length as a unary word: the field degree times the number
`3 * m + 2 + scale` of field slots, where `m` is the length of `sourceMMProgram` plus `3`. -/
def sourceHSOuterRandomRuler (C scale u : ℕ) (source : List Bool) : List Bool :=
  List.replicate ((sourceOuterDegreeProgram C scale u source).length *
    (3*((sourceMMProgram C scale (sourceSizeRuler source)).length+3)+2+scale)) false

theorem sourceHSOuterRandomRuler_length (C scale u : ℕ) (source : List Bool) :
    (sourceHSOuterRandomRuler C scale u source).length =
      (sourceOuterDegreeProgram C scale u source).length *
        (3*((sourceMMProgram C scale (sourceSizeRuler source)).length+3)+2+scale) := by
  simp only [sourceHSOuterRandomRuler, List.length_replicate]

theorem frontierHSOuterRandomWidth_eq_legacy (C scale u : ℕ) (source : List Bool) :
    frontierHSOuterRandomWidth C scale u source =
      (sourceHSOuterRandomRuler C scale u source).length := by
  simp [frontierHSOuterRandomWidth, sourceHSOuterRandomRuler_length,
    frontierTotalSourceSize_eq_decode, frontierSourceE, frontierSourceMM,
    sourceOuterDegreeProgram, sourceEProgram_length, sourceSizeRuler_length,
    sourceMMProgram_length]

theorem frontierHSPaddedAnswerWidth_eq_legacy (C scale u : ℕ) (source : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    frontierHSPaddedAnswerWidth C scale u source =
      (sourceHSAnswerWidthProgram C scale u true source).length := by
  simp only [frontierHSPaddedAnswerWidth, sourceHSAnswerWidthProgram, hsAnswerWidthProgram,
    graphSourceSearchInput_eq_pair, frontierSourceModuli_eq_legacy C scale u source he hu hc,
    frontierHSControl_eq_legacy C scale source hc, sourceHSControlProgram, frontierTotalSourceSize_eq_decode, length_sourceClogRuler, sourceSizeRuler_length,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate, if_true]

theorem frontierHSPaddedAnswerWidth_eq_source (C scale u : ℕ) (source : List Bool) :
    frontierHSPaddedAnswerWidth C scale u source =
      (sourceHSAnswerWidthProgram C scale u true source).length := by
  have houter : ((encodedOuterPrimitiveModulusSearch C scale u source).take
      (sourceOuterDegreeProgram C scale u source).length).length =
      (sourceOuterDegreeProgram C scale u source).length := by
    rw [List.length_take, encodedOuterPrimitiveModulusSearch,
      encodedPrimitiveModulusSearch_length]
    exact min_eq_left (Nat.le_succ _)
  simp only [frontierHSPaddedAnswerWidth, sourceHSAnswerWidthProgram, hsAnswerWidthProgram,
    graphSourceSearchInput_eq_pair, frontierSourceModuli, frontierPrimitiveModulusSearch_length,
    frontierHSControl, sourceHSGridRuler, frontierTotalSourceSize_eq_decode,
    length_sourceClogRuler, sourceSizeRuler_length, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, ite_true, houter]
  simp only [sourceOuterDegreeProgram_length, sourceEProgram_length, sourceMMProgram_length,
    sourceSizeRuler_length, frontierSourceE, frontierSourceMM]

open Turing.MultiTapeTM in
theorem sourceHSPaddedAnswerWidth_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun source => (sourceHSAnswerWidthProgram C scale u true source).length)
      encBits Turing.MultiTapeTM.encUnary := by
  rw [← funext (frontierHSPaddedAnswerWidth_eq_source C scale u)]
  exact frontierHSPaddedAnswerWidth_computableInPolyTime C scale u

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem sourceHSExactAnswerWidthProgram_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (sourceHSAnswerWidthProgram C scale u false) encBits encBits := by
  have hwidth := sourceOuterDegreeProgram_length_computableInPolyTime C scale u
  have hdegree := length_bits.comp (wirePairPrefix_computableInPolyTime.comp
    (sourceHSControlProgram_computableInPolyTime C scale))
  have hgrid := length_bits.comp (sourceHSGridRuler_computableInPolyTime C)
  have h := (bitsReplicate false).comp ((hsAnswerBitBudget_computableInPolyTime scale).comp
    (hwidth.prod (hdegree.prod hgrid)))
  apply h.of_enc_eq
  intro a
  have houter : ((encodedOuterPrimitiveModulusSearch C scale u a).take
      (sourceOuterDegreeProgram C scale u a).length).length =
      (sourceOuterDegreeProgram C scale u a).length := by
    rw [List.length_take, encodedOuterPrimitiveModulusSearch,
      encodedPrimitiveModulusSearch_length]
    exact min_eq_left (Nat.le_succ _)
  simp only [sourceHSAnswerWidthProgram, hsAnswerWidthProgram, graphSourceSearchInput_eq_pair, wirePairPrefix_wirePair, wirePairSuffix_wirePair, Bool.false_eq_true, ↓reduceIte, houter, Function.comp_def,
    sourceHSControlProgram]

theorem frontierHSExactAnswerWidth_eq_source (C scale u : ℕ) (source : List Bool) :
    List.replicate (frontierHSExactAnswerWidth C scale u source) false =
      sourceHSAnswerWidthProgram C scale u false source := by
  have houter : ((encodedOuterPrimitiveModulusSearch C scale u source).take
      (sourceOuterDegreeProgram C scale u source).length).length =
      (sourceOuterDegreeProgram C scale u source).length := by
    rw [List.length_take, encodedOuterPrimitiveModulusSearch,
      encodedPrimitiveModulusSearch_length]
    exact min_eq_left (Nat.le_succ _)
  have hd := congrArg (fun w => (wirePairPrefix w).length) (frontierHSControlPacket_eq_source C scale source)
  simp only [frontierHSControlPacket, sourceHSControlProgram,
    wirePairPrefix_wirePair, List.length_replicate] at hd
  rw [frontierHSExactAnswerWidth, frontierSourceOuterDegree_eq_length]
  simp only [hd,
    sourceHSAnswerWidthProgram, hsAnswerWidthProgram, graphSourceSearchInput_eq_pair, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair, Bool.false_eq_true, ↓reduceIte, houter, frontierHSGridSize, sourceHSGridRuler,
    List.length_replicate, length_sourceClogRuler, sourceSizeRuler_length, frontierTotalSourceSize_eq_decode]

theorem frontierHSPredicateRow_reflect (C scale u : ℕ) (source : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    let a := (sourceHSAnswerWidthProgram C scale u true source).length
    let r := (sourceHSOuterRandomRuler C scale u source).length
    ∀ R : RandTape (r + innerBits 3 a),
      frontierHSPredicateRow C scale u source (List.ofFn R) =
        (Encodable.sortedUniv (Fin 3 → Answer a)).map (fun x =>
          frontierHSFullAccept C scale u source (List.ofFn ((splitTape r (innerBits 3 a) R).1))
            (List.ofFn fun i : Fin 3 => List.ofFn (x i)).flatten) := by
  have h := frontierComposedPredicateRow_reflect 3 (frontierHSPaddedAnswerWidth C scale u)
    (frontierHSOuterRandomWidth C scale u) (frontierHSFullAccept C scale u) source
  dsimp only at h
  rw [frontierHSPaddedAnswerWidth_eq_legacy C scale u source he hu hc,
    frontierHSOuterRandomWidth_eq_legacy C scale u source] at h
  exact h

/-- One entry of the predicate row at the Harsha–Sudan parameters (three answers): on input
`wirePair (wirePair source tape) (unary j)`, whether the outer verifier accepts the `j`-th answer triple. -/
noncomputable def sourceHSPredicateEntryProgram (C scale u : ℕ) : List Bool → List Bool :=
  composedPredicateEntryProgram 3 (fun source => (sourceHSAnswerWidthProgram C scale u true source).length)
    (sourceHSOuterRandomRuler C scale u) (sourceHSFullAcceptProgram C scale u)

attribute [local irreducible] sourceHSAnswerWidthProgram sourceHSOuterRandomRuler
  composedParentWordProgram sourceHSFullAcceptProgram

/-- The predicate row at the Harsha–Sudan parameters: the acceptance bit of the outer verifier at
every answer triple, in the `Encodable` order. -/
noncomputable def sourceHSPredicateRowProgram (C scale u : ℕ) : List Bool → List Bool :=
  composedPredicateRowProgram 3 (fun source => (sourceHSAnswerWidthProgram C scale u true source).length)
    (sourceHSOuterRandomRuler C scale u) (sourceHSFullAcceptProgram C scale u)

theorem sourceHSPredicateEntryProgram_reflect (C scale u : ℕ) (source : List Bool) :
    let a := (sourceHSAnswerWidthProgram C scale u true source).length
    let r := (sourceHSOuterRandomRuler C scale u source).length
    ∀ R : RandTape (r+innerBits 3 a), ∀ j : Fin (2^(3*a)),
      sourceHSPredicateEntryProgram C scale u
        (wirePair (wirePair source (List.ofFn R)) (List.replicate j.val true)) =
      [decide (sourceHSFullAcceptProgram C scale u (wirePair source
        (wirePair (List.ofFn ((splitTape r (innerBits 3 a) R).1))
          (List.ofFn fun i : Fin 3 => List.ofFn ((parentTupleLittleIndex 3 a).symm j i)).flatten)) = [true])] := by
  exact composedPredicateEntryProgram_reflect 3 (fun source => (sourceHSAnswerWidthProgram C scale u true source).length)
    (sourceHSOuterRandomRuler C scale u) (sourceHSFullAcceptProgram C scale u) source

theorem sourceHSPredicateRowProgram_reflect (C scale u : ℕ) (source : List Bool) :
    let a := (sourceHSAnswerWidthProgram C scale u true source).length
    let r := (sourceHSOuterRandomRuler C scale u source).length
    ∀ R : RandTape (r+innerBits 3 a),
      sourceHSPredicateRowProgram C scale u (wirePair source (List.ofFn R)) =
      (Encodable.sortedUniv (Fin 3 → Answer a)).map (fun x =>
        decide (sourceHSFullAcceptProgram C scale u (wirePair source
          (wirePair (List.ofFn ((splitTape r (innerBits 3 a) R).1))
            (List.ofFn fun i : Fin 3 => List.ofFn (x i)).flatten)) = [true])) := by
  exact composedPredicateRowProgram_reflect 3 (fun source => (sourceHSAnswerWidthProgram C scale u true source).length)
    (sourceHSOuterRandomRuler C scale u) (sourceHSFullAcceptProgram C scale u) source

end BinaryPolynomial
end
end PCP.HarshaSudan
