import PCP.BGHSV05.Machine.EccStage.AnalysisPass

/-!
# The ECC check with the analysis run once

`bghsv2EccExtractExplicit` is the error-correcting-code (ECC) step of the machine `M̂` in the proof
of Theorem 2.5 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan (*Short PCPs Verifiable in
Polylogarithmic Time*): it parses the scale and the message off the first half of the word,
re-encodes the message, compares, and prepends the recovered message as a frame.
`PCP.BGHSV05.Machine.EccStage.Words` factors it as

```
bits ↦ wirePair (encoder (bghsv2EccRequestWord bits)) bits ↦ bghsv2EccCompareWord
```

which is correct but wasteful for a machine: `bghsv2EccCompareWord` has to redo the whole
analysis (the quarter count, the delimiter scan, the fit test) because all it is handed is the
original word.  This module avoids that duplication.

`PCP.BGHSV05.Machine.EccStage.AnalysisPass` splits the analysis into four word functions, the first
three of which produce the word `1^t 0 ++ 1^m 0 ++ bits`: the two parameters needed later, in
unary, in front of the word.  Running those three before the word is paired with the encoder's
answer lets both later machines read the tags off the tape instead of recomputing them:

```
bits ↦ eccAnalyseWord bits =: v ↦ wirePair (encoder (eccMsgWord v)) v ↦ eccVerifyWord
```

`bghsv2EccExtractExplicit_factor_analysed` is that identity, proved on every word.  Its machines are
the four word functions of `PCP.BGHSV05.Machine.EccStage.AnalysisPass` (the fourth, `eccMsgWord`,
builds the encoder's request) plus `eccVerifyWord`, which is only a pair split, a lockstep
comparison and an emission.

## What `eccVerifyWord` does

Split `wirePair code v`; read `t` and `m` off the two unary tags of `v`; compare `code` with the first
half (`2 * t` cells) of the word that follows them; and on equality emit
`bghsv2Frame message ++ word`, where the message is the strided read of `eccStarMessage`.  Both
comparison heads are monotone, so the comparison is one sweep.

The degenerate case is the one `eccStarRecognize_eq_decide_ofFn` settles: on a scale that cannot be
padded the encoder answers the empty word, which must fail the comparison, and does, because a
successful parse forces `0 < t`.
-/

namespace PCP.BGHSV05
section

open UniqueGames.DKKMS
open Codes.Spielman
open Codes.Spielman.VariableLength

noncomputable section

/-- **The analysis pass**: the first three word functions of
`PCP.BGHSV05.Machine.EccStage.AnalysisPass`.  On a word `bits` of length `4 * t` whose first half
parses with scale `m` (so in particular `m + 1 + m ≤ t`), this is `1^t 0 ++ 1^m 0 ++ bits`; on
every other word it is `[]`. -/
def eccAnalyseWord (bits : List Bool) : List Bool :=
  eccFitWord (eccScaleWord (eccQuarterWord bits))

@[simp] theorem eccAnalyseWord_nil : eccAnalyseWord [] = [] := rfl

/-! ### The fit test and the message read on a tagged word -/

/-- The fit test accepts a doubly tagged word exactly on `m + 1 + m ≤ t`. -/
theorem eccFitWord_tags (t m : ℕ) (x : List Bool) :
    eccFitWord (bghsv2UnaryNat t ++ (bghsv2UnaryNat m ++ x)) =
      if m + 1 + m ≤ t then bghsv2UnaryNat t ++ (bghsv2UnaryNat m ++ x) else [] := by
  rw [eccFitWord, bghsv2DecodeUnary_unaryNat]
  simp only
  rw [bghsv2DecodeUnary_unaryNat]

/-- The message function on a doubly tagged word of length `4 * t` with `m + 1 + m ≤ t` is
`1^t 0` followed by the message read off the first half. -/
theorem eccMsgWord_tags {t m : ℕ} (hmt : m + 1 + m ≤ t) (w : Fin (4 * t) → Bool) :
    eccMsgWord (bghsv2UnaryNat t ++ (bghsv2UnaryNat m ++ List.ofFn w)) =
      bghsv2UnaryNat t ++ List.ofFn (eccStarMessage hmt (bghsv2FirstHalf t w)) := by
  rw [eccMsgWord, bghsv2DecodeUnary_unaryNat]
  simp only
  rw [bghsv2DecodeUnary_unaryNat]
  simp only
  rw [dite_eq_left hmt, ite_eq_left (by simp : (List.ofFn w).length = 4 * t), eccMsgAt, getD_ofFn_eq]

/-! ### The verification pass -/

/-- The verification and emission at known parameters: compare the encoder's answer against the
first half, and on equality emit the framed message in front of the word. -/
def eccVerifyAt (t m : ℕ) (hmt : m + 1 + m ≤ t) (w : Fin (4 * t) → Bool) (code : List Bool) :
    List Bool :=
  if code = List.ofFn (bghsv2FirstHalf t w) then
    bghsv2Frame (List.ofFn (eccStarMessage hmt (bghsv2FirstHalf t w))) ++ List.ofFn w
  else []

/-- **The verification pass.**  The input is `wirePair code v` with
`v = 1^t 0 ++ 1^m 0 ++ bits`: split, read the two tags, compare, emit. -/
def eccVerifyWord (p : List Bool) : List Bool :=
  match decodeWirePair? p with
  | none => []
  | some (code, v) =>
      match bghsv2DecodeUnary v with
      | none => []
      | some (t, r) =>
          match bghsv2DecodeUnary r with
          | none => []
          | some (m, x) =>
              if hmt : m + 1 + m ≤ t then
                if x.length = 4 * t then
                  eccVerifyAt t m hmt (fun i : Fin (4 * t) => x.getD i.val false) code
                else []
              else []

@[simp] theorem eccStarEncodeList_nil (D : StrongRecursiveData) :
    eccStarEncodeList D [] = [] := rfl

/-- The verification pass on the rejected analysis: `wirePair [] []` is what an empty analysis word
produces, and it is rejected. -/
@[simp] theorem eccVerifyWord_pair_nil : eccVerifyWord (wirePair [] []) = [] := by
  simp [eccVerifyWord, bghsv2DecodeUnary]

/-! ### The identity -/

/-- On a word whose length is divisible by four, the analysis pass is the scale function's answer
`eccScaleAt`, filtered by the fit test. -/
theorem eccAnalyseWord_of_div {bits : List Bool} (hdiv : bits.length = 4 * (bits.length / 4)) :
    eccAnalyseWord bits =
      eccFitWord (eccScaleAt (bits.length / 4)
        (fun i : Fin (4 * (bits.length / 4)) => bits.getD i.val false)) := by
  rw [eccAnalyseWord, eccQuarterWord, ite_eq_left hdiv, eccScaleWord, bghsv2DecodeUnary_unaryNat]
  simp only
  rw [ite_eq_left hdiv]

/-- **The pipeline identity at a known padding parameter.**  For every `t` and every word
`w : Fin (4 * t) → Bool`, `bghsv2EccExtractAt t w` is the verification pass applied to the pair of
the encoder's answer on the message request and the fit-tested scale word. -/
theorem bghsv2EccExtractAt_factor_analysed (t : ℕ) (w : Fin (4 * t) → Bool) :
    bghsv2EccExtractAt t w =
      eccVerifyWord (wirePair
        (eccStarEncodeList bghsv2EccData (eccMsgWord (eccFitWord (eccScaleAt t w))))
        (eccFitWord (eccScaleAt t w))) := by
  rw [bghsv2EccExtractAt, eccScaleAt, eccStarParse]
  cases hrec : eccStarScaleRecognizer (bghsv2FirstHalf t w) with
  | none => simp
  | some m =>
      simp only
      rw [eccFitWord_tags]
      by_cases hmt : m.val + 1 + m.val ≤ t
      · rw [dite_eq_left hmt, ite_eq_left hmt, eccMsgWord_tags hmt w,
          eccStarEncodeList_request bghsv2EccData t (eccStarMessage hmt (bghsv2FirstHalf t w)),
          eccVerifyWord, decodeWirePair?_wirePair]
        simp only
        rw [bghsv2DecodeUnary_unaryNat]
        simp only
        rw [bghsv2DecodeUnary_unaryNat]
        simp only
        rw [dite_eq_left hmt, ite_eq_left (by simp : (List.ofFn w).length = 4 * t), getD_ofFn_eq,
          eccVerifyAt]
        have hp : eccStarParse (bghsv2FirstHalf t w) =
            some ⟨m, hmt, eccStarMessage hmt (bghsv2FirstHalf t w)⟩ := by
          rw [eccStarParse, hrec]
          simp only
          rw [dite_eq_left hmt]
        rw [eccStarRecognize_eq_decide_ofFn hp]
        simp only [decide_eq_true_eq]
      · rw [dite_eq_right hmt, ite_eq_right hmt]
        simp

/-- **The pipeline identity, with the analysis run once.**  Proved on every word: the analysis
answers `[]` on exactly the words the parse rejects, and `eccMsgWord []`, the encoder on `[]` and
`eccVerifyWord (wirePair [] [])` are all `[]`. -/
theorem bghsv2EccExtractExplicit_factor_analysed :
    bghsv2EccExtractExplicit = fun bits =>
      eccVerifyWord (wirePair
        (eccStarEncodeList bghsv2EccData (eccMsgWord (eccAnalyseWord bits)))
        (eccAnalyseWord bits)) := by
  funext bits
  show bghsv2EccExtractExplicit bits = _
  by_cases hdiv : bits.length = 4 * (bits.length / 4)
  · rw [bghsv2EccExtractExplicit, ite_eq_left hdiv, eccAnalyseWord_of_div hdiv]
    exact bghsv2EccExtractAt_factor_analysed _ _
  · rw [bghsv2EccExtractExplicit, ite_eq_right hdiv, eccAnalyseWord, eccQuarterWord, ite_eq_right hdiv,
      eccScaleWord_nil, eccFitWord_nil, eccMsgWord_nil]
    simp

end

end
end PCP.BGHSV05
