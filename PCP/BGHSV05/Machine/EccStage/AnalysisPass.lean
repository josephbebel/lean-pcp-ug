import PCP.BGHSV05.Machine.EccStage.Words

/-!
# The analysis pass of the error-correcting-code step, as four word functions

In the proof of Theorem 2.5 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan (*Short PCPs
Verifiable in Polylogarithmic Time*), the machine `M̂` checks that the first half of its input is a
padded codeword and extracts the encoded message.  `PCP.BGHSV05.Machine.EccStage.Words` writes this
step with two linear-time word functions around an encoder call, `bghsv2EccRequestWord`
(analysis) and `bghsv2EccCompareWord` (comparison and emission).  This file writes the first of
them as a composite of four word functions, the *surgeries*, each a transformation computed with
one counter tape or two, in the way `PCP.BGHSV05.Machine.Hat.Unpack` splits
`bghsv2HatUnpackExplicit` into six.  Each surgery is similar to a machine or word function
elsewhere in the component (`budTM` in `PCP.BGHSV05.Machine.Hat.Unpack`, `layerScanTM` in
`PCP.BGHSV05.Machine.LayeredEval.Peel`, `tailTestWord` and `tailEmitWord` in
`PCP.BGHSV05.EccStar.Tail.Words`):

| surgery | what it does | similar to |
| --- | --- | --- |
| `eccQuarterWord` | tag the word with `t = \|w\|/4`, rejecting a bad residue | `budTM` |
| `eccScaleWord` | scan the odd track of the first half for the first delimiter | `layerScanTM` |
| `eccFitWord` | test `m + 1 + m ≤ t` against the two unary tags | `tailTestWord` |
| `eccMsgWord` | emit `1^t 0` and the `m` message bits off the odd data cells | `tailEmitWord` |

`bghsv2EccRequestWord_eq_chain` proves the identity on every word: each rejection answers `[]`,
and `[]` is a fixed point of the three later surgeries, so a rejection anywhere propagates to the
end.

## Why the intermediate words carry `t` and `m` in unary

The scan of `eccScaleWord` must not run past the first half, and the fit test of `eccFitWord`
compares `2 * m + 1` against `t`; both need `t` as a counter, not as a number to be recomputed.
Carrying it as the leading unary tag `1^t 0` lets every later surgery read it off the tape in one
pass, which keeps the composite linear-time.  For the same reason the scan puts `m` in front of
the word.

## The parse is stated in `Fin` form

`eccScaleAt` and `eccMsgAt` are written with `eccStarScaleRecognizer` and `eccStarMessage`, the
functions `eccStarParse` is built from, rather than with a separate list-level scan.  The chain
identity is then a statement about unary tags and lengths only, and needs no proof that a list
scan agrees with `Fin.find?`.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.VariableLength

noncomputable section

/-- Indexed lookup into a `List.ofFn` recovers the family. -/
theorem getD_ofFn_eq {n : ℕ} (f : Fin n → Bool) :
    (fun i : Fin n => (List.ofFn f).getD i.val false) = f := by
  funext i
  simp [List.getD_eq_getElem?_getD]

/-! ### Surgery 1: the quarter tag -/

/-- **Surgery 1.**  Prepend `t = |w| / 4` in unary, rejecting a word whose length is not a multiple
of four.  One counter tape: sweep the input keeping `|w| mod 4` in the finite control and laying one
mark per fourth cell, then emit the marks, the delimiter, and the word. -/
def eccQuarterWord (bits : List Bool) : List Bool :=
  if bits.length = 4 * (bits.length / 4) then
    bghsv2UnaryNat (bits.length / 4) ++ bits
  else []

/-! ### Surgery 2: the delimiter scan -/

/-- **Surgery 2** for a fixed padding parameter `t`: scan the odd track of the first half of `w`
for the first delimiter, at position `m`, and return `1^t 0 ++ 1^m 0 ++ w`; `[]` if there is no
delimiter. -/
def eccScaleAt (t : ℕ) (w : Fin (4 * t) → Bool) : List Bool :=
  match eccStarScaleRecognizer (bghsv2FirstHalf t w) with
  | none => []
  | some m => bghsv2UnaryNat t ++ (bghsv2UnaryNat m.val ++ List.ofFn w)

/-- **Surgery 2.**  `1^t 0 ++ w ↦ 1^t 0 ++ 1^m 0 ++ w`, where `m` is the least `i < t` with
`w[2i+1] = false`; the empty word when there is none, when `|w| ≠ 4t`, or when the input does not
start with a unary tag.  The tag is read into a counter that spends one mark per odd cell
visited, so the scan cannot run past the first half. -/
def eccScaleWord (v : List Bool) : List Bool :=
  match bghsv2DecodeUnary v with
  | none => []
  | some (t, rest) =>
      if rest.length = 4 * t then
        eccScaleAt t (fun i : Fin (4 * t) => rest.getD i.val false)
      else []

@[simp] theorem eccScaleWord_nil : eccScaleWord [] = [] := rfl

/-! ### Surgery 3: the fit test -/

/-- **Surgery 3.**  The identity on `1^t 0 ++ 1^m 0 ++ w` when `m + 1 + m ≤ t`, and the empty word
otherwise.  This is the `dite` of `eccStarParse`, and it is a comparison of two unary tags: spend
`2 * m + 1` marks of the first against the second. -/
def eccFitWord (v : List Bool) : List Bool :=
  match bghsv2DecodeUnary v with
  | none => []
  | some (t, r) =>
      match bghsv2DecodeUnary r with
      | none => []
      | some (m, _) => if m + 1 + m ≤ t then v else []

@[simp] theorem eccFitWord_nil : eccFitWord [] = [] := rfl

/-! ### Surgery 4: the message emission -/

/-- **Surgery 4** for fixed parameters `t` and `m`: keep the padding tag `1^t 0` and append the
message `eccStarMessage hmt` read off the first half of `w`. -/
def eccMsgAt (t m : ℕ) (hmt : m + 1 + m ≤ t) (w : Fin (4 * t) → Bool) : List Bool :=
  bghsv2UnaryNat t ++ List.ofFn (eccStarMessage hmt (bghsv2FirstHalf t w))

/-- **Surgery 4.**  `1^t 0 ++ 1^m 0 ++ w ↦ 1^t 0 ++ message`, where the message is cells
`2 * (m + 1 + j) + 1` of `w` for `j < m` (this is `eccStarMessage`); the empty word unless
`m + 1 + m ≤ t` and `|w| = 4t`.  The second tag is the counter that stops the strided read after
`m` bits. -/
def eccMsgWord (v : List Bool) : List Bool :=
  match bghsv2DecodeUnary v with
  | none => []
  | some (t, r) =>
      match bghsv2DecodeUnary r with
      | none => []
      | some (m, x) =>
          if hmt : m + 1 + m ≤ t then
            if x.length = 4 * t then
              eccMsgAt t m hmt (fun i : Fin (4 * t) => x.getD i.val false)
            else []
          else []

@[simp] theorem eccMsgWord_nil : eccMsgWord [] = [] := rfl

/-! ### The chain identity -/

/-- **The analysis pass is the composite of the four surgeries**:
`bghsv2EccRequestWord = eccMsgWord ∘ eccFitWord ∘ eccScaleWord ∘ eccQuarterWord` on every word.
A rejection at any surgery produces `[]`, and `[]` is a fixed point of the three later ones. -/
theorem bghsv2EccRequestWord_eq_chain :
    bghsv2EccRequestWord = eccMsgWord ∘ eccFitWord ∘ eccScaleWord ∘ eccQuarterWord := by
  funext bits
  show bghsv2EccRequestWord bits =
    eccMsgWord (eccFitWord (eccScaleWord (eccQuarterWord bits)))
  by_cases hdiv : bits.length = 4 * (bits.length / 4)
  · set t := bits.length / 4 with ht
    set w : Fin (4 * t) → Bool := fun i => bits.getD i.val false with hw
    have hlen : bits.length = 4 * t := hdiv
    have h1 : eccQuarterWord bits = bghsv2UnaryNat t ++ bits := by
      rw [eccQuarterWord, ite_eq_left hdiv]
    have h2 : eccScaleWord (bghsv2UnaryNat t ++ bits) = eccScaleAt t w := by
      rw [eccScaleWord, bghsv2DecodeUnary_unaryNat]
      simp only
      rw [ite_eq_left hlen]
    rw [h1, h2, bghsv2EccRequestWord, ite_eq_left hdiv]
    show bghsv2EccRequestAt t w = _
    rw [bghsv2EccRequestAt, eccScaleAt, eccStarParse]
    cases hrec : eccStarScaleRecognizer (bghsv2FirstHalf t w) with
    | none => simp
    | some m =>
        simp only
        by_cases hmt : m.val + 1 + m.val ≤ t
        · rw [dite_eq_left hmt]
          have h3 : eccFitWord (bghsv2UnaryNat t ++ (bghsv2UnaryNat m.val ++ List.ofFn w)) =
              bghsv2UnaryNat t ++ (bghsv2UnaryNat m.val ++ List.ofFn w) := by
            rw [eccFitWord, bghsv2DecodeUnary_unaryNat]
            simp only
            rw [bghsv2DecodeUnary_unaryNat]
            simp only
            rw [ite_eq_left hmt]
          rw [h3, eccMsgWord, bghsv2DecodeUnary_unaryNat]
          simp only
          rw [bghsv2DecodeUnary_unaryNat]
          simp only
          rw [dite_eq_left hmt, ite_eq_left (by simp : (List.ofFn w).length = 4 * t), eccMsgAt,
            getD_ofFn_eq]
        · rw [dite_eq_right hmt]
          have h3 : eccFitWord (bghsv2UnaryNat t ++ (bghsv2UnaryNat m.val ++ List.ofFn w)) =
              [] := by
            rw [eccFitWord, bghsv2DecodeUnary_unaryNat]
            simp only
            rw [bghsv2DecodeUnary_unaryNat]
            simp only
            rw [ite_eq_right hmt]
          rw [h3]
          simp
  · rw [bghsv2EccRequestWord, ite_eq_right hdiv, eccQuarterWord, ite_eq_right hdiv]
    simp

end

end
end PCP.BGHSV05
