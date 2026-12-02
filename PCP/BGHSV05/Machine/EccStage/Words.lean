import PCP.BGHSV05.Spec.ECC
import UniqueGames.DKKMS.WirePair

/-!
# The error-correcting-code step of the `M̂` normalizer as three word functions

In the proof of Theorem 2.5 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan (*Short PCPs
Verifiable in Polylogarithmic Time*), the machine `M̂` first checks that the first half of its
input is a padded codeword of the error-correcting code `bghsv2EccData` and extracts the encoded
message.  `bghsv2EccExtractExplicit` is that step as an explicit word function.
`PCP.BGHSV05.Machine.Hat.Control` shows that a fixed machine computes it in quasi-linear time,
under the hypothesis `EccStarQuasiLinearlyEncodable bghsv2EccData` that the code's encoder is
computed by a quasi-linear-time transducer.  The encoder appears because `eccStarRecognize`
recognizes the padded frame by re-encoding the message it parsed and comparing.

This file writes the step as a three-link pipeline

```
bits ↦ bghsv2EccRequestWord bits ↦ eccStarEncodeList D · ↦ wirePair · bits ↦ bghsv2EccCompareWord
```

and proves the pipeline identity `bghsv2EccExtractExplicit_factor` on *every* word, malformed ones
included.  Only the middle link, the encoder call, is not linear-time; the two outer links are
single left-to-right passes.

## The three links

* `bghsv2EccRequestWord` — the **analysis** pass.  It recovers `t = |bits| / 4`, scans the odd
  track of the first half for the first delimiter to get the scale `m` (this is
  `eccStarScaleRecognizer`), reads the `m` message bits off the odd data cells (this is
  `eccStarMessage`), and emits the encoder request `bghsv2UnaryNat t ++ message`.  On a word whose
  length is not a multiple of `4`, or whose first half carries no delimiter, or whose scale fails
  `m + 1 + m ≤ t`, it emits `[]`.

* `eccStarEncodeList D` — the **encoder**, supplied from outside.  On the request above it answers
  with the `2 * t`-bit codeword `List.ofFn (eccStarPadded D t m _ message)`, or `[]` when the scale
  is unpaddable at `t`.

* `bghsv2EccCompareWord` — the **comparison and emission** pass.  It is handed
  `wirePair codeword bits`, re-runs the (linear) analysis on `bits`, compares `codeword`
  against the first half of `bits`, and on success emits `bghsv2Frame message ++ bits`.

## Why the comparison is exactly `eccStarRecognize`

`eccStarRecognize D w` is, by definition, "`eccStarParse w` succeeds, its scale is paddable at `t`,
and `eccStarPadded` of the parsed message reproduces `w`".  The middle link produces exactly that
codeword, so list equality against `List.ofFn (bghsv2FirstHalf t w)` is the same test — with one
degenerate case: when the scale is *not* paddable the encoder answers `[]`, and `[]` must fail
the comparison.  It does, because a successful parse
produces a `scale : Fin t`, hence `0 < t`, hence a first half of positive length `2 * t`.

## The request length

`bghsv2Message_lt_eccStarLength` gives `m < eccStarLength D m ≤ t` on any word the parse accepts,
so the request `bghsv2UnaryNat t ++ message` has length `t + 1 + m ≤ 2 * t + 1`: linear in the
input length `4 * t`.  That is what turns the encoder's quasi-linear bound in *its* input length
into a quasi-linear bound in `t`.

## The analysed factorization

The three-link split above is correct but wasteful as a *machine* plan, because
`bghsv2EccCompareWord` is handed only the original word and so has to redo the whole analysis.
`PCP.BGHSV05.Machine.EccStage.SingleAnalysis` runs the analysis once instead
(`bghsv2EccExtractExplicit_factor_analysed`), and that is the factorization the machine follows.
Both factorizations use `eccStarRecognize_eq_decide_ofFn` from this module: the identification of
the comparison with the recognizer.
-/

namespace PCP.BGHSV05
section

open UniqueGames.DKKMS
open Codes.Spielman
open Codes.Spielman.VariableLength

noncomputable section

/-- A list of known length is the `List.ofFn` of its own indexed lookup. -/
theorem ofFn_getD_of_length {n : ℕ} {bits : List Bool} (h : bits.length = n) :
    List.ofFn (fun i : Fin n => bits.getD i.val false) = bits := by
  refine List.ext_getElem (by simp [h]) ?_
  intro k h₁ h₂
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

/-! ### The code-checking step and the encoder, as word functions -/

/-- The error-correcting-code step at a known padding parameter `t`: parse the scale and message
off the first half's delimiter and data tracks, re-encode and compare, and on success prepend the
recovered message as a self-delimiting frame to the word; otherwise `[]`. -/
def bghsv2EccExtractAt (t : ℕ) (w : Fin (4 * t) → Bool) : List Bool :=
  match eccStarParse (bghsv2FirstHalf t w) with
  | none => []
  | some parsed =>
      if eccStarRecognize bghsv2EccData (bghsv2FirstHalf t w) then
        bghsv2Frame (List.ofFn parsed.message) ++ List.ofFn w
      else []

/-- The error-correcting-code step of the `M̂` normalizer, written as explicit parsing: the padding
parameter is recovered as `|bits| / 4` and the divisibility is tested. -/
def bghsv2EccExtractExplicit (bits : List Bool) : List Bool :=
  if bits.length = 4 * (bits.length / 4) then
    bghsv2EccExtractAt (bits.length / 4) fun i => bits.getD i.val false
  else []

/-- The padded `eccStar` encoder of `D` as a plain word function: the request is the padding
parameter `t` in unary followed by the payload `u`, and the answer is the `2 * t`-bit padded
codeword `eccStarPadded D t |u| _ u` (the empty word on a malformed or unpaddable request).

The parameter `t` is tagged in unary so that the request length already dominates `t`; a
quasi-linear bound in the request length is then a quasi-linear bound in `t`. -/
def eccStarEncodeList (D : StrongRecursiveData) (bits : List Bool) : List Bool :=
  match bghsv2DecodeUnary bits with
  | none => []
  | some (t, u) =>
      if h : eccStarLength D u.length ≤ t then
        List.ofFn (eccStarPadded D t u.length h u.get)
      else []

/-! ### Link 1: the analysis pass -/

/-- The encoder request at a known padding parameter: the unary tag `1^t 0` followed by the parsed
message, or the empty word when the first half does not parse. -/
def bghsv2EccRequestAt (t : ℕ) (w : Fin (4 * t) → Bool) : List Bool :=
  match eccStarParse (bghsv2FirstHalf t w) with
  | none => []
  | some parsed => bghsv2UnaryNat t ++ List.ofFn parsed.message

/-- **Link 1.**  One left-to-right pass turns the input word into the encoder request: the
request `bghsv2EccRequestAt` at `t = |bits| / 4`, or `[]` when `4` does not divide `|bits|`. -/
def bghsv2EccRequestWord (bits : List Bool) : List Bool :=
  if bits.length = 4 * (bits.length / 4) then
    bghsv2EccRequestAt (bits.length / 4) fun i => bits.getD i.val false
  else []

/-! ### Link 3: the comparison and emission pass -/

/-- The comparison at a known padding parameter: the supplied codeword is tested against the first
half, and on success the parsed message is emitted as a self-delimiting frame in front of the
original word. -/
def bghsv2EccCompareAt (t : ℕ) (w : Fin (4 * t) → Bool) (code : List Bool) : List Bool :=
  match eccStarParse (bghsv2FirstHalf t w) with
  | none => []
  | some parsed =>
      if code = List.ofFn (bghsv2FirstHalf t w) then
        bghsv2Frame (List.ofFn parsed.message) ++ List.ofFn w
      else []

/-- **Link 3.**  The input is `wirePair codeword x`: split it, re-run the analysis on `x`,
compare, and emit (`bghsv2EccCompareAt` at `t = |x| / 4`); `[]` when the input is not a pair or
`4` does not divide `|x|`. -/
def bghsv2EccCompareWord (bits : List Bool) : List Bool :=
  match decodeWirePair? bits with
  | none => []
  | some (code, x) =>
      if x.length = 4 * (x.length / 4) then
        bghsv2EccCompareAt (x.length / 4) (fun i => x.getD i.val false) code
      else []

/-! ### The pipeline identity

The proof is by the parse of the first half.  On a failed parse all three of
`bghsv2EccExtractAt`, `bghsv2EccRequestAt` and `bghsv2EccCompareAt` answer `[]`, so the only real
content is the successful branch, where the comparison has to be identified with
`eccStarRecognize`. -/

/-- A successful parse forces a positive padding parameter: the recovered scale is a `Fin t`. -/
theorem eccStarParsed_pos {t : ℕ} (parsed : ECCStarParsed t) : 0 < t :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) parsed.scale.isLt

/-- The encoder, read off a unary-tagged request.  This is `eccStarEncodeList` with the unary
decoding step already performed. -/
theorem eccStarEncodeList_append (D : StrongRecursiveData) (t : ℕ) (v : List Bool) :
    eccStarEncodeList D (bghsv2UnaryNat t ++ v) =
      if h : eccStarLength D v.length ≤ t then
        List.ofFn (eccStarPadded D t v.length h v.get)
      else [] := by
  unfold eccStarEncodeList
  rw [bghsv2DecodeUnary_unaryNat]

/-- Transporting the padded codeword along an equality of message lengths.  The message length is
a *dependent index* of `eccStarPadded`, so the two sides are not definitionally equal even when
the lengths agree propositionally. -/
theorem eccStarPadded_ofFn_cast {D : StrongRecursiveData} {t a b : ℕ} (hab : a = b)
    (f : Fin a → Bool) (g : Fin b → Bool) (hfg : ∀ i : Fin a, f i = g (Fin.cast hab i))
    (h : eccStarLength D a ≤ t) (h' : eccStarLength D b ≤ t) :
    List.ofFn (eccStarPadded D t a h f) = List.ofFn (eccStarPadded D t b h' g) := by
  subst hab
  have hf : f = g := funext fun i => by simpa using hfg i
  subst hf
  rfl

/-- The encoder's answer on the request built from a parsed message. -/
theorem eccStarEncodeList_request (D : StrongRecursiveData) {m : ℕ} (t : ℕ)
    (u : Fin m → Bool) :
    eccStarEncodeList D (bghsv2UnaryNat t ++ List.ofFn u) =
      if hL : eccStarLength D m ≤ t then List.ofFn (eccStarPadded D t m hL u) else [] := by
  rw [eccStarEncodeList_append]
  have hlen : (List.ofFn u).length = m := by simp
  by_cases hL : eccStarLength D m ≤ t
  · rw [dite_eq_left (by rw [hlen]; exact hL), dite_eq_left hL]
    refine eccStarPadded_ofFn_cast hlen _ _ (fun i => ?_) _ _
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    rfl
  · rw [dite_eq_right (by rw [hlen]; exact hL), dite_eq_right hL]

/-- **The comparison *is* the recognizer.**  On a word whose parse succeeds, testing the encoder's
answer against the word is the same Boolean as `eccStarRecognize`.

The degenerate branch is the reason this needs a proof rather than a `simp`: when the parsed scale
is not paddable at `t` the encoder answers the *empty* word, and the empty word has to fail the
comparison.  It does, because a successful parse produces a `scale : Fin t`, so `0 < t` and the
word has positive length `2 * t`. -/
theorem eccStarRecognize_eq_decide_ofFn {t : ℕ} {w : Fin (2 * t) → Bool}
    {parsed : ECCStarParsed t} (hp : eccStarParse w = some parsed) :
    eccStarRecognize bghsv2EccData w =
      decide ((if hL : eccStarLength bghsv2EccData parsed.scale.val ≤ t then
          List.ofFn (eccStarPadded bghsv2EccData t parsed.scale.val hL parsed.message)
        else []) = List.ofFn w) := by
  have hpos : 0 < t := eccStarParsed_pos parsed
  unfold eccStarRecognize
  rw [hp]
  simp only
  by_cases hL : eccStarLength bghsv2EccData parsed.scale.val ≤ t
  · rw [dite_eq_left hL, dite_eq_left hL]
    by_cases heq : w = eccStarPadded bghsv2EccData t parsed.scale.val hL parsed.message
    · rw [heq]
      simp [eccStarWordEqual_eq_true_iff]
    · have h1 : eccStarWordEqual w
          (eccStarPadded bghsv2EccData t parsed.scale.val hL parsed.message) = false := by
        by_contra hc
        exact heq ((eccStarWordEqual_eq_true_iff _ _).mp (by simpa using hc))
      have h2 : ¬ (List.ofFn (eccStarPadded bghsv2EccData t parsed.scale.val hL parsed.message) =
          List.ofFn w) := fun hc => heq (List.ofFn_injective hc).symm
      simp [h1, h2]
  · rw [dite_eq_right hL, dite_eq_right hL]
    have hne : ¬ (([] : List Bool) = List.ofFn w) := by
      intro hc
      have hlen := congrArg List.length hc
      simp at hlen
      omega
    simp [hne]

/-- **The pipeline identity.**  `bghsv2EccExtractExplicit` is the analysis pass, the encoder, and
the comparison pass, chained through `wirePair` so that the last link still sees the
original word. -/
theorem bghsv2EccExtractExplicit_factor :
    bghsv2EccExtractExplicit = fun bits =>
      bghsv2EccCompareWord
        (wirePair (eccStarEncodeList bghsv2EccData (bghsv2EccRequestWord bits)) bits) := by
  funext bits
  set t := bits.length / 4 with ht
  set w : Fin (4 * t) → Bool := fun i => bits.getD i.val false with hw
  show bghsv2EccExtractExplicit bits = _
  unfold bghsv2EccCompareWord
  rw [decodeWirePair?_wirePair]
  simp only [bghsv2EccExtractExplicit, bghsv2EccRequestWord]
  by_cases hdiv : bits.length = 4 * (bits.length / 4)
  · rw [ite_eq_left hdiv, ite_eq_left hdiv, ite_eq_left hdiv]
    show bghsv2EccExtractAt t w =
      bghsv2EccCompareAt t w (eccStarEncodeList bghsv2EccData (bghsv2EccRequestAt t w))
    unfold bghsv2EccExtractAt bghsv2EccCompareAt bghsv2EccRequestAt
    cases hp : eccStarParse (bghsv2FirstHalf t w) with
    | none => simp
    | some parsed =>
        simp only
        rw [eccStarEncodeList_request bghsv2EccData t parsed.message]
        have hpos : 0 < t := eccStarParsed_pos parsed
        have hrec : eccStarRecognize bghsv2EccData (bghsv2FirstHalf t w) =
            decide ((if hL : eccStarLength bghsv2EccData parsed.scale.val ≤ t then
                List.ofFn (eccStarPadded bghsv2EccData t parsed.scale.val hL parsed.message)
              else []) = List.ofFn (bghsv2FirstHalf t w)) := by
          unfold eccStarRecognize
          rw [hp]
          simp only
          by_cases hL : eccStarLength bghsv2EccData parsed.scale.val ≤ t
          · rw [dite_eq_left hL, dite_eq_left hL]
            by_cases heq : bghsv2FirstHalf t w =
                eccStarPadded bghsv2EccData t parsed.scale.val hL parsed.message
            · rw [heq]
              simp [eccStarWordEqual_eq_true_iff]
            · have h1 : eccStarWordEqual (bghsv2FirstHalf t w)
                  (eccStarPadded bghsv2EccData t parsed.scale.val hL parsed.message) = false := by
                by_contra hc
                exact heq ((eccStarWordEqual_eq_true_iff _ _).mp (by simpa using hc))
              have h2 : ¬ (List.ofFn
                  (eccStarPadded bghsv2EccData t parsed.scale.val hL parsed.message) =
                    List.ofFn (bghsv2FirstHalf t w)) := by
                intro hc
                exact heq (List.ofFn_injective hc).symm
              simp [h1, h2]
          · rw [dite_eq_right hL, dite_eq_right hL]
            have hlen : (List.ofFn (bghsv2FirstHalf t w)).length = 2 * t := by simp
            have : ¬ (([] : List Bool) = List.ofFn (bghsv2FirstHalf t w)) := by
              intro hc
              have := congrArg List.length hc
              simp [hlen] at this
              omega
            simp [this]
        rw [hrec]
        by_cases hcmp : (if hL : eccStarLength bghsv2EccData parsed.scale.val ≤ t then
              List.ofFn (eccStarPadded bghsv2EccData t parsed.scale.val hL parsed.message)
            else []) = List.ofFn (bghsv2FirstHalf t w)
        · simp [hcmp]
        · simp [hcmp]
  · rw [ite_eq_right hdiv, ite_eq_right hdiv]

end

end
end PCP.BGHSV05
