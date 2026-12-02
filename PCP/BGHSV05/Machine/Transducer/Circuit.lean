import PCP.BGHSV05.Spec.ECC
import PCP.BGHSV05.Circuit.Depth

/-!
# Layered straight-line programs and their request encoding

This file sets up the list-level semantics of the circuit evaluator used for the error-correcting
encoder `eccStar` in the formalization of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan,
*Short PCPs Verifiable in Polylogarithmic Time*. The encoder is a circuit: `eccStarData D m u`
evaluates `spielmanSystematicCircuit D (dyadicScale m)`. This file defines layered
straight-line programs, their binary request encoding and its decoder, the list-level layer loop
with its amortization potential, and converts a `SharedBinaryEncoderCircuit` into a layered
program (`exists_layeredProgram_of_circuit`). The multitape evaluator itself is
`exists_layeredEvalTM` in `PCP.BGHSV05.Machine.LayeredEval.Evaluator`.

## Layered evaluation and its cost

Fetching each gate's arguments by a separate scan of a width-`W` value tape can cost
`O(S * W)` over `S` gates. For linear-size circuits with comparable width, this quadratic
bound exceeds the quasilinear time bound `bghsv2HatBudget`.

A layer instead gathers all its arguments together: sort requests by source index, merge
against the previous value vector, and restore gate order. The machine implementation uses
LSD radix sweeps on fixed-width records. Summed over the layers, the resulting evaluation
bound is `O(l * log² l)` in the encoded input length `l`.

## Related results

`exists_layeredProgram_of_circuit` relates layered evaluation to circuit evaluation.
`spielmanSystematicCircuit_depth_le` (in `PCP.BGHSV05.Circuit.Depth`) bounds the encoder's depth
by `circuitDepth D.base + (Nat.log2 N + 1) * spielmanLevelDepth D + 1`.

The request encoding is related to decoding by `bghsv2DecodeNatFrame_eq_some_iff`.
The modules `PCP.BGHSV05.Machine.LayeredEval.SortedGather`, `.Gather` and `.Merged` establish the
gather operation's list and serialized-record semantics, `.BodyChain` composes the layer
machines, and `.Cost` bounds the outer loop. `exists_layeredEvalTM` gives the evaluator and its
time bound, and `layeredEvalTM_within_budget` places that bound inside `bghsv2HatBudget`.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.VariableLength

noncomputable section

/-! ### 1. Layered straight-line programs -/

/-- One gate of a layered straight-line program.  Every argument is a position in the *previous*
layer's value vector; positions past its end read as `false`. -/
inductive LayerGate
  | /-- A constant. -/ const : Bool → LayerGate
  | /-- Copy a previous-layer value forward. -/ copy : ℕ → LayerGate
  | /-- Negate a previous-layer value. -/ neg : ℕ → LayerGate
  | /-- Conjunction of two previous-layer values. -/ conj : ℕ → ℕ → LayerGate
  | /-- Exclusive or of two previous-layer values. -/ excl : ℕ → ℕ → LayerGate
  deriving DecidableEq, Inhabited

/-- Evaluate a gate against the previous layer's value vector. -/
def LayerGate.eval (prev : List Bool) : LayerGate → Bool
  | .const b => b
  | .copy i => prev.getD i false
  | .neg i => !(prev.getD i false)
  | .conj i j => (prev.getD i false) && (prev.getD j false)
  | .excl i j => (prev.getD i false) ^^ (prev.getD j false)

/-- A layered straight-line program: a list of layers, each a list of gates.  Layer `k`'s gates
read layer `k-1`'s values; the input word is layer `0`'s value vector. -/
abbrev LayeredProgram := List (List LayerGate)

/-- Evaluate a layered program on an input word, layer by layer. -/
def LayeredProgram.eval : LayeredProgram → List Bool → List Bool
  | [], x => x
  | layer :: rest, x => LayeredProgram.eval rest (layer.map (LayerGate.eval x))

/-- The number of layers. -/
def LayeredProgram.depth (P : LayeredProgram) : ℕ := P.length

/-- The total number of gates. -/
def LayeredProgram.size (P : LayeredProgram) : ℕ := (P.map List.length).sum

@[simp] theorem LayeredProgram.eval_nil (x : List Bool) :
    LayeredProgram.eval [] x = x := rfl

@[simp] theorem LayeredProgram.eval_cons (layer : List LayerGate) (rest : LayeredProgram)
    (x : List Bool) :
    LayeredProgram.eval (layer :: rest) x =
      LayeredProgram.eval rest (layer.map (LayerGate.eval x)) := rfl

/-! ### 2. The request encoding

A machine receives the program on its tape, so the program is encoded as a word.  Every field
is a `bghsv2Frame`d canonical `Computability.encodeNat`, which is `O(log n)` bits per field and
whose decoder is exact (`bghsv2DecodeNatFrame_eq_some_iff`); gate arguments are binary, since a
unary index would make the encoding of a width-`W` layer quadratic. -/

/-- One `bghsv2Frame`d canonical binary numeral. -/
def natField (n : ℕ) : List Bool := bghsv2Frame (Computability.encodeNat n)

theorem decode_natField (n : ℕ) (tail : List Bool) :
    bghsv2DecodeNatFrame (natField n ++ tail) = some (n, tail) :=
  bghsv2DecodeNatFrame_eq_some_iff.mpr rfl

/-- Every framed field is at least one bit long, so the encoding never undercharges. -/
theorem one_le_length_natField (n : ℕ) : 1 ≤ (natField n).length := by
  simp only [natField, bghsv2Frame, bghsv2UnaryNat, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

/-- Every gate is encoded as three numeric fields: a tag and two arguments (unused arguments are
`0`), so the decoder needs no case analysis before reading them. -/
def LayerGate.encode : LayerGate → List Bool
  | .const b => natField 0 ++ natField (cond b 1 0) ++ natField 0
  | .copy i => natField 1 ++ natField i ++ natField 0
  | .neg i => natField 2 ++ natField i ++ natField 0
  | .conj i j => natField 3 ++ natField i ++ natField j
  | .excl i j => natField 4 ++ natField i ++ natField j

/-- The three numerals a gate's encoding writes down, in order.  A layer's encoding is the
concatenation of the `natField`s of these (`gates_flatten_eq_fields`). -/
def LayerGate.fields : LayerGate → List ℕ
  | .const b => [0, cond b 1 0, 0]
  | .copy i => [1, i, 0]
  | .neg i => [2, i, 0]
  | .conj i j => [3, i, j]
  | .excl i j => [4, i, j]

theorem LayerGate.encode_eq_fields (g : LayerGate) :
    g.encode = (g.fields.map natField).flatten := by
  cases g <;> simp [LayerGate.encode, LayerGate.fields, List.append_assoc]

/-- The numerals a whole layer's gate encodings write down. -/
def layerFields (gs : List LayerGate) : List ℕ := (gs.map LayerGate.fields).flatten

/-- A layer's gate encodings are the concatenation of the framed numerals `layerFields gs`. -/
theorem gates_flatten_eq_fields (gs : List LayerGate) :
    (gs.map LayerGate.encode).flatten = ((layerFields gs).map natField).flatten := by
  induction gs with
  | nil => simp [layerFields]
  | cons g gs ih =>
      simp only [List.map_cons, List.flatten_cons, layerFields, List.map_append,
        List.flatten_append, ih, LayerGate.encode_eq_fields]

/-- Rebuild a gate from its three fields; out-of-range tags are read as the constant `false`. -/
def gateOfFields (tag a b : ℕ) : LayerGate :=
  match tag with
  | 0 => .const (a == 1)
  | 1 => .copy a
  | 2 => .neg a
  | 3 => .conj a b
  | _ => .excl a b

/-- Decode one gate, returning the unconsumed suffix. -/
def decodeGate (bits : List Bool) : Option (LayerGate × List Bool) :=
  match bghsv2DecodeNatFrame bits with
  | none => none
  | some (tag, r₁) =>
      match bghsv2DecodeNatFrame r₁ with
      | none => none
      | some (a, r₂) =>
          match bghsv2DecodeNatFrame r₂ with
          | none => none
          | some (b, r₃) =>
              if tag ≤ 4 then some (gateOfFields tag a b, r₃) else none

theorem decodeGate_encode (g : LayerGate) (tail : List Bool) :
    decodeGate (g.encode ++ tail) = some (g, tail) := by
  cases g with
  | const b =>
      cases b <;>
        simp [decodeGate, LayerGate.encode, gateOfFields, List.append_assoc, decode_natField]
  | copy i =>
      simp [decodeGate, LayerGate.encode, gateOfFields, List.append_assoc, decode_natField]
  | neg i =>
      simp [decodeGate, LayerGate.encode, gateOfFields, List.append_assoc, decode_natField]
  | conj i j =>
      simp [decodeGate, LayerGate.encode, gateOfFields, List.append_assoc, decode_natField]
  | excl i j =>
      simp [decodeGate, LayerGate.encode, gateOfFields, List.append_assoc, decode_natField]

/-! #### Terminator fields, and why they are non-canonical

A layer is its gates followed by `layerTerm`, and the program is its layers followed by
`progTerm`.  No decoder has to know a count in advance: it reads fields until it meets a
terminator, so a single field-copying scan can parse a whole request.  A binary count would have
to be converted to unary before it could drive a loop, and a length-`L` request may declare a
count near `2 ^ (L / 2)`, so the conversion would need a cap and an abort.

The two terminators are frames whose payloads are non-canonical: `Computability.encodeNat` never
ends in `false` unless it is empty, so `bghsv2DecodeNatFrame`, and hence `decodeGate`, rejects
both without a tag test.  Reserving the tags `5` and `6` instead would make the request scanner
more expensive.  A scanner that must recognize a terminator before it copies any of its bits has
to buffer the bits it cannot yet classify:

    natField 0 = F                  natField 4 = T T T F F F T
    natField 1 = T F T              layerTerm  = T F F
    natField 2 = T T F F T          progTerm   = T T F T F
    natField 3 = T T F T T

`natField 5 = T T T F T F T` shares the four-bit prefix `T T T F` with `natField 4`, so a reserved
tag `5` would need five bits of buffer.  `layerTerm = T F F` separates from every gate tag
within three (`F` ⇒ tag `0`; `T T` ⇒ a header of length `≥ 2`, hence a tag `≥ 2`;
`T F T` ⇒ tag `1`; `T F F` ⇒ the terminator), and the layer-peeling machine
(`PCP.BGHSV05.Machine.LayeredEval.Peel`) scans for exactly this.

The terminators fit the per-field length bound, because `layerTerm.length = 3` and
`progTerm.length = 5` are both `≤ 7 = natFieldWidth 4 ≤ natFieldWidth M` whenever `4 ≤ M`
(`natFieldWidth` is in `PCP.BGHSV05.Machine.Request.Size`).  Gates are encoded by
`LayerGate.encode` alone, so the emit, fetch and apply passes, which read
`(layer.map LayerGate.encode).flatten`, never see the terminators. -/

/-- The layer terminator, `T F F`.  Its payload `[false]` is not a canonical numeral. -/
def layerTerm : List Bool := bghsv2Frame [false]

/-- The program terminator, `T T F T F`.  Its payload `[true, false]` is not a canonical
numeral. -/
def progTerm : List Bool := bghsv2Frame [true, false]

@[simp] theorem length_layerTerm : layerTerm.length = 3 := rfl

@[simp] theorem length_progTerm : progTerm.length = 5 := rfl

theorem layerTerm_ne_progTerm_payload : ([false] : List Bool) ≠ [true, false] := by decide

theorem decodeFrame_layerTerm (tail : List Bool) :
    bghsv2DecodeFrame (layerTerm ++ tail) = some ([false], tail) :=
  bghsv2DecodeFrame_append _ _

theorem decodeFrame_progTerm (tail : List Bool) :
    bghsv2DecodeFrame (progTerm ++ tail) = some ([true, false], tail) :=
  bghsv2DecodeFrame_append _ _

/-- The layer terminator does not decode as a numeral, so `decodeGate` rejects it without a tag
test. -/
theorem decodeNatFrame_layerTerm (tail : List Bool) :
    bghsv2DecodeNatFrame (layerTerm ++ tail) = none := by
  rw [bghsv2DecodeNatFrame, decodeFrame_layerTerm]
  simp only []
  rw [ite_eq_right (by decide)]

/-- The program terminator does not decode as a numeral. -/
theorem decodeNatFrame_progTerm (tail : List Bool) :
    bghsv2DecodeNatFrame (progTerm ++ tail) = none := by
  rw [bghsv2DecodeNatFrame, decodeFrame_progTerm]
  simp only []
  rw [ite_eq_right (by decide)]

/-! ##### Three bits separate the layer terminator from every numeral

The layer-peeling machine's classifier relies on this, and it is why `layerTerm` is
`bghsv2Frame [false]` and not a reserved tag.  A canonical numeral is empty or ends in `true`, so a
one-bit payload is `[true]` and `natField 1 = T F T`; every other field is `F` or opens `T T`. -/

theorem encodePosNum_ne_nil (p : PosNum) : Computability.encodePosNum p ≠ [] := by
  cases p <;> simp [Computability.encodePosNum]

theorem encodePosNum_ne_singleton_false (p : PosNum) :
    Computability.encodePosNum p ≠ [false] := by
  cases p with
  | one => simp [Computability.encodePosNum]
  | bit0 p => simpa [Computability.encodePosNum] using encodePosNum_ne_nil p
  | bit1 p => simp [Computability.encodePosNum]

/-- A canonical numeral is never `[false]`, the layer terminator's payload.  This lets the
classifier tell a field from the terminator. -/
theorem encodeNat_ne_singleton_false (k : ℕ) : Computability.encodeNat k ≠ [false] := by
  cases hk : (k : Num) with
  | zero => rw [Computability.encodeNat, hk]; simp [Computability.encodeNum]
  | pos p =>
      rw [Computability.encodeNat, hk]
      simpa [Computability.encodeNum] using encodePosNum_ne_singleton_false p

/-- A one-bit canonical numeral is `[true]`. -/
theorem encodeNat_eq_of_length_one {k : ℕ} (h : (Computability.encodeNat k).length = 1) :
    Computability.encodeNat k = [true] := by
  cases hk : (k : Num) with
  | zero => rw [Computability.encodeNat, hk] at h; simp [Computability.encodeNum] at h
  | pos p =>
      rw [Computability.encodeNat, hk] at h ⊢
      simp only [Computability.encodeNum] at h ⊢
      match hp : Computability.encodePosNum p, h with
      | [b], _ =>
          cases b
          · exact absurd hp (encodePosNum_ne_singleton_false p)
          · rfl

/-- Every framed numeral is `[false]`, or `[true, false, true]`, or opens with two `true`s; the
layer terminator `layerTerm = [true, false, false]` is none of the three. -/
theorem natField_cases (k : ℕ) :
    natField k = [false] ∨ natField k = [true, false, true] ∨
      ∃ r, natField k = true :: true :: r := by
  set p := Computability.encodeNat k with hp
  match hlen : p.length with
  | 0 =>
      left
      have : p = [] := List.eq_nil_of_length_eq_zero hlen
      simp [natField, ← hp, this, bghsv2Frame, bghsv2UnaryNat]
  | 1 =>
      right; left
      have : p = [true] := encodeNat_eq_of_length_one (by rw [← hp]; exact hlen)
      simp [natField, ← hp, this, bghsv2Frame, bghsv2UnaryNat]
  | (j + 2) =>
      right; right
      refine ⟨List.replicate j true ++ [false] ++ p, ?_⟩
      simp only [natField, ← hp, bghsv2Frame, bghsv2UnaryNat, hlen]
      simp [List.replicate_succ, List.append_assoc]

theorem layerTerm_eq : layerTerm = [true, false, false] := rfl

theorem progTerm_eq : progTerm = [true, true, false, true, false] := rfl

/-- A framed field is never empty, so decoding one strictly shortens the word.  This makes the
terminator-driven decoders below terminate. -/
theorem length_lt_of_decodeFrame {bits p rest : List Bool}
    (h : bghsv2DecodeFrame bits = some (p, rest)) : rest.length < bits.length := by
  have he : bits = bghsv2Frame p ++ rest := bghsv2DecodeFrame_eq_some_iff.mp h
  have h2 : bits.length = (bghsv2Frame p).length + rest.length := by rw [he]; simp
  have h1 : 1 ≤ (bghsv2Frame p).length := by
    simp only [bghsv2Frame, bghsv2UnaryNat, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    omega
  omega

/-- A framed numeral is never empty either. -/
theorem length_lt_of_decodeNatFrame {bits : List Bool} {k : ℕ} {rest : List Bool}
    (h : bghsv2DecodeNatFrame bits = some (k, rest)) : rest.length < bits.length := by
  have he : bits = natField k ++ rest := bghsv2DecodeNatFrame_eq_some_iff.mp h
  have h1 := one_le_length_natField k
  have h2 : bits.length = (natField k).length + rest.length := by rw [he]; simp
  omega

/-- Decoding one gate strictly shortens the word: it consumes three framed fields. -/
theorem length_lt_of_decodeGate {bits : List Bool} {g : LayerGate} {rest : List Bool}
    (h : decodeGate bits = some (g, rest)) : rest.length < bits.length := by
  unfold decodeGate at h
  split at h
  · exact absurd h (by simp)
  · rename_i tag r₁ h1
    split at h
    · exact absurd h (by simp)
    · rename_i a r₂ h2
      split at h
      · exact absurd h (by simp)
      · rename_i b r₃ h3
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          have t1 := length_lt_of_decodeNatFrame h1
          have t2 := length_lt_of_decodeNatFrame h2
          have t3 := length_lt_of_decodeNatFrame h3
          omega
        · exact absurd h (by simp)

/-- The tag `LayerGate.encode` writes in a gate's first field. -/
def LayerGate.tag : LayerGate → ℕ
  | .const _ => 0
  | .copy _ => 1
  | .neg _ => 2
  | .conj _ _ => 3
  | .excl _ _ => 4

theorem LayerGate.tag_le (g : LayerGate) : g.tag ≤ 4 := by
  cases g <;> simp [LayerGate.tag]

/-- A gate's encoding announces its own tag, which is never a sentinel. -/
theorem decodeNatFrame_encode_tag (g : LayerGate) (tail : List Bool) :
    ∃ r, bghsv2DecodeNatFrame (g.encode ++ tail) = some (g.tag, r) := by
  cases g <;>
    · simp only [LayerGate.encode, LayerGate.tag, List.append_assoc]
      exact ⟨_, decode_natField _ _⟩

/-- A gate's encoding opens with the *raw frame* of its tag's numeral. -/
theorem decodeFrame_encode_tag (g : LayerGate) (tail : List Bool) :
    ∃ r, bghsv2DecodeFrame (g.encode ++ tail) =
      some (Computability.encodeNat g.tag, r) := by
  cases g <;>
    · simp only [LayerGate.encode, LayerGate.tag, List.append_assoc, natField]
      exact ⟨_, bghsv2DecodeFrame_append _ _⟩

/-- No gate's tag numeral is the layer terminator's payload `[false]`. -/
theorem encodeNat_tag_ne_layerPayload (g : LayerGate) :
    Computability.encodeNat g.tag ≠ [false] := by
  cases g <;> simp [LayerGate.tag] <;> decide

/-- No gate's tag numeral is the program terminator's payload `[true, false]`. -/
theorem encodeNat_tag_ne_progPayload (g : LayerGate) :
    Computability.encodeNat g.tag ≠ [true, false] := by
  cases g <;> simp [LayerGate.tag] <;> decide

/-- A layer is its gates followed by the layer terminator. -/
def encodeLayer (gs : List LayerGate) : List Bool :=
  (gs.map LayerGate.encode).flatten ++ layerTerm

/-- Decode gates until the layer terminator. -/
def decodeGates (bits : List Bool) : Option (List LayerGate × List Bool) :=
  match bghsv2DecodeFrame bits with
  | none => none
  | some (p, r₁) =>
      if p = [false] then some ([], r₁)
      else
        match decodeGate bits with
        | none => none
        | some (g, rest) =>
            if rest.length < bits.length then
              match decodeGates rest with
              | none => none
              | some (gs, rest') => some (g :: gs, rest')
            else none
  termination_by bits.length
  decreasing_by
    omega

/-- A word whose first field is unreadable decodes to nothing. -/
theorem decodeGates_frame_none {bits : List Bool} (h1 : bghsv2DecodeFrame bits = none) :
    decodeGates bits = none := by
  rw [decodeGates]; simp only [h1]

/-- The layer terminator ends the layer. -/
theorem decodeGates_term {bits r₁ : List Bool}
    (h1 : bghsv2DecodeFrame bits = some ([false], r₁)) :
    decodeGates bits = some ([], r₁) := by
  rw [decodeGates]; simp only [h1, ↓reduceIte]

/-- Unfolding `decodeGates` on a word whose first field is not the layer terminator and whose
first gate decodes: the result is that gate consed onto the decoding of the rest. -/
theorem decodeGates_gate {bits : List Bool} {p : List Bool} {r₁ : List Bool}
    (h1 : bghsv2DecodeFrame bits = some (p, r₁)) (h5 : p ≠ [false])
    {g : LayerGate} {rest : List Bool} (hg : decodeGate bits = some (g, rest)) :
    decodeGates bits =
      match decodeGates rest with
      | none => none
      | some (gs, rest') => some (g :: gs, rest') := by
  rw [decodeGates]
  simp only [h1, ite_eq_right h5, hg, ite_eq_left (length_lt_of_decodeGate hg)]

/-- A word whose first field is not the terminator but whose gate is unreadable decodes to
nothing. -/
theorem decodeGates_gate_none {bits : List Bool} {p : List Bool} {r₁ : List Bool}
    (h1 : bghsv2DecodeFrame bits = some (p, r₁)) (h5 : p ≠ [false])
    (hg : decodeGate bits = none) : decodeGates bits = none := by
  rw [decodeGates]
  simp only [h1, ite_eq_right h5, hg]

theorem decodeGates_append (gs : List LayerGate) (tail : List Bool) :
    decodeGates ((gs.map LayerGate.encode).flatten ++ layerTerm ++ tail) = some (gs, tail) := by
  induction gs with
  | nil =>
      refine decodeGates_term ?_
      simpa using decodeFrame_layerTerm tail
  | cons g gs ih =>
      obtain ⟨r, hr⟩ :=
        decodeFrame_encode_tag g ((gs.map LayerGate.encode).flatten ++ layerTerm ++ tail)
      have hassoc : (((g :: gs).map LayerGate.encode).flatten ++ layerTerm ++ tail) =
          g.encode ++ ((gs.map LayerGate.encode).flatten ++ layerTerm ++ tail) := by
        simp [List.append_assoc]
      rw [hassoc, decodeGates_gate hr (encodeNat_tag_ne_layerPayload g)
        (decodeGate_encode g ((gs.map LayerGate.encode).flatten ++ layerTerm ++ tail)), ih]

/-- Decode one layer: its gates, up to the terminator. -/
def decodeLayer (bits : List Bool) : Option (List LayerGate × List Bool) := decodeGates bits

theorem decodeLayer_encode (gs : List LayerGate) (tail : List Bool) :
    decodeLayer (encodeLayer gs ++ tail) = some (gs, tail) := by
  rw [decodeLayer, encodeLayer]
  exact decodeGates_append gs tail

/-- A layer's encoding never opens with the program terminator. -/
theorem decodeFrame_encodeLayer (l : List LayerGate) (tail : List Bool) :
    ∃ p r, p ≠ [true, false] ∧ bghsv2DecodeFrame (encodeLayer l ++ tail) = some (p, r) := by
  cases l with
  | nil =>
      exact ⟨[false], tail, by decide, by
        simpa [encodeLayer] using decodeFrame_layerTerm tail⟩
  | cons g gs =>
      obtain ⟨r, hr⟩ :=
        decodeFrame_encode_tag g ((gs.map LayerGate.encode).flatten ++ layerTerm ++ tail)
      refine ⟨Computability.encodeNat g.tag, r, encodeNat_tag_ne_progPayload g, ?_⟩
      have hassoc : (encodeLayer (g :: gs) ++ tail) =
          g.encode ++ ((gs.map LayerGate.encode).flatten ++ layerTerm ++ tail) := by
        simp [encodeLayer, List.append_assoc]
      rw [hassoc]; exact hr

/-- Decoding a layer strictly shortens the word, since the terminator field is always consumed.
This makes the layer loop below well founded. -/
theorem length_lt_of_decodeGates :
    ∀ {bits : List Bool} {gs : List LayerGate} {rest : List Bool},
      decodeGates bits = some (gs, rest) → rest.length < bits.length := by
  intro bits
  induction bits using decodeGates.induct with
  | case1 bits h1 => intro gs rest h; rw [decodeGates_frame_none h1] at h; exact absurd h (by simp)
  | case2 bits r₁ h1 =>
      intro gs rest h
      rw [decodeGates_term h1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact length_lt_of_decodeFrame h1
  | case3 bits tag r₁ h1 h5 hg =>
      intro gs rest h; rw [decodeGates_gate_none h1 h5 hg] at h; exact absurd h (by simp)
  | case4 bits tag r₁ h1 h5 g r hg _hlt hrec _ih =>
      intro gs rest h
      rw [decodeGates_gate h1 h5 hg, hrec] at h; exact absurd h (by simp)
  | case5 bits tag r₁ h1 h5 g r hg _hlt gs' r' hrec ih =>
      intro gs rest h
      rw [decodeGates_gate h1 h5 hg, hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have h2 := ih hrec
      have h3 := length_lt_of_decodeGate hg
      omega
  | case6 bits tag r₁ h1 h5 g r hg hlt => exact absurd (length_lt_of_decodeGate hg) hlt

/-- A program is its layers followed by the program terminator `progTerm`, and the request is a
program followed by the input word. -/
def encodeRequest (P : LayeredProgram) (x : List Bool) : List Bool :=
  (P.map encodeLayer).flatten ++ progTerm ++ x

/-- Decode layers until the program terminator. -/
def decodeLayers (bits : List Bool) : Option (LayeredProgram × List Bool) :=
  match bghsv2DecodeFrame bits with
  | none => none
  | some (p, r₁) =>
      if p = [true, false] then some ([], r₁)
      else
        match decodeGates bits with
        | none => none
        | some (l, rest) =>
            if rest.length < bits.length then
              match decodeLayers rest with
              | none => none
              | some (ls, rest') => some (l :: ls, rest')
            else none
  termination_by bits.length
  decreasing_by
    omega

theorem decodeLayers_frame_none {bits : List Bool} (h1 : bghsv2DecodeFrame bits = none) :
    decodeLayers bits = none := by
  rw [decodeLayers]; simp only [h1]

/-- The program terminator ends the program. -/
theorem decodeLayers_term {bits r₁ : List Bool}
    (h1 : bghsv2DecodeFrame bits = some ([true, false], r₁)) :
    decodeLayers bits = some ([], r₁) := by
  rw [decodeLayers]; simp only [h1, ↓reduceIte]

/-- Unfolding `decodeLayers` on a word whose first field is not the program terminator and whose
first layer decodes: the result is that layer consed onto the decoding of the rest. -/
theorem decodeLayers_layer {bits : List Bool} {p : List Bool} {r₁ : List Bool}
    (h1 : bghsv2DecodeFrame bits = some (p, r₁)) (h6 : p ≠ [true, false])
    {l : List LayerGate} {rest : List Bool} (hl : decodeGates bits = some (l, rest)) :
    decodeLayers bits =
      match decodeLayers rest with
      | none => none
      | some (ls, rest') => some (l :: ls, rest') := by
  rw [decodeLayers]
  simp only [h1, ite_eq_right h6, hl, ite_eq_left (length_lt_of_decodeGates hl)]

theorem decodeLayers_layer_none {bits : List Bool} {p : List Bool} {r₁ : List Bool}
    (h1 : bghsv2DecodeFrame bits = some (p, r₁)) (h6 : p ≠ [true, false])
    (hl : decodeGates bits = none) : decodeLayers bits = none := by
  rw [decodeLayers]
  simp only [h1, ite_eq_right h6, hl]

theorem decodeLayers_append (P : LayeredProgram) (tail : List Bool) :
    decodeLayers ((P.map encodeLayer).flatten ++ progTerm ++ tail) = some (P, tail) := by
  induction P with
  | nil =>
      refine decodeLayers_term ?_
      simpa using decodeFrame_progTerm tail
  | cons l ls ih =>
      obtain ⟨t, r, ht, hr⟩ :=
        decodeFrame_encodeLayer l ((ls.map encodeLayer).flatten ++ progTerm ++ tail)
      have hassoc : (((l :: ls).map encodeLayer).flatten ++ progTerm ++ tail) =
          encodeLayer l ++ ((ls.map encodeLayer).flatten ++ progTerm ++ tail) := by
        simp [List.append_assoc]
      have hlay := decodeLayer_encode l ((ls.map encodeLayer).flatten ++ progTerm ++ tail)
      rw [decodeLayer] at hlay
      rw [hassoc, decodeLayers_layer hr ht hlay, ih]

/-- Decode a request into a program and its input word. -/
def decodeRequest (bits : List Bool) : Option (LayeredProgram × List Bool) := decodeLayers bits

theorem decodeRequest_encode (P : LayeredProgram) (x : List Bool) :
    decodeRequest (encodeRequest P x) = some (P, x) := by
  rw [decodeRequest, encodeRequest]
  exact decodeLayers_append P x

/-- The word function a layered evaluator computes: decode the request and run the program,
answering the empty word on a malformed request. -/
def layeredEvalList (bits : List Bool) : List Bool :=
  match decodeRequest bits with
  | none => []
  | some (P, x) => P.eval x

theorem layeredEvalList_encodeRequest (P : LayeredProgram) (x : List Bool) :
    layeredEvalList (encodeRequest P x) = P.eval x := by
  simp [layeredEvalList, decodeRequest_encode]

/-! ### 2a. The layer loop, at list level

The machine's outer loop peels one layer per iteration.  This section describes that loop on
lists: the loop state, its step, the number of iterations, and the amount of work each iteration
may be charged, which decides whether the machine is quasi-linear.

The iteration count is not `O(log l)` in general.  A request may encode `Θ(l)` one-gate layers,
so a uniform per-iteration charge (which is what `TM.loopTM_hoareTime` and hence
`PCP.BGHSV05.exists_iterateToFixpointTM` provide) can only give `Θ(iterations × l) = Θ(l²)`,
which exceeds the target bound and what `PCP.BGHSV05.IsLogPlusLogLogOf` allows.  The total work
telescopes instead: iteration `k` touches only its own layer and the current value vector, and
`Σ_k (w_k + w_{k-1}) ≤ 2 · size + |x|`.  `layerPotential_step` is this telescoping, in the form
`PCP.BGHSV05.loopTM_hoareTime_potential` uses. -/

/-- The evaluator's loop state: the layers still to run, and the current value vector. -/
def layerStep : LayeredProgram × List Bool → LayeredProgram × List Bool
  | ([], v) => ([], v)
  | (layer :: rest, v) => (rest, layer.map (LayerGate.eval v))

@[simp] theorem layerStep_nil (v : List Bool) : layerStep ([], v) = ([], v) := rfl

@[simp] theorem layerStep_cons (layer : List LayerGate) (rest : LayeredProgram) (v : List Bool) :
    layerStep (layer :: rest, v) = (rest, layer.map (LayerGate.eval v)) := rfl

/-- The loop runs `P.depth` times and ends with the program's output.  The loop test is "no
layers left", as `tapeSortPass` is looped on an equality test rather than an on-tape counter. -/
theorem layerStep_iterate (P : LayeredProgram) (v : List Bool) :
    layerStep^[P.depth] (P, v) = ([], P.eval v) := by
  induction P generalizing v with
  | nil => rfl
  | cons layer rest ih =>
      show layerStep^[rest.length + 1] (layer :: rest, v) = _
      rw [Function.iterate_succ_apply, layerStep_cons]
      exact ih _

/-- The amortization potential of a loop state. -/
def layerPotential (s : LayeredProgram × List Bool) : ℕ :=
  2 * s.1.size + s.2.length + s.1.depth

/-- One iteration's potential drop is exactly `|layer| + |v| + 1`: the gates it reads, the
value vector it reads, and one unit for the layer header.  So a per-iteration cost of
`O((|layer| + |v| + 1) · log² l)` is paid for by `log² l` times the initial potential, with no
factor of the iteration count. -/
theorem layerPotential_step (layer : List LayerGate) (rest : LayeredProgram) (v : List Bool) :
    layerPotential (layerStep (layer :: rest, v)) + (layer.length + v.length + 1) =
      layerPotential (layer :: rest, v) := by
  simp only [layerStep_cons, layerPotential, LayeredProgram.size, LayeredProgram.depth,
    List.map_cons, List.sum_cons, List.length_cons, List.length_map]
  omega

theorem three_le_length_encode (g : LayerGate) : 3 ≤ (g.encode).length := by
  have key : ∀ a b c : ℕ, 3 ≤ (natField a ++ natField b ++ natField c).length := by
    intro a b c
    have h1 := one_le_length_natField a
    have h2 := one_le_length_natField b
    have h3 := one_le_length_natField c
    simp only [List.length_append]
    omega
  cases g with
  | const b => exact key 0 (cond b 1 0) 0
  | copy i => exact key 1 i 0
  | neg i => exact key 2 i 0
  | conj i j => exact key 3 i j
  | excl i j => exact key 4 i j

/-- The initial potential is at most the request length: every gate costs at least three bits and
every layer header at least one, so `2 · size + |x| + depth ≤ (encodeRequest P x).length`. -/
theorem layerPotential_le_length (P : LayeredProgram) (x : List Bool) :
    layerPotential (P, x) ≤ (encodeRequest P x).length := by
  have hlayer : ∀ l : List LayerGate,
      2 * l.length + 1 ≤ (encodeLayer l).length := by
    intro l
    have hgates : ∀ gs : List LayerGate,
        3 * gs.length ≤ ((gs.map LayerGate.encode).flatten).length := by
      intro gs
      induction gs with
      | nil => simp
      | cons g gs ih =>
          have hg := three_le_length_encode g
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
          omega
    have hg := hgates l
    simp only [encodeLayer, List.length_append, length_layerTerm]
    omega
  have hprog : 2 * P.size + P.depth ≤ ((P.map encodeLayer).flatten).length := by
    induction P with
    | nil => simp [LayeredProgram.size, LayeredProgram.depth]
    | cons l rest ih =>
        have hl := hlayer l
        simp only [List.map_cons, List.flatten_cons, List.length_append,
          LayeredProgram.size, LayeredProgram.depth, List.map_cons, List.sum_cons,
          List.length_cons] at *
        omega
  simp only [layerPotential, encodeRequest, List.length_append]
  omega

/-! ### 2b. Two fetches, then apply

A gate's addresses can be separated from its operation: the machine fetches `args.1` and
`args.2` for every gate in one sorted pass, and only then applies the opcode.
`map_eval_eq_applyArgs` states this separation. -/

/-- The two previous-layer positions a gate reads.  Unused slots read position `0`, whose value is
fetched and then ignored, so every gate has the same record shape and the sorted gather is a
fixed-width record sort. -/
def LayerGate.args : LayerGate → ℕ × ℕ
  | .const _ => (0, 0)
  | .copy i => (i, 0)
  | .neg i => (i, 0)
  | .conj i j => (i, j)
  | .excl i j => (i, j)

/-- The gate's operation, applied to already-fetched argument values. -/
def LayerGate.applyArgs : LayerGate → Bool → Bool → Bool
  | .const b, _, _ => b
  | .copy _, a, _ => a
  | .neg _, a, _ => !a
  | .conj _ _, a, b => a && b
  | .excl _ _, a, b => a ^^ b

theorem LayerGate.eval_eq_applyArgs (prev : List Bool) (g : LayerGate) :
    g.eval prev = g.applyArgs (prev.getD g.args.1 false) (prev.getD g.args.2 false) := by
  cases g <;> rfl

/-- A layer is a gather followed by a pointwise apply: the right-hand side reads the value vector
only through `getD` at the two addresses `g.args`. -/
theorem map_eval_eq_applyArgs (layer : List LayerGate) (v : List Bool) :
    layer.map (LayerGate.eval v) =
      layer.map fun g => g.applyArgs (v.getD g.args.1 false) (v.getD g.args.2 false) :=
  List.map_congr_left fun g _ => LayerGate.eval_eq_applyArgs v g

/-! ### 3. The layered evaluation machine

The machine is assembled in the modules `PCP.BGHSV05.Machine.LayeredEval.*`: `exists_layerBodyTM`
runs one layer, `exists_layeredEvalTM` is the whole evaluator, and `layeredEvalTM_within_budget`
bounds its running time; `PCP.BGHSV05.EccStar.Transducer` uses the evaluator.

Each layer runs the pipeline `emitMerged → sort → fetchStream → sort → applyCoded`.
Value records and requests share a source key, so the fetch pass carries the latest value record
across the requests for that source; the second sort restores slot order before gate
application.  Clamping a source to `|v|` preserves `getD` with default `false`, and the record at
that endpoint supplies the default for out-of-range requests.  The radix sorter reads its record
width from a tape, so a single machine handles records whose fields grow with the request length.

The outer loop streams the remaining layers and resets reused scratch tapes.  Its charges
telescope through `evalPotential = 3 * programBits + |v|`, which gives the quasi-linear bound.
The potential counts encoded program length because a gate with a large address can occupy
arbitrarily many bits, so the gate-count potential `layerPotential` alone does not pay for the
emit pass; `layerPotential` still bounds the width of reachable states. -/


/-! ### 4. Depth of a shared circuit

`nodeDepth` and `circuitDepth` are defined in `PCP.BGHSV05.Circuit.Depth`, together with the
estimates for circuit combinators and `spielmanSystematicCircuit_depth_le`, the explicit
`O(log N)` depth bound for the Spielman systematic encoder that makes layered evaluation
quasi-linear. -/

/-! ### 5. Layering a shared circuit

Node `g` is assigned to layer `nodeDepth C g`.  `nodeDepth_lt_of_edgeTo` says every predecessor of
`g` is strictly shallower, so when layer `k` runs, all arguments of a depth-`k` gate are already in
the previous layer's value vector; nodes that are *already* computed are carried forward by `copy`
gates.  There is no separate output layer: the last layer is indexed by the output wires and
either copies or computes, which is what keeps the layer count at `circuitDepth C + 1`.
-/

theorem getD_ofFn {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (List.ofFn f).getD (i : ℕ) false = f i := by
  rw [List.getD_eq_getElem (hn := by simp)]
  simp

/-- The gate that layer `k` uses for node `g`: a carry-forward `copy` if `g` is already computed,
and otherwise `g`'s own operation, reading its arguments from the previous layer. -/
def circuitLayerGate {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (k : ℕ) (g : Fin C.nNodes) : LayerGate :=
  if nodeDepth C g < k then LayerGate.copy g
  else
    match C.node g with
    | SharedNode.var i => LayerGate.copy i
    | SharedNode.const b => LayerGate.const b
    | SharedNode.wire w => LayerGate.copy w
    | SharedNode.not w => LayerGate.neg w
    | SharedNode.and l r => LayerGate.conj l r
    | SharedNode.xor l r => LayerGate.excl l r

/-- The layer that recomputes every node index, valid once `v` holds all nodes of depth `< k`. -/
def circuitNodeLayer {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (k : ℕ) : List LayerGate :=
  List.ofFn (circuitLayerGate C k)

/-- The final layer, indexed by the output wires rather than by the node set. -/
def circuitOutputLayer {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs) :
    List LayerGate :=
  List.ofFn fun j : Fin outputs => circuitLayerGate C (circuitDepth C) (C.outputs j)

/-- The layered program computed by a shared circuit. -/
def circuitLayeredProgram {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs) :
    LayeredProgram :=
  (List.range (circuitDepth C)).map (circuitNodeLayer C) ++ [circuitOutputLayer C]

/-- `v` already holds the value of every node strictly shallower than `k`. -/
def NodeValuesUpTo {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (x : Fin inputs → Bool) (k : ℕ) (v : List Bool) : Prop :=
  ∀ g : Fin C.nNodes, nodeDepth C g < k → v.getD (g : ℕ) false = C.eval x g

theorem LayeredProgram.eval_append (P Q : LayeredProgram) (v : List Bool) :
    LayeredProgram.eval (P ++ Q) v = LayeredProgram.eval Q (LayeredProgram.eval P v) := by
  induction P generalizing v with
  | nil => rfl
  | cons layer rest ih => simpa using ih (layer.map (LayerGate.eval v))

/-- A depth-zero node is a variable or a constant, so the first layer can read it straight off the
input word. -/
theorem circuitLayerGate_eval_zero {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (x : Fin inputs → Bool)
    (g : Fin C.nNodes) (hg : nodeDepth C g ≤ 0) :
    LayerGate.eval (List.ofFn x) (circuitLayerGate C 0 g) = C.eval x g := by
  have hdepth := nodeDepth_eq C g
  rw [SharedBinaryEncoderCircuit.eval_eq]
  cases h : C.node g with
  | var i =>
      simp only [circuitLayerGate, h, Nat.not_lt_zero, LayerGate.eval]
      exact getD_ofFn x i
  | const b => simp [circuitLayerGate, h, LayerGate.eval]
  | wire w => rw [h] at hdepth; simp at hdepth; omega
  | not w => rw [h] at hdepth; simp at hdepth; omega
  | and l r => rw [h] at hdepth; simp at hdepth; omega
  | xor l r => rw [h] at hdepth; simp at hdepth; omega

/-- The generic layer step: with every node of depth `< k + 1` available, layer `k + 1` gets every
node of depth `≤ k + 1` right. -/
theorem circuitLayerGate_eval_succ {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (x : Fin inputs → Bool) (k : ℕ)
    (v : List Bool) (hv : NodeValuesUpTo C x (k + 1) v)
    (g : Fin C.nNodes) (hg : nodeDepth C g ≤ k + 1) :
    LayerGate.eval v (circuitLayerGate C (k + 1) g) = C.eval x g := by
  by_cases hlt : nodeDepth C g < k + 1
  · simpa [circuitLayerGate, hlt, LayerGate.eval] using hv g hlt
  · have hdepth := nodeDepth_eq C g
    rw [SharedBinaryEncoderCircuit.eval_eq]
    cases h : C.node g with
    | var i => rw [h] at hdepth; simp at hdepth; omega
    | const b => rw [h] at hdepth; simp at hdepth; omega
    | wire w =>
        have hw : C.edgeTo w g := by
          simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]
        have hwlt := nodeDepth_lt_of_edgeTo C hw
        simp only [circuitLayerGate, h, hlt, ite_false, LayerGate.eval]
        exact hv w (by omega)
    | not w =>
        have hw : C.edgeTo w g := by
          simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]
        have hwlt := nodeDepth_lt_of_edgeTo C hw
        simp only [circuitLayerGate, h, hlt, ite_false, LayerGate.eval]
        rw [hv w (by omega)]
    | and l r =>
        have hl : C.edgeTo l g := by
          simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]
        have hr : C.edgeTo r g := by
          simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]
        have hllt := nodeDepth_lt_of_edgeTo C hl
        have hrlt := nodeDepth_lt_of_edgeTo C hr
        simp only [circuitLayerGate, h, hlt, ite_false, LayerGate.eval]
        rw [hv l (by omega), hv r (by omega)]
    | xor l r =>
        have hl : C.edgeTo l g := by
          simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]
        have hr : C.edgeTo r g := by
          simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]
        have hllt := nodeDepth_lt_of_edgeTo C hl
        have hrlt := nodeDepth_lt_of_edgeTo C hr
        simp only [circuitLayerGate, h, hlt, ite_false, LayerGate.eval]
        rw [hv l (by omega), hv r (by omega)]

/-- The value vector produced by the first `k` node layers. -/
def circuitPrefixValues {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (x : Fin inputs → Bool) (k : ℕ) : List Bool :=
  LayeredProgram.eval ((List.range k).map (circuitNodeLayer C)) (List.ofFn x)

theorem circuitPrefixValues_zero {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (x : Fin inputs → Bool) :
    circuitPrefixValues C x 0 = List.ofFn x := rfl

theorem circuitPrefixValues_succ {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (x : Fin inputs → Bool) (k : ℕ) :
    circuitPrefixValues C x (k + 1) =
      List.ofFn fun g : Fin C.nNodes =>
        LayerGate.eval (circuitPrefixValues C x k) (circuitLayerGate C k g) := by
  unfold circuitPrefixValues
  rw [List.range_succ, List.map_append, LayeredProgram.eval_append]
  simp [circuitNodeLayer, List.map_ofFn, Function.comp_def]

theorem circuitPrefixValues_correct {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (x : Fin inputs → Bool) (k : ℕ) :
    NodeValuesUpTo C x k (circuitPrefixValues C x k) := by
  induction k with
  | zero => intro g hg; omega
  | succ k ih =>
      intro g hg
      rw [circuitPrefixValues_succ, getD_ofFn]
      cases k with
      | zero =>
          rw [circuitPrefixValues_zero]
          exact circuitLayerGate_eval_zero C x g (by omega)
      | succ k =>
          exact circuitLayerGate_eval_succ C x k _ ih g (by omega)

theorem circuitLayeredProgram_eval {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (x : Fin inputs → Bool) :
    (circuitLayeredProgram C).eval (List.ofFn x) = List.ofFn (C.evalOutputs x) := by
  unfold circuitLayeredProgram
  rw [LayeredProgram.eval_append]
  change (circuitOutputLayer C).map (LayerGate.eval (circuitPrefixValues C x (circuitDepth C))) = _
  rw [circuitOutputLayer, List.map_ofFn]
  refine congrArg List.ofFn (funext fun j => ?_)
  have hj : nodeDepth C (C.outputs j) ≤ circuitDepth C := nodeDepth_outputs_le C j
  have hcorrect := circuitPrefixValues_correct C x (circuitDepth C)
  cases hD : circuitDepth C with
  | zero =>
      rw [hD] at hj
      have : circuitPrefixValues C x 0 = List.ofFn x := circuitPrefixValues_zero C x
      simp only [Function.comp_apply, this]
      exact circuitLayerGate_eval_zero C x (C.outputs j) hj
  | succ k =>
      rw [hD] at hj hcorrect
      simp only [Function.comp_apply]
      exact circuitLayerGate_eval_succ C x k _ hcorrect (C.outputs j) hj

theorem circuitLayeredProgram_depth {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) :
    (circuitLayeredProgram C).depth = circuitDepth C + 1 := by
  simp [circuitLayeredProgram, LayeredProgram.depth]

theorem circuitLayeredProgram_size {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) :
    (circuitLayeredProgram C).size = circuitDepth C * C.nNodes + outputs := by
  simp [circuitLayeredProgram, LayeredProgram.size, circuitNodeLayer, circuitOutputLayer,
    Function.comp_def]

/-- **Layering a shared circuit.**  Every shared circuit `C` is computed by a layered program with
at most `circuitDepth C + 1` layers and at most `(nNodes + inputs + outputs) * (circuitDepth C + 2)`
gates; the extra gates are the `copy` gates that carry computed values across layers. -/
theorem exists_layeredProgram_of_circuit {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) :
    ∃ P : LayeredProgram,
      P.depth ≤ circuitDepth C + 1 ∧
      P.size ≤ (C.nNodes + inputs + outputs) * (circuitDepth C + 2) ∧
      ∀ x : Fin inputs → Bool,
        P.eval (List.ofFn x) = List.ofFn (C.evalOutputs x) := by
  refine ⟨circuitLayeredProgram C, le_of_eq (circuitLayeredProgram_depth C), ?_,
    circuitLayeredProgram_eval C⟩
  rw [circuitLayeredProgram_size]
  have h1 : circuitDepth C * C.nNodes ≤ (C.nNodes + inputs + outputs) * circuitDepth C := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) (le_refl _)
  have h2 : outputs ≤ (C.nNodes + inputs + outputs) * 2 := by
    have : C.nNodes + inputs + outputs ≤ (C.nNodes + inputs + outputs) * 2 := by omega
    omega
  have h3 : (C.nNodes + inputs + outputs) * (circuitDepth C + 2) =
      (C.nNodes + inputs + outputs) * circuitDepth C + (C.nNodes + inputs + outputs) * 2 := by
    ring
  omega


end

end
end PCP.BGHSV05
