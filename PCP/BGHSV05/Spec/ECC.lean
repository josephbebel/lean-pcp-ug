import PCP.BGHSV05.Core
import Codes.Spielman.VariableLength

/-!
# The variable-length error-correcting code of Lemma 7.5

In Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs Verifiable in Polylogarithmic
Time* (BGHSV2 in the declaration names), the machine `\hat M` of Lemma 7.5 first checks that the
leading input block is a valid repeated and padded codeword. The published paper leaves the
construction of this code and its recognizer to an unresolved reference; the code used here is the
dyadic/Hadamard construction of `Codes.Spielman.VariableLength`.

This file connects that recognizer to the semantic machine interface `MachineSpecMachine`. It
defines the parser for the message `(x,T,K)` and the repeated implicit-input check, defines the
semantic machine `bghsv2HatMachine`, and proves its completeness
(`bghsv2HatMachine_accepts_iff_base`) and distance preservation (`bghsv2HatMachine_isFar_of_isFar`).
The operational universal-machine encoding and the verifier transport are in
`PCP.BGHSV05.Spec.UniversalTransport` and `PCP.BGHSV05.Spec.VerifierTransport`.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.VariableLength

noncomputable section

/-- The strong recursive code data (`explicitStrongRecursiveData`) underlying the ECC of
Lemma 7.5. -/
noncomputable def bghsv2EccData : StrongRecursiveData :=
  explicitStrongRecursiveData

/-! ### The typed message parser used by the hat machine

The paper writes `u = (x,T,K)` and uses a binary self-delimiting representation.  The first
field below is the raw statement word with a unary length frame; the numeric fields are framed
binary encodings.  The decoder accepts only canonical `Computability.encodeNat` payloads, so the
parser is exact as well as correct on encoded inputs.
-/

/-- The unary code of `n`: `n` copies of `true` followed by `false`. -/
def bghsv2UnaryNat (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

/-- Parse a unary-coded natural number from the front of a bit list, returning it and the rest. -/
def bghsv2DecodeUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
      match bghsv2DecodeUnary rest with
      | none => none
      | some (n, tail) => some (n + 1, tail)

theorem bghsv2DecodeUnary_unaryNat (n : ℕ) (rest : List Bool) :
    bghsv2DecodeUnary (bghsv2UnaryNat n ++ rest) = some (n, rest) := by
  induction n generalizing rest with
  | zero => simp [bghsv2UnaryNat, bghsv2DecodeUnary]
  | succ n ih =>
      simp only [bghsv2UnaryNat, List.replicate_succ, List.cons_append,
        bghsv2DecodeUnary]
      have h := ih rest
      dsimp [bghsv2UnaryNat] at h
      rw [h]

/-- The unary parser is exact: it returns `(n, rest)` if and only if the input is the unary code of
`n` followed by `rest`. -/
theorem bghsv2DecodeUnary_eq_some_iff
    {bits : List Bool} {n : ℕ} {rest : List Bool} :
    bghsv2DecodeUnary bits = some (n, rest) ↔
      bits = bghsv2UnaryNat n ++ rest := by
  constructor
  · intro h
    induction bits generalizing n rest with
    | nil =>
        simp [bghsv2DecodeUnary] at h
    | cons b bits ih =>
        cases b with
        | false =>
            simp only [bghsv2DecodeUnary] at h
            obtain ⟨rfl, rfl⟩ := h
            simp [bghsv2UnaryNat]
        | true =>
            simp only [bghsv2DecodeUnary] at h
            cases hrec : bghsv2DecodeUnary bits with
            | none =>
                rw [hrec] at h
                simp at h
            | some p =>
                obtain ⟨k, tail⟩ := p
                rw [hrec] at h
                simp only at h
                obtain ⟨rfl, rfl⟩ := h
                have hi := ih hrec
                rw [hi]
                simp [bghsv2UnaryNat, List.replicate_succ]
  · intro h
    rw [h]
    exact bghsv2DecodeUnary_unaryNat n rest

/-- A self-delimiting frame: the unary code of the length of `bits`, followed by `bits`. -/
def bghsv2Frame (bits : List Bool) : List Bool :=
  bghsv2UnaryNat bits.length ++ bits

/-- Parse one frame `bghsv2Frame` from the front of a bit list, returning its payload and the
rest. -/
def bghsv2DecodeFrame (bits : List Bool) : Option (List Bool × List Bool) :=
  match bghsv2DecodeUnary bits with
  | none => none
  | some (m, rest) =>
      if m ≤ rest.length then some (rest.take m, rest.drop m) else none

theorem bghsv2DecodeFrame_append (bits tail : List Bool) :
    bghsv2DecodeFrame (bghsv2Frame bits ++ tail) = some (bits, tail) := by
  unfold bghsv2DecodeFrame bghsv2Frame
  have h := bghsv2DecodeUnary_unaryNat bits.length (bits ++ tail)
  have h' : bghsv2DecodeUnary
      (bghsv2UnaryNat bits.length ++ bits ++ tail) =
        some (bits.length, bits ++ tail) := by
    simpa [List.append_assoc] using h
  rw [h']
  simp

theorem bghsv2DecodeFrame_eq_some_iff
    {bits field tail : List Bool} :
    bghsv2DecodeFrame bits = some (field, tail) ↔
      bits = bghsv2Frame field ++ tail := by
  constructor
  · intro h
    unfold bghsv2DecodeFrame at h
    generalize hdecode : bghsv2DecodeUnary bits = q at h
    cases q with
    | none =>
        simp_all
    | some p =>
        cases p with
        | mk m rest =>
            simp_all
            obtain ⟨hm, hfield, htail⟩ := h
            have hdecode' := bghsv2DecodeUnary_eq_some_iff.mp hdecode
            have hrest : rest = rest.take m ++ rest.drop m := by
              symm
              exact List.take_append_drop m rest
            have hlen : (rest.take m).length = m := by
              simp [List.length_take, hm]
            calc
              bits = bghsv2UnaryNat m ++ rest := hdecode'
              _ = bghsv2UnaryNat m ++ (rest.take m ++ rest.drop m) := by
                exact congrArg (fun z => bghsv2UnaryNat m ++ z) hrest
              _ = bghsv2UnaryNat (rest.take m).length ++
                  rest.take m ++ rest.drop m := by
                rw [hlen]
                simp [List.append_assoc]
              _ = bghsv2UnaryNat field.length ++ field ++ tail := by
                rw [hfield, htail]
              _ = bghsv2Frame field ++ tail := by
                rfl
  · intro h
    rw [h]
    exact bghsv2DecodeFrame_append field tail

/-- Parse a framed natural number: a frame whose payload is the canonical binary encoding
`Computability.encodeNat n`. Non-canonical payloads are rejected. -/
def bghsv2DecodeNatFrame (bits : List Bool) : Option (ℕ × List Bool) :=
  match bghsv2DecodeFrame bits with
  | none => none
  | some (payload, tail) =>
      if Computability.encodeNat (Computability.decodeNat payload) = payload then
        some (Computability.decodeNat payload, tail)
      else none

theorem bghsv2DecodeNatFrame_eq_some_iff
    {bits : List Bool} {n : ℕ} {tail : List Bool} :
    bghsv2DecodeNatFrame bits = some (n, tail) ↔
      bits = bghsv2Frame (Computability.encodeNat n) ++ tail := by
  constructor
  · intro h
    unfold bghsv2DecodeNatFrame at h
    generalize hframe : bghsv2DecodeFrame bits = q at h
    cases q with
    | none =>
        simp_all
    | some p =>
        cases p with
        | mk payload rest =>
            simp_all
            obtain ⟨hcanon, hnum, htail⟩ := h
            have hframe' := bghsv2DecodeFrame_eq_some_iff.mp hframe
            have hpayload : payload =
                Computability.encodeNat (Computability.decodeNat payload) :=
              hcanon.symm
            calc
              bits = bghsv2Frame payload ++ tail := hframe'
              _ = bghsv2Frame (Computability.encodeNat n) ++ tail := by
                rw [hpayload, hnum]
  · intro h
    rw [h]
    unfold bghsv2DecodeNatFrame
    have hframe := bghsv2DecodeFrame_append (Computability.encodeNat n) tail
    rw [hframe]
    simp [Computability.decode_encodeNat]

/-- The self-delimiting encoding of the message `u = (x,T,K)`: `x` framed, then the framed binary
encodings of `T` and `K`. -/
def bghsv2EncodeMessage (x : List Bool) (T K : ℕ) : List Bool :=
  bghsv2Frame x ++ bghsv2Frame (Computability.encodeNat T) ++
    bghsv2Frame (Computability.encodeNat K)

/-- The parser for `bghsv2EncodeMessage`; it fails unless the whole input is consumed. -/
def bghsv2DecodeMessage (bits : List Bool) : Option (List Bool × ℕ × ℕ) :=
  match bghsv2DecodeFrame bits with
  | none => none
  | some (x, rest) =>
      match bghsv2DecodeNatFrame rest with
      | none => none
      | some (T, restT) =>
          match bghsv2DecodeNatFrame restT with
          | some (K, []) => some (x, T, K)
          | _ => none

theorem bghsv2DecodeMessage_encode (x : List Bool) (T K : ℕ) :
    bghsv2DecodeMessage (bghsv2EncodeMessage x T K) = some (x, T, K) := by
  unfold bghsv2DecodeMessage bghsv2EncodeMessage
  rw [show bghsv2Frame x ++ bghsv2Frame (Computability.encodeNat T) ++
      bghsv2Frame (Computability.encodeNat K) =
      bghsv2Frame x ++
        (bghsv2Frame (Computability.encodeNat T) ++
          bghsv2Frame (Computability.encodeNat K)) by
        simp [List.append_assoc]]
  have hfirst := bghsv2DecodeFrame_append x
      (bghsv2Frame (Computability.encodeNat T) ++
        bghsv2Frame (Computability.encodeNat K))
  rw [hfirst]
  simp only
  have hTiff := bghsv2DecodeNatFrame_eq_some_iff
      (bits := bghsv2Frame (Computability.encodeNat T) ++
        bghsv2Frame (Computability.encodeNat K))
      (n := T) (tail := bghsv2Frame (Computability.encodeNat K))
  have hT : bghsv2DecodeNatFrame
      (bghsv2Frame (Computability.encodeNat T) ++
        bghsv2Frame (Computability.encodeNat K)) =
      some (T, bghsv2Frame (Computability.encodeNat K)) :=
    hTiff.mpr (by rfl)
  rw [hT]
  simp only
  have hKiff := bghsv2DecodeNatFrame_eq_some_iff
      (bits := bghsv2Frame (Computability.encodeNat K))
      (n := K) (tail := [])
  have hK : bghsv2DecodeNatFrame (bghsv2Frame (Computability.encodeNat K)) =
      some (K, []) := by
    apply hKiff.mpr
    simp
  rw [hK]

/-- The message parser is exact: it returns `(x, T, K)` if and only if the input is
`bghsv2EncodeMessage x T K`. -/
theorem bghsv2DecodeMessage_eq_some_iff
    {bits : List Bool} {x : List Bool} {T K : ℕ} :
    bghsv2DecodeMessage bits = some (x, T, K) ↔
      bits = bghsv2EncodeMessage x T K := by
  constructor
  · intro h
    unfold bghsv2DecodeMessage at h
    cases hfirst : bghsv2DecodeFrame bits with
    | none =>
        simp [hfirst] at h
    | some p =>
        obtain ⟨x', rest⟩ := p
        rw [hfirst] at h
        simp only at h
        cases hT : bghsv2DecodeNatFrame rest with
        | none =>
            rw [hT] at h
            simp at h
        | some pT =>
            obtain ⟨T', restT⟩ := pT
            rw [hT] at h
            simp only at h
            cases hK : bghsv2DecodeNatFrame restT with
            | none =>
                rw [hK] at h
                simp at h
            | some pK =>
                obtain ⟨K', tail⟩ := pK
                cases tail with
                | nil =>
                    rw [hK] at h
                    simp only at h
                    obtain ⟨rfl, rfl, rfl⟩ := h
                    have hfirst' := bghsv2DecodeFrame_eq_some_iff.mp hfirst
                    have hT' := bghsv2DecodeNatFrame_eq_some_iff.mp hT
                    have hK' := bghsv2DecodeNatFrame_eq_some_iff.mp hK
                    calc
                      bits = bghsv2Frame x ++ rest := hfirst'
                      _ = bghsv2Frame x ++
                          (bghsv2Frame (Computability.encodeNat T) ++ restT) := by
                        rw [hT']
                      _ = bghsv2Frame x ++
                          (bghsv2Frame (Computability.encodeNat T) ++
                            (bghsv2Frame (Computability.encodeNat K) ++ [])) := by
                        rw [hK']
                      _ = bghsv2EncodeMessage x T K := by
                        simp [bghsv2EncodeMessage, List.append_assoc]
                | cons b tail =>
                    rw [hK] at h
                    simp at h
  · intro h
    rw [h]
    exact bghsv2DecodeMessage_encode x T K

/-! ### The repeated/padded input and the semantic hat machine -/

/-- The implicit input `y` of length `K` repeated and padded with `false` to length `2t`
(`paddedRepeat`). -/
def bghsv2RepeatedInput (t K : ℕ) (hK : 0 < K) (hKt : K ≤ t)
    (y : Fin K → Bool) : Fin (2 * t) → Bool :=
  paddedRepeat hK (repeatCount_mul_le hK hKt) y

/-- The first half (cells `0, …, 2t-1`) of a word of length `4t`. -/
def bghsv2FirstHalf (t : ℕ) (w : Fin (4 * t) → Bool) : Fin (2 * t) → Bool :=
  fun i => w ⟨i.val, by omega⟩

/-- The second half (cells `2t, …, 4t-1`) of a word of length `4t`. -/
def bghsv2SecondHalf (t : ℕ) (w : Fin (4 * t) → Bool) : Fin (2 * t) → Bool :=
  fun i => w ⟨2 * t + i.val, by omega⟩

theorem bghsv2Message_lt_eccStarLength (m : ℕ) :
    m < eccStarLength bghsv2EccData m := by
  cases m with
  | zero => exact eccStarLength_pos bghsv2EccData 0
  | succ m =>
      have h := eccStarLength_lower bghsv2EccData (m := m + 1)
      omega

theorem bghsv2RepeatedInput_firstBlock {t K : ℕ}
    (hK : 0 < K) (hKt : K ≤ t) (y : Fin K → Bool) (i : Fin K) :
    bghsv2RepeatedInput t K hK hKt y
        (Fin.castLE (by omega : K ≤ 2 * t) i) = y i := by
  exact paddedRepeat_firstBlock hK hKt y i

/-- The semantic version of the machine `\hat M` from Lemma 7.5.

The outer `T_U` and `K_U` are the encoded machine's time and implicit-input lengths.  A valid
input has `K_U = 4t` and `T_U = 400t`; its first half is a recognized padded ECC word whose
decoded message is `(x,T,K)`, and its second half is the padded repetition of an implicit input
`y` of length `K`.  The final conjunct is the given semantic machine
`M x T K y`.
-/
def bghsv2HatMachine (M : MachineSpecMachine Bool) : MachineSpecMachine Bool :=
  fun _ T_U K_U w =>
    ∃ t, ∃ hKU : K_U = 4 * t, ∃ _ : T_U = 400 * t,
      ∃ m : Fin t, ∃ hL : eccStarLength bghsv2EccData m.val ≤ t,
        ∃ u : Fin m.val → Bool,
          bghsv2FirstHalf t (fun i => w (Fin.cast hKU.symm i)) =
              eccStarPadded bghsv2EccData t m.val hL u ∧
            ∃ x : List Bool, ∃ T K : ℕ,
              bghsv2DecodeMessage (List.ofFn u) = some (x, T, K) ∧
                ∃ hK : 0 < K, ∃ hKt : K ≤ t,
                  ∃ y : Fin K → Bool,
                    bghsv2SecondHalf t (fun i => w (Fin.cast hKU.symm i)) =
                        bghsv2RepeatedInput t K hK hKt y ∧
                      M x T K y

/-- The canonical input of `bghsv2HatMachine` for `(x,T,K)` and `y`: the padded ECC encoding of the
message `(x,T,K)` followed by the padded repetition of `y`, a word of length `4t`. -/
def bghsv2HatInput (x : List Bool) (T K t : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t) (y : Fin K → Bool) : Fin (4 * t) → Bool :=
  fun i =>
    (Fin.append
      (eccStarPadded bghsv2EccData t (bghsv2EncodeMessage x T K).length hL
        (bghsv2EncodeMessage x T K).get)
      (bghsv2RepeatedInput t K hK hKt y)) ⟨i.val, by omega⟩

theorem bghsv2HatInput_firstHalf (x : List Bool) (T K t : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t) (y : Fin K → Bool) :
    bghsv2FirstHalf t (bghsv2HatInput x T K t hL hK hKt y) =
      eccStarPadded bghsv2EccData t (bghsv2EncodeMessage x T K).length hL
        (bghsv2EncodeMessage x T K).get := by
  funext i
  change (Fin.append
      (eccStarPadded bghsv2EccData t (bghsv2EncodeMessage x T K).length hL
        (bghsv2EncodeMessage x T K).get)
      (bghsv2RepeatedInput t K hK hKt y))
      (Fin.castAdd (2 * t) i) = _
  rw [Fin.append_left]

/-- The odd cells of the systematic ECC block of `bghsv2HatInput` carry the self-delimiting
payload of the message `(x,T,K)`. -/

theorem bghsv2HatInput_oddPayload (x : List Bool) (T K t : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t) (y : Fin K → Bool)
    (i : Fin ((bghsv2EncodeMessage x T K).length + 1 +
      (bghsv2EncodeMessage x T K).length)) :
    bghsv2FirstHalf t (bghsv2HatInput x T K t hL hK hKt y)
        ⟨2 * i.val + 1, by
          have hp := dyadicPayload_bound (bghsv2EncodeMessage x T K).length
          have hi := i.isLt
          have hL' :
              spielmanSystematicBlockLength bghsv2EccData
                  (dyadicScale (bghsv2EncodeMessage x T K).length) +
                spielmanSystematicBlockLength bghsv2EccData
                  (dyadicScale (bghsv2EncodeMessage x T K).length) ≤ t := by
            simpa [eccStarLength] using hL
          have hiS :
              i.val < spielmanSystematicBlockLength bghsv2EccData
                  (dyadicScale (bghsv2EncodeMessage x T K).length) := by
            simp [spielmanSystematicBlockLength]
            omega
          omega⟩ =
      selfDelimitingPayload (bghsv2EncodeMessage x T K).get
        (Fin.castLE (dyadicPayload_bound (bghsv2EncodeMessage x T K).length) i) := by
  have hiN_bound :
      (bghsv2EncodeMessage x T K).length + 1 +
          (bghsv2EncodeMessage x T K).length ≤
        dyadicScale (bghsv2EncodeMessage x T K).length :=
    dyadicPayload_bound _
  let iN : Fin (dyadicScale (bghsv2EncodeMessage x T K).length) :=
    Fin.castLE hiN_bound i
  let j : Fin (spielmanSystematicBlockLength bghsv2EccData
      (dyadicScale (bghsv2EncodeMessage x T K).length)) :=
    Fin.castAdd (spielmanBlockLength bghsv2EccData
      (dyadicScale (bghsv2EncodeMessage x T K).length)) iN
  have hfirst := bghsv2HatInput_firstHalf x T K t hL hK hKt y
  rw [hfirst]
  have hidx :
      (⟨2 * i.val + 1, by
          have hp := dyadicPayload_bound (bghsv2EncodeMessage x T K).length
          have hi := i.isLt
          have hL' :
              spielmanSystematicBlockLength bghsv2EccData
                  (dyadicScale (bghsv2EncodeMessage x T K).length) +
                spielmanSystematicBlockLength bghsv2EccData
                  (dyadicScale (bghsv2EncodeMessage x T K).length) ≤ t := by
            simpa [eccStarLength] using hL
          have hiS :
              i.val < spielmanSystematicBlockLength bghsv2EccData
                  (dyadicScale (bghsv2EncodeMessage x T K).length) := by
            simp [spielmanSystematicBlockLength]
            omega
          omega⟩ : Fin (2 * t)) =
        (⟨2 * j.val + 1, by
          have hL' :
              spielmanSystematicBlockLength bghsv2EccData
                  (dyadicScale (bghsv2EncodeMessage x T K).length) +
                spielmanSystematicBlockLength bghsv2EccData
                  (dyadicScale (bghsv2EncodeMessage x T K).length) ≤ t := by
            simpa [eccStarLength] using hL
          have hj := j.isLt
          omega⟩ : Fin (2 * t)) := by
    apply Fin.ext
    simp [j, iN]
  rw [hidx]
  rw [eccStarPadded_odd_data hL (bghsv2EncodeMessage x T K).get j]
  change spielmanSystematicEncode bghsv2EccData
      (dyadicScale (bghsv2EncodeMessage x T K).length)
      (selfDelimitingPayload (bghsv2EncodeMessage x T K).get)
      (Fin.castAdd (spielmanBlockLength bghsv2EccData
        (dyadicScale (bghsv2EncodeMessage x T K).length)) iN) =
        selfDelimitingPayload (bghsv2EncodeMessage x T K).get
          (Fin.castLE (dyadicPayload_bound (bghsv2EncodeMessage x T K).length) i)
  rw [spielmanSystematicEncode_left]

theorem bghsv2HatInput_secondHalf (x : List Bool) (T K t : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t) (y : Fin K → Bool) :
    bghsv2SecondHalf t (bghsv2HatInput x T K t hL hK hKt y) =
      bghsv2RepeatedInput t K hK hKt y := by
  funext i
  change (Fin.append
      (eccStarPadded bghsv2EccData t (bghsv2EncodeMessage x T K).length hL
        (bghsv2EncodeMessage x T K).get)
      (bghsv2RepeatedInput t K hK hKt y))
      (Fin.natAdd (2 * t) i) = _
  rw [Fin.append_right]

theorem bghsv2HatMachine_accepts_of_base (M : MachineSpecMachine Bool)
    (x : List Bool) (T K t : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t) (y : Fin K → Bool) (hM : M x T K y) :
  bghsv2HatMachine M [] (400 * t) (4 * t)
      (bghsv2HatInput x T K t hL hK hKt y) := by
  have hm : (bghsv2EncodeMessage x T K).length <
      eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length :=
    bghsv2Message_lt_eccStarLength _
  refine ⟨t, rfl, rfl, ⟨⟨(bghsv2EncodeMessage x T K).length, by omega⟩, hL,
    (bghsv2EncodeMessage x T K).get, ?_, x, T, K, ?_, hK, hKt, y, ?_, hM⟩⟩
  · exact bghsv2HatInput_firstHalf x T K t hL hK hKt y
  · simpa using bghsv2DecodeMessage_encode x T K
  · exact bghsv2HatInput_secondHalf x T K t hL hK hKt y

/-- Completeness and its converse for the semantic hat machine: on the canonical input
`bghsv2HatInput x T K t …`, `bghsv2HatMachine M` accepts if and only if `M x T K y` holds. -/

theorem bghsv2HatMachine_accepts_iff_base (M : MachineSpecMachine Bool)
    (x : List Bool) (T K t : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t) (y : Fin K → Bool) :
  bghsv2HatMachine M [] (400 * t) (4 * t)
      (bghsv2HatInput x T K t hL hK hKt y) ↔ M x T K y := by
  have hlist_of_sigma : ∀ {a b : ℕ} (f : Fin a → Bool) (g : Fin b → Bool),
      (⟨a, f⟩ : Σ n, Fin n → Bool) = ⟨b, g⟩ → List.ofFn f = List.ofFn g := by
    intro a b f g h
    rcases (Sigma.mk.inj_iff.mp h) with ⟨hab, hfg⟩
    cases hab
    exact congrArg List.ofFn (eq_of_heq hfg)
  constructor
  · rintro ⟨t', hKU, hTU, m, hL', u, hfirst, x', T', K', hdecode, hK', hK't, y',
      hsecond, hM⟩
    have ht : t' = t := by omega
    subst t'
    cases hKU
    simp at hfirst hsecond
    rw [bghsv2HatInput_firstHalf x T K t hL hK hKt y] at hfirst
    rw [bghsv2HatInput_secondHalf x T K t hL hK hKt y] at hsecond
    have hpack := eccStarPadded_injective
      (⟨(bghsv2EncodeMessage x T K).length,
        (bghsv2EncodeMessage x T K).get⟩)
      (⟨m.val, u⟩) hL hL' hfirst
    have hlist0 := hlist_of_sigma _ _ hpack
    have hlist : bghsv2EncodeMessage x T K = List.ofFn u := by
      simpa using hlist0
    have hu : List.ofFn u = bghsv2EncodeMessage x' T' K' :=
      bghsv2DecodeMessage_eq_some_iff.mp hdecode
    have hmsg : bghsv2EncodeMessage x T K =
        bghsv2EncodeMessage x' T' K' := hlist.trans hu
    have hdecoded := congrArg bghsv2DecodeMessage hmsg
    rw [bghsv2DecodeMessage_encode, bghsv2DecodeMessage_encode] at hdecoded
    have htuple : (x, T, K) = (x', T', K') := Option.some.inj hdecoded
    have hx : x = x' := congrArg (fun z => z.1) htuple
    have hT : T = T' := congrArg (fun z => z.2.1) htuple
    have hKnum : K = K' := congrArg (fun z => z.2.2) htuple
    subst x'
    subst T'
    subst K'
    have hy : y = y' := by
      funext i
      calc
        y i = bghsv2RepeatedInput t K hK hKt y
            (Fin.castLE (by omega : K ≤ 2 * t) i) :=
          (bghsv2RepeatedInput_firstBlock hK hKt y i).symm
        _ = bghsv2RepeatedInput t K hK' hK't y'
            (Fin.castLE (by omega : K ≤ 2 * t) i) := by
          exact congrFun hsecond _
        _ = y' i := bghsv2RepeatedInput_firstBlock hK' hK't y' i
    exact hy ▸ hM
  · intro hM
    exact bghsv2HatMachine_accepts_of_base M x T K t hL hK hKt y hM

/-- The first-phase machine predicate of Lemma 7.5: accept exactly the valid padded ECC words of
length `2t`. -/
def bghsv2EccCheck : MachineSpecMachine Bool :=
  fun _ _ K w =>
    ∃ t, ∃ hK : K = 2 * t,
      eccStarRecognize bghsv2EccData
        (fun i : Fin (2 * t) => w ⟨i.val, by omega⟩) = true

theorem bghsv2EccCheck_accepts_padded {t m : ℕ}
    (hL : eccStarLength bghsv2EccData m ≤ t) (u : Fin m → Bool) :
    bghsv2EccCheck [] 0 (2 * t) (eccStarPadded bghsv2EccData t m hL u) := by
  refine ⟨t, rfl, ?_⟩
  simpa using eccStarRecognize_valid hL u

theorem bghsv2EccCheck_iff {t : ℕ} (w : Fin (2 * t) → Bool) :
    bghsv2EccCheck [] 0 (2 * t) w ↔
      ∃ (m : Fin t) (hL : eccStarLength bghsv2EccData m.val ≤ t)
        (u : Fin m.val → Bool),
        w = eccStarPadded bghsv2EccData t m.val hL u := by
  constructor
  · rintro ⟨t', hK, hrec⟩
    have ht : t' = t := by omega
    subst t'
    simpa using (eccStarRecognize_eq_true_iff (D := bghsv2EccData) w).mp hrec
  · rintro ⟨m, hL, u, rfl⟩
    exact bghsv2EccCheck_accepts_padded hL u

/-! ### Distance bounds used in the soundness argument -/

/-- A positive lower bound on the relative distance between distinct valid padded ECC words of
length `2t` (`eccStarPadded_relativeDistance_lower`): the minimum of `1/16` and a constant derived
from `recursiveDistanceConstant bghsv2EccData`. -/
noncomputable def bghsv2EccPaddedDistanceConstant : ℝ :=
  min (recursiveDistanceConstant bghsv2EccData * (8 * (bghsv2EccData.n₀ : ℝ)) /
        (4 * (8 * (bghsv2EccData.n₀ : ℝ) + 1))) (1 / 16 : ℝ)

theorem bghsv2EccPaddedDistanceConstant_pos :
    0 < bghsv2EccPaddedDistanceConstant := by
  unfold bghsv2EccPaddedDistanceConstant
  have hdist : 0 < recursiveDistanceConstant bghsv2EccData := by
    dsimp [recursiveDistanceConstant]
    have hden : (0 : ℝ) < 4 * bghsv2EccData.n₀ := by
      exact_mod_cast (Nat.mul_pos (by norm_num) bghsv2EccData.n₀_pos)
    exact lt_min (one_div_pos.mpr hden) (by norm_num)
  have hn : (0 : ℝ) < bghsv2EccData.n₀ := by
    exact_mod_cast bghsv2EccData.n₀_pos
  exact lt_min (div_pos (mul_pos hdist (by positivity)) (by positivity)) (by norm_num)

theorem bghsv2FirstHalf_hammingDistance_le {t : ℕ} (w w' : Fin (4 * t) → Bool) :
    PCP.RobustLTC.hammingDistance (bghsv2FirstHalf t w) (bghsv2FirstHalf t w') ≤
      PCP.RobustLTC.hammingDistance w w' := by
  change PCP.DinurReingold.hammingDistance (bghsv2FirstHalf t w) (bghsv2FirstHalf t w') ≤
    PCP.DinurReingold.hammingDistance w w'
  change PCP.DinurReingold.hammingDistance
      (fun i : Fin (2 * t) => w (Fin.castLE (by omega) i))
      (fun i : Fin (2 * t) => w' (Fin.castLE (by omega) i)) ≤
    PCP.DinurReingold.hammingDistance w w'
  exact hammingDistance_fin_prefix_le (p := 2 * t) (q := 4 * t) (by omega) w w'

theorem bghsv2FirstHalf_relativeDistance_le {t : ℕ} (ht : 0 < t)
    (w w' : Fin (4 * t) → Bool) :
    PCP.RobustLTC.relativeDistance (bghsv2FirstHalf t w) (bghsv2FirstHalf t w') ≤
      2 * PCP.RobustLTC.relativeDistance w w' := by
  have hham := bghsv2FirstHalf_hammingDistance_le w w'
  unfold PCP.RobustLTC.relativeDistance
  simp only [Fintype.card_fin]
  have htwo : (0 : ℝ) < (2 * t : ℕ) := by
    exact_mod_cast (Nat.mul_pos (by norm_num) ht)
  have hfour : (0 : ℝ) < (4 * t : ℕ) := by
    exact_mod_cast (Nat.mul_pos (by norm_num) ht)
  calc
    (PCP.RobustLTC.hammingDistance (bghsv2FirstHalf t w)
        (bghsv2FirstHalf t w') : ℝ) / ((2 * t : ℕ) : ℝ) ≤
        (PCP.RobustLTC.hammingDistance w w' : ℝ) / ((2 * t : ℕ) : ℝ) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hham) (le_of_lt htwo)
    _ = 2 * ((PCP.RobustLTC.hammingDistance w w' : ℝ) / ((4 * t : ℕ) : ℝ)) := by
      norm_num
      field_simp
      ring

theorem bghsv2SecondHalf_hammingDistance_le {t : ℕ} (w w' : Fin (4 * t) → Bool) :
    PCP.RobustLTC.hammingDistance (bghsv2SecondHalf t w) (bghsv2SecondHalf t w') ≤
      PCP.RobustLTC.hammingDistance w w' := by
  change PCP.DinurReingold.hammingDistance (bghsv2SecondHalf t w) (bghsv2SecondHalf t w') ≤
    PCP.DinurReingold.hammingDistance w w'
  let hsum : 2 * t + 2 * t = 4 * t := by omega
  let wc : Fin (2 * t + 2 * t) → Bool := fun i => w (Fin.cast hsum i)
  let wc' : Fin (2 * t + 2 * t) → Bool := fun i => w' (Fin.cast hsum i)
  have hw : wc = Fin.append (bghsv2FirstHalf t w) (bghsv2SecondHalf t w) := by
    funext i
    induction i using Fin.addCases with
    | left i =>
      have hi : Fin.cast hsum (Fin.castAdd (2 * t) i) =
          ⟨i.val, by omega⟩ := by
        apply Fin.ext
        rfl
      simpa [wc, bghsv2FirstHalf, Fin.append_left] using congrArg w hi
    | right i =>
      have hi : Fin.cast hsum (Fin.natAdd (2 * t) i) =
          ⟨2 * t + i.val, by omega⟩ := by
        apply Fin.ext
        rfl
      dsimp [wc]
      rw [Fin.append_right]
      exact congrArg w hi
  have hw' : wc' = Fin.append (bghsv2FirstHalf t w') (bghsv2SecondHalf t w') := by
    funext i
    induction i using Fin.addCases with
    | left i =>
      have hi : Fin.cast hsum (Fin.castAdd (2 * t) i) =
          ⟨i.val, by omega⟩ := by
        apply Fin.ext
        rfl
      simpa [wc', bghsv2FirstHalf, Fin.append_left] using congrArg w' hi
    | right i =>
      have hi : Fin.cast hsum (Fin.natAdd (2 * t) i) =
          ⟨2 * t + i.val, by omega⟩ := by
        apply Fin.ext
        rfl
      dsimp [wc']
      rw [Fin.append_right]
      exact congrArg w' hi
  have hcast := hammingDistance_fin_cast hsum.symm w w'
  calc
    PCP.DinurReingold.hammingDistance (bghsv2SecondHalf t w) (bghsv2SecondHalf t w') ≤
        PCP.DinurReingold.hammingDistance
          (Fin.append (bghsv2FirstHalf t w) (bghsv2SecondHalf t w))
          (Fin.append (bghsv2FirstHalf t w') (bghsv2SecondHalf t w')) :=
      hammingDistance_fin_append_right _ _ _ _
    _ = PCP.DinurReingold.hammingDistance wc wc' := by rw [hw, hw']
    _ = PCP.DinurReingold.hammingDistance w w' := by simpa [wc, wc'] using hcast

theorem bghsv2SecondHalf_relativeDistance_le {t : ℕ} (ht : 0 < t)
    (w w' : Fin (4 * t) → Bool) :
    PCP.RobustLTC.relativeDistance (bghsv2SecondHalf t w) (bghsv2SecondHalf t w') ≤
      2 * PCP.RobustLTC.relativeDistance w w' := by
  have hham := bghsv2SecondHalf_hammingDistance_le w w'
  unfold PCP.RobustLTC.relativeDistance
  simp only [Fintype.card_fin]
  have htwo : (0 : ℝ) < (2 * t : ℕ) := by
    exact_mod_cast (Nat.mul_pos (by norm_num) ht)
  calc
    (PCP.RobustLTC.hammingDistance (bghsv2SecondHalf t w)
        (bghsv2SecondHalf t w') : ℝ) / ((2 * t : ℕ) : ℝ) ≤
        (PCP.RobustLTC.hammingDistance w w' : ℝ) / ((2 * t : ℕ) : ℝ) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hham) (le_of_lt htwo)
    _ = 2 * ((PCP.RobustLTC.hammingDistance w w' : ℝ) / ((4 * t : ℕ) : ℝ)) := by
      norm_num
      field_simp
      ring

theorem bghsv2RepeatedInput_relativeDistance_le {t K : ℕ}
    (ht : 0 < t) (hK : 0 < K) (hKt : K ≤ t)
    (y y' : Fin K → Bool) :
    PCP.RobustLTC.relativeDistance y y' ≤
      2 * PCP.RobustLTC.relativeDistance
        (bghsv2RepeatedInput t K hK hKt y)
        (bghsv2RepeatedInput t K hK hKt y') := by
  have hrepeat := repeatCount_mul_ge (t := t) (L := K) hK
  have hrepeatR : (t : ℝ) ≤
      (repeatCount t K : ℝ) * (K : ℝ) := by
    exact_mod_cast hrepeat
  have hham := paddedRepeat_hamming_lower_mul hK hKt y y'
  have hhamR : (repeatCount t K : ℝ) *
      (PCP.RobustLTC.hammingDistance y y' : ℝ) ≤
      (PCP.RobustLTC.hammingDistance
        (bghsv2RepeatedInput t K hK hKt y)
        (bghsv2RepeatedInput t K hK hKt y') : ℝ) := by
    exact_mod_cast hham
  have hKreal : (0 : ℝ) < K := by exact_mod_cast hK
  have htreal : (0 : ℝ) < t := by exact_mod_cast ht
  have hdist :
      (PCP.RobustLTC.hammingDistance y y' : ℝ) / (K : ℝ) ≤
        (PCP.RobustLTC.hammingDistance
          (bghsv2RepeatedInput t K hK hKt y)
          (bghsv2RepeatedInput t K hK hKt y') : ℝ) / (t : ℝ) := by
    apply (div_le_div_iff₀ hKreal htreal).2
    have hnonneg : 0 ≤
        (PCP.RobustLTC.hammingDistance y y' : ℝ) := by positivity
    calc
      (PCP.RobustLTC.hammingDistance y y' : ℝ) * (t : ℝ) ≤
          (PCP.RobustLTC.hammingDistance y y' : ℝ) *
            ((repeatCount t K : ℝ) * (K : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hrepeatR hnonneg
      _ = ((repeatCount t K : ℝ) *
          (PCP.RobustLTC.hammingDistance y y' : ℝ)) * (K : ℝ) := by ring
      _ ≤ (PCP.RobustLTC.hammingDistance
          (bghsv2RepeatedInput t K hK hKt y)
          (bghsv2RepeatedInput t K hK hKt y') : ℝ) * (K : ℝ) := by
        exact mul_le_mul_of_nonneg_right hhamR (by positivity)
  unfold PCP.RobustLTC.relativeDistance
  simp only [Fintype.card_fin]
  calc
    (PCP.RobustLTC.hammingDistance y y' : ℝ) / (K : ℝ) ≤
        (PCP.RobustLTC.hammingDistance
          (bghsv2RepeatedInput t K hK hKt y)
          (bghsv2RepeatedInput t K hK hKt y') : ℝ) / (t : ℝ) := hdist
    _ = 2 * ((PCP.RobustLTC.hammingDistance
          (bghsv2RepeatedInput t K hK hKt y)
          (bghsv2RepeatedInput t K hK hKt y') : ℝ) /
        ((2 * t : ℕ) : ℝ)) := by
      norm_num
      field_simp

theorem bghsv2HatMachine_firstHalf_check {M : MachineSpecMachine Bool} {t : ℕ}
    {w : Fin (4 * t) → Bool}
    (h : bghsv2HatMachine M [] (400 * t) (4 * t) w) :
    bghsv2EccCheck [] 0 (2 * t) (bghsv2FirstHalf t w) := by
  rcases h with ⟨t', hKU, hTU, m, hL, u, hfirst, hrest⟩
  have ht' : t' = t := by omega
  subst t'
  refine ⟨t, rfl, ?_⟩
  have hfirst' : bghsv2FirstHalf t w =
      eccStarPadded bghsv2EccData t m.val hL u := by
    simpa [bghsv2FirstHalf] using hfirst
  rw [hfirst']
  exact eccStarRecognize_valid hL u

/-- Two valid padded ECC words at relative distance below `bghsv2EccPaddedDistanceConstant` are
equal. -/
theorem bghsv2EccCheck_unique_of_close {t : ℕ}
    {w w' : Fin (2 * t) → Bool}
    (hw : bghsv2EccCheck [] 0 (2 * t) w)
    (hw' : bghsv2EccCheck [] 0 (2 * t) w')
    (hclose : PCP.RobustLTC.relativeDistance w w' <
      bghsv2EccPaddedDistanceConstant) :
    w = w' := by
  rcases (bghsv2EccCheck_iff w).mp hw with ⟨m, hL, u, hu⟩
  rcases (bghsv2EccCheck_iff w').mp hw' with ⟨m', hL', v, hv⟩
  by_contra hne
  have hpq : (⟨m.val, u⟩ : Σ n : ℕ, Fin n → Bool) ≠ ⟨m'.val, v⟩ := by
    intro hpq
    apply hne
    let pad : (Σ n : ℕ, Fin n → Bool) → Fin (2 * t) → Bool :=
      fun z => if h : eccStarLength bghsv2EccData z.1 ≤ t then
        eccStarPadded bghsv2EccData t z.1 h z.2
      else fun _ => false
    have hpad : pad ⟨m.val, u⟩ = pad ⟨m'.val, v⟩ := congrArg pad hpq
    have hcode : eccStarPadded bghsv2EccData t m.val hL u =
        eccStarPadded bghsv2EccData t m'.val hL' v := by
      simpa [pad, hL, hL'] using hpad
    exact hu.trans (hcode.trans hv.symm)
  have hdist := eccStarPadded_relativeDistance_lower
    (D := bghsv2EccData) (t := t) ⟨m.val, u⟩ ⟨m'.val, v⟩ hL hL' hpq
  rw [hu, hv] at hclose
  exact (not_lt_of_ge hdist) hclose

/-- Distance preservation for the hat machine (soundness part of Lemma 7.5): if `y` is
`4δ`-far from every implicit input accepted by `M x T K`, and `2δ` is below
`bghsv2EccPaddedDistanceConstant`, then the canonical input `bghsv2HatInput x T K t … y` is
`δ`-far from every input accepted by `bghsv2HatMachine M`. -/
theorem bghsv2HatMachine_isFar_of_isFar
    {M : MachineSpecMachine Bool} {x : List Bool} {T K t : ℕ}
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t) (δ : ℝ)
    (hδη : 2 * δ < bghsv2EccPaddedDistanceConstant)
    (y : Fin K → Bool)
    (hfar : MachineVerifierSpecification.IsFarFromMachine M x T K y (4 * δ)) :
    MachineVerifierSpecification.IsFarFromMachine
      (bghsv2HatMachine M) [] (400 * t) (4 * t)
      (bghsv2HatInput x T K t hL hK hKt y) δ := by
  have ht : 0 < t := lt_of_lt_of_le hK hKt
  intro w' hw'
  by_contra hnot
  have hclose :
      PCP.RobustLTC.relativeDistance
          (bghsv2HatInput x T K t hL hK hKt y) w' < δ :=
    lt_of_not_ge hnot
  have hcanonical :
      bghsv2EccCheck [] 0 (2 * t)
          (bghsv2FirstHalf t (bghsv2HatInput x T K t hL hK hKt y)) := by
    rw [bghsv2HatInput_firstHalf]
    exact bghsv2EccCheck_accepts_padded hL _
  have hcand := bghsv2HatMachine_firstHalf_check hw'
  have hfirstclose :
      PCP.RobustLTC.relativeDistance
          (bghsv2FirstHalf t (bghsv2HatInput x T K t hL hK hKt y))
          (bghsv2FirstHalf t w') < bghsv2EccPaddedDistanceConstant := by
    calc
      PCP.RobustLTC.relativeDistance
          (bghsv2FirstHalf t (bghsv2HatInput x T K t hL hK hKt y))
          (bghsv2FirstHalf t w') ≤
          2 * PCP.RobustLTC.relativeDistance
            (bghsv2HatInput x T K t hL hK hKt y) w' :=
        bghsv2FirstHalf_relativeDistance_le ht _ _
      _ < 2 * δ := by nlinarith
      _ < bghsv2EccPaddedDistanceConstant := hδη
  have hfirstEq := bghsv2EccCheck_unique_of_close hcanonical hcand hfirstclose
  rcases hw' with ⟨t', hKU, hTU, m, hL', u, hfirst, x', T', K', hdecode,
    hK', hKt', y', hsecond, hM⟩
  have ht' : t' = t := by omega
  subst t'
  have hcandidate :
      bghsv2FirstHalf t w' = eccStarPadded bghsv2EccData t m.val hL' u := by
    simpa [bghsv2FirstHalf] using hfirst
  have hcanonical' :
      bghsv2FirstHalf t (bghsv2HatInput x T K t hL hK hKt y) =
        eccStarPadded bghsv2EccData t
          (bghsv2EncodeMessage x T K).length hL
          (bghsv2EncodeMessage x T K).get :=
    bghsv2HatInput_firstHalf x T K t hL hK hKt y
  have hcode :
      eccStarPadded bghsv2EccData t
          (bghsv2EncodeMessage x T K).length hL
          (bghsv2EncodeMessage x T K).get =
        eccStarPadded bghsv2EccData t m.val hL' u :=
    hcanonical'.symm.trans (hfirstEq.trans hcandidate)
  have hpq :
      (⟨(bghsv2EncodeMessage x T K).length,
          (bghsv2EncodeMessage x T K).get⟩ : Σ n : ℕ, Fin n → Bool) =
        ⟨m.val, u⟩ :=
    eccStarPadded_injective (D := bghsv2EccData) (t := t)
      ⟨(bghsv2EncodeMessage x T K).length,
        (bghsv2EncodeMessage x T K).get⟩ ⟨m.val, u⟩ hL hL' hcode
  have hdecodeCanon :
      bghsv2DecodeMessage (List.ofFn u) = some (x, T, K) := by
    have hlist : List.ofFn u =
        List.ofFn (bghsv2EncodeMessage x T K).get := by
      exact (congrArg (fun z : Σ n : ℕ, Fin n → Bool => List.ofFn z.2) hpq).symm
    rw [hlist]
    simpa using bghsv2DecodeMessage_encode x T K
  have htrip : (x', T', K') = (x, T, K) := by
    exact Option.some.inj (hdecode.symm.trans hdecodeCanon)
  cases htrip
  have hsecond' :
      bghsv2SecondHalf t w' = bghsv2RepeatedInput t K hK' hKt' y' := by
    simpa [bghsv2SecondHalf] using hsecond
  have hsecondCanonical :
      bghsv2SecondHalf t (bghsv2HatInput x T K t hL hK hKt y) =
        bghsv2RepeatedInput t K hK hKt y :=
    bghsv2HatInput_secondHalf x T K t hL hK hKt y
  have hsecondClose :
      PCP.RobustLTC.relativeDistance
          (bghsv2RepeatedInput t K hK hKt y)
          (bghsv2RepeatedInput t K hK' hKt' y') < 2 * δ := by
    calc
      PCP.RobustLTC.relativeDistance
          (bghsv2RepeatedInput t K hK hKt y)
          (bghsv2RepeatedInput t K hK' hKt' y') =
          PCP.RobustLTC.relativeDistance
            (bghsv2SecondHalf t (bghsv2HatInput x T K t hL hK hKt y))
            (bghsv2SecondHalf t w') := by
        rw [hsecondCanonical, hsecond']
      _ ≤ 2 * PCP.RobustLTC.relativeDistance
          (bghsv2HatInput x T K t hL hK hKt y) w' :=
        bghsv2SecondHalf_relativeDistance_le ht _ _
      _ < 2 * δ := by nlinarith
  have hyclose : PCP.RobustLTC.relativeDistance y y' < 4 * δ := by
    have hrep := bghsv2RepeatedInput_relativeDistance_le ht hK hKt y y'
    exact lt_of_le_of_lt hrep (by nlinarith [hsecondClose])
  exact (not_lt_of_ge (hfar y' hM)) hyclose

end

end
end PCP.BGHSV05
