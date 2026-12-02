import UniqueGames.DKKMS.WirePairReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Encoding of succinct two-query instances

A succinct two-query instance (`PCP.Succinct.Instance`) describes a two-prover verifier: a public
input, the numbers and label widths of the left and right vertices (stored in unary), the length
of the random string, a query table with one row per random string naming the left and right
vertex queried, and an encoded local circuit (`CircuitCode`) that decides acceptance. The
instance lists the queried endpoints of every random string rather than enumerating label pairs.

This file defines the encoding and its canonical decoding, the Boolean validity check
`validCheck`, and the bound `proofLength_le` that the certificate length is at most quadratic
in the instance length. The cap `bits.length + 1` in `tapeCount` never binds on valid instances;
it keeps the enumeration of random strings polynomial on malformed words.
-/

namespace PCP.Succinct
open UniqueGames.DKKMS

/-- A succinct two-query instance: `publicInput`; `leftCount` left vertices with labels of
`leftWidth` bits and `rightCount` right vertices with labels of `rightWidth` bits; random strings
of `coinLength` bits; `queryTable`, which for each random string `i` holds a row of
`leftCount + rightCount` bits naming the left and right vertex queried on `i` (see
`Instance.leftIndex`); and `circuit`, the code of the local acceptance circuit. -/
structure Instance where
  publicInput : List Bool
  leftCount : ℕ
  rightCount : ℕ
  leftWidth : ℕ
  rightWidth : ℕ
  coinLength : ℕ
  queryTable : List Bool
  circuit : List Bool
  deriving DecidableEq

/-- The encoding of an instance as nested `pair`s, with the five counts written in unary and the
circuit code last. -/
def Instance.encode (I : Instance) : List Bool :=
  wirePair I.publicInput (wirePair (List.replicate I.leftCount true)
    (wirePair (List.replicate I.rightCount true) (wirePair (List.replicate I.leftWidth true)
      (wirePair (List.replicate I.rightWidth true) (wirePair (List.replicate I.coinLength true)
        (wirePair I.queryTable I.circuit))))))

/-- The word left after dropping the first `n` fields of a nested `pair` encoding. -/
def suffix (bits : List Bool) : ℕ → List Bool
  | 0 => bits
  | n+1 => wirePairSuffix (suffix bits n)

/-- Field `n` of a nested `pair` encoding. -/
def field (bits : List Bool) (n : ℕ) : List Bool :=
  wirePairPrefix (suffix bits n)

/-- Decoding of an arbitrary word into an instance: counts are read as the lengths of the unary
fields, and the circuit code is the remainder after seven fields. -/
def decode (bits : List Bool) : Instance where
  publicInput := field bits 0
  leftCount := (field bits 1).length
  rightCount := (field bits 2).length
  leftWidth := (field bits 3).length
  rightWidth := (field bits 4).length
  coinLength := (field bits 5).length
  queryTable := field bits 6
  circuit := suffix bits 7

/-- Decoding inverts encoding. -/
@[simp] theorem decode_encode (I : Instance) : decode I.encode = I := by
  cases I
  simp [decode,Instance.encode,field,suffix]

theorem encode_injective : Function.Injective Instance.encode := by
  intro I J h
  simpa only [decode_encode] using congrArg decode h

theorem suffix_length_le (bits : List Bool) (n : ℕ) : (suffix bits n).length ≤ bits.length := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    apply le_trans _ ih
    change (wirePairSuffix (suffix bits n)).length ≤ (suffix bits n).length
    generalize suffix bits n = word
    cases h : decodeWirePair? word with
    | none => simp [wirePairSuffix, h]
    | some p =>
      obtain ⟨a, b⟩ := p
      rw [eq_wirePair_of_decodeWirePair h]
      simp

theorem field_length_le (bits : List Bool) (n : ℕ) : (field bits n).length ≤ bits.length := by
  refine le_trans ?_ (suffix_length_le bits n)
  unfold field
  generalize suffix bits n = word
  induction word using List.twoStepInduction with
  | nil => decide
  | singleton b => cases b <;> decide
  | cons_cons a b word ih _ => cases a <;> cases b <;> simp [wirePairPrefix] <;> omega

/-- Re-encoding of the decoded instance; a word is canonical if it is fixed by this map. -/
def canonicalize (bits : List Bool) : List Bool := (decode bits).encode

/-- An instance is valid if both vertex sets are nonempty and the query table has exactly one
row of `leftCount + rightCount` bits per random string. -/
def Instance.Valid (I : Instance) : Prop :=
  0<I.leftCount ∧ 0<I.rightCount ∧
    I.queryTable.length = 2^I.coinLength*(I.leftCount+I.rightCount)

/-- A word is a valid instance encoding if it is canonical and decodes to a valid instance. -/
def Valid (bits : List Bool) : Prop :=
  canonicalize bits = bits ∧ (decode bits).Valid

/-- The number of random strings to enumerate, `2 ^ coinLength`, capped at `bits.length + 1` so
that the enumeration stays polynomial on malformed words (see `tapeCount_eq`). -/
def tapeCount (bits : List Bool) : ℕ :=
  min (2^(decode bits).coinLength) (bits.length+1)

/-- On a valid instance the cap in `tapeCount` does not bind. -/
theorem tapeCount_eq (bits : List Bool) (h : (decode bits).Valid) :
    tapeCount bits = 2^(decode bits).coinLength := by
  have hsum : 1 ≤ (decode bits).leftCount+(decode bits).rightCount := by
    have := h.1
    omega
  have hbound : 2^(decode bits).coinLength ≤ bits.length := by
    calc
      _ ≤ 2^(decode bits).coinLength*((decode bits).leftCount+(decode bits).rightCount) :=
        Nat.le_mul_of_pos_right _ hsum
      _ = (decode bits).queryTable.length := h.2.2.symm
      _ ≤ bits.length := field_length_le bits 6
  exact min_eq_left (by omega)

/-- A Boolean validity check that uses only the capped count `tapeCount`; it agrees with `Valid`
by `validCheck_true_iff`. -/
def validCheck (bits : List Bool) : Bool :=
  decide (canonicalize bits=bits ∧
    ((0<(decode bits).leftCount ∧ 0<(decode bits).rightCount) ∧
      (tapeCount bits<bits.length+1 ∧
        (decode bits).queryTable.length=tapeCount bits*((decode bits).leftCount+(decode bits).rightCount))))

theorem validCheck_true_iff (bits : List Bool) : validCheck bits=true ↔ Valid bits := by
  simp only [validCheck,decide_eq_true_eq]
  constructor
  · rintro ⟨hcanon,⟨hA,hB⟩,hsmall,htable⟩
    have hpow : tapeCount bits = 2^(decode bits).coinLength := by
      unfold tapeCount at *
      omega
    exact ⟨hcanon,hA,hB,by simpa only [hpow] using htable⟩
  · rintro ⟨hcanon,hvalid⟩
    have hpow := tapeCount_eq bits hvalid
    refine ⟨hcanon,⟨hvalid.1,hvalid.2.1⟩,?_,?_⟩
    · unfold tapeCount
      rw [hpow] at *
      have hsum : 1 ≤ (decode bits).leftCount+(decode bits).rightCount := by
        have hA := hvalid.1
        omega
      have hmul := Nat.le_mul_of_pos_right (2^(decode bits).coinLength) hsum
      have ht := field_length_le bits 6
      change (decode bits).queryTable.length ≤ bits.length at ht
      rw [hvalid.2.2] at ht
      omega
    · rw [hpow]
      exact hvalid.2.2

/-- The length of a certificate: the concatenated labels of all left vertices followed by those
of all right vertices. -/
def Instance.proofLength (I : Instance) : ℕ :=
  I.leftCount*I.leftWidth+I.rightCount*I.rightWidth

/-- The certificate length is at most quadratic in the length of the instance encoding. -/
theorem proofLength_le (bits : List Bool) : (decode bits).proofLength ≤ 2*bits.length^2 := by
  have hA := field_length_le bits 1
  have hB := field_length_le bits 2
  have hW := field_length_le bits 3
  have hE := field_length_le bits 4
  have hAW := Nat.mul_le_mul hA hW
  have hBE := Nat.mul_le_mul hB hE
  change (decode bits).leftCount*(decode bits).leftWidth+
    (decode bits).rightCount*(decode bits).rightWidth ≤ _
  dsimp only [decode] at *
  nlinarith

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem suffix_computableInPolyTime (i : ℕ) :
    ComputableInPolyTime (fun bits => suffix bits i) encBits encBits := by
  induction i with
  | zero => exact id'
  | succ j ih =>
    exact (wirePairSuffix_computableInPolyTime.comp ih).of_enc_eq (fun _ => rfl)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem field_computableInPolyTime (i : ℕ) :
    ComputableInPolyTime (fun bits => field bits i) encBits encBits :=
  (wirePairPrefix_computableInPolyTime.comp (suffix_computableInPolyTime i)).of_enc_eq
    (fun _ => rfl)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem tapeCount_computableInPolyTime : ComputableInPolyTime tapeCount encBits encUnary := by
  have hcoins := length_bits.comp (field_computableInPolyTime 5)
  have hcap := unary_add' length_bits (const 1)
  exact (hcap.binary_min_unary' (binary_two_pow.comp hcoins)).of_enc_eq
    (fun _ => congrArg Turing.MultiTapeTM.encUnary (Nat.min_comm _ _))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem proofLength_computableInPolyTime :
    ComputableInPolyTime (fun bits => (decode bits).proofLength) encBits encUnary := by
  have hn (i : ℕ) := length_bits.comp (field_computableInPolyTime i)
  exact (unary_add' (unary_mul' (hn 1) (hn 3)) (unary_mul' (hn 2) (hn 4))).of_enc_eq
    (fun _ => rfl)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem canonicalize_computableInPolyTime :
    ComputableInPolyTime canonicalize encBits encBits := by
  have unaryField (i : ℕ) :=
    (bitsReplicate true).comp (length_bits.comp (field_computableInPolyTime i))
  let pack := wirePair_computableInPolyTime
  have table := pack.comp ((field_computableInPolyTime 6).prod (suffix_computableInPolyTime 7))
  have coins := pack.comp ((unaryField 5).prod table)
  have rightWidth := pack.comp ((unaryField 4).prod coins)
  have leftWidth := pack.comp ((unaryField 3).prod rightWidth)
  have rightCount := pack.comp ((unaryField 2).prod leftWidth)
  have leftCount := pack.comp ((unaryField 1).prod rightCount)
  exact (pack.comp ((field_computableInPolyTime 0).prod leftCount)).of_enc_eq (fun _ => rfl)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem validCheck_computableInPolyTime : ComputableInPolyTime validCheck encBits encBool := by
  have hA := length_bits.comp (field_computableInPolyTime 1)
  have hB := length_bits.comp (field_computableInPolyTime 2)
  have htable := length_bits.comp (field_computableInPolyTime 6)
  have ht := tapeCount_computableInPolyTime
  have hcanon := decide_eq' canonicalize_computableInPolyTime id'
  have hvertices := bool_and' (unary_lt' (const 0) hA) (unary_lt' (const 0) hB)
  have hsmall := unary_lt' ht (unary_add' length_bits (const 1))
  have hrows := decide_eq' htable (unary_mul' ht (unary_add' hA hB))
  exact (bool_and' hcanon (bool_and' hvertices (bool_and' hsmall hrows))).of_enc_eq (fun _ => rfl)

end PCP.Succinct
