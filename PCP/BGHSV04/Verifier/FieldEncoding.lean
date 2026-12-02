import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite field symbols in the binary verifier alphabet

The algebraic tests of the verifier use symbols from a finite field `F`, while the query verifier
uses the alphabet `Fin (2 ^ answerBits)`. This file defines the encoding: a field symbol is
injected into the binary alphabet whenever `|F| ≤ 2 ^ answerBits`, and decoding returns `none` on
the unused symbols. A local test whose answer has two field components queries them as two
separate symbols.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-! ## The encoder for a given enumeration of `F`

`Fintype.equivFin F` is defined through `Trunc.out`, so no information about which bijection it
returns is available, for any `Fintype` instance. Hence no choice of `Fintype` instance makes
`fieldSymbolEncode` provably agree with a basis-derived encoding such as
`PCP.BGHSV05.fieldBasisBitsEquiv`. The `With` versions therefore take the enumeration
`e : F ≃ Fin |F|` explicitly instead of deriving one from `[Fintype F]`.

`fieldSymbolEncode`/`fieldSymbolDecode` below are these versions at `e := Fintype.equivFin F`. -/

/-- Encode a field element as the binary symbol with the same index under `e`. -/
def fieldSymbolEncodeWith
    {F : Type*} [Fintype F] {answerBits : ℕ}
    (e : F ≃ Fin (Fintype.card F)) (hcard : Fintype.card F ≤ 2 ^ answerBits) :
    F → Fin (2 ^ answerBits) :=
  fun x => Fin.castLE hcard (e x)

/-- Decode a binary symbol: an index below `|F|` decodes to the field element it enumerates under
`e`, and larger indices decode to `none`. -/
def fieldSymbolDecodeWith
    {F : Type*} [Fintype F] {answerBits : ℕ}
    (e : F ≃ Fin (Fintype.card F)) :
    Fin (2 ^ answerBits) → Option F :=
  fun z =>
    if hz : z.val < Fintype.card F then
      some (e.symm ⟨z.val, hz⟩)
    else none

theorem fieldSymbolEncodeWith_injective
    {F : Type*} [Fintype F] {answerBits : ℕ}
    (e : F ≃ Fin (Fintype.card F)) (hcard : Fintype.card F ≤ 2 ^ answerBits) :
    Function.Injective (fieldSymbolEncodeWith e hcard) := by
  intro x y hxy
  apply e.injective
  apply Fin.castLE_injective hcard
  exact hxy

theorem fieldSymbolDecodeWith_encode
    {F : Type*} [Fintype F] {answerBits : ℕ}
    (e : F ≃ Fin (Fintype.card F)) (hcard : Fintype.card F ≤ 2 ^ answerBits) (x : F) :
    fieldSymbolDecodeWith e (fieldSymbolEncodeWith e hcard x) = some x := by
  simp [fieldSymbolDecodeWith, fieldSymbolEncodeWith]

/-- When the binary alphabet has exactly `|F|` symbols, every symbol decodes. -/

theorem fieldSymbolDecodeWith_total_of_card_eq
    {F : Type*} [Fintype F] {answerBits : ℕ}
    (e : F ≃ Fin (Fintype.card F)) (hcard : Fintype.card F = 2 ^ answerBits)
    (z : Fin (2 ^ answerBits)) :
    ∃ x : F, fieldSymbolDecodeWith e z = some x := by
  have hz : z.val < Fintype.card F := by
    rw [hcard]
    exact z.isLt
  refine ⟨e.symm ⟨z.val, hz⟩, ?_⟩
  simp [fieldSymbolDecodeWith, hz]

theorem fieldSymbolEncodeWith_decode_of_some
    {F : Type*} [Fintype F] {answerBits : ℕ}
    (e : F ≃ Fin (Fintype.card F)) (hcard : Fintype.card F ≤ 2 ^ answerBits)
    {z : Fin (2 ^ answerBits)} {x : F}
    (hdecode : fieldSymbolDecodeWith e z = some x) :
    fieldSymbolEncodeWith e hcard x = z := by
  unfold fieldSymbolDecodeWith at hdecode
  split at hdecode
  · simp only [Option.some.injEq] at hdecode
    apply Fin.ext
    have hval := congrArg (fun y : F => e y) hdecode
    simpa [fieldSymbolEncodeWith] using congrArg Fin.val hval.symm
  · simp at hdecode

theorem fieldSymbolEncodeWith_zero
    {F : Type*} [Fintype F] [OfNat F 0] {answerBits : ℕ}
    (e : F ≃ Fin (Fintype.card F)) (hcard : Fintype.card F ≤ 2 ^ answerBits) :
    fieldSymbolDecodeWith (F := F) e (fieldSymbolEncodeWith e hcard (0 : F)) = some (0 : F) := by
  exact fieldSymbolDecodeWith_encode e hcard (0 : F)

/-! ## The default encoder

These are the `With` versions at `e := Fintype.equivFin F`. -/

/-- `fieldSymbolEncodeWith` for the enumeration `Fintype.equivFin F`. -/
def fieldSymbolEncode
    {F : Type*} [Fintype F] {answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits) : F → Fin (2 ^ answerBits) :=
  fieldSymbolEncodeWith (Fintype.equivFin F) hcard

/-- `fieldSymbolDecodeWith` for the enumeration `Fintype.equivFin F`. -/
def fieldSymbolDecode
    {F : Type*} [Fintype F] {answerBits : ℕ} :
    Fin (2 ^ answerBits) → Option F :=
  fieldSymbolDecodeWith (Fintype.equivFin F)

theorem fieldSymbolEncode_injective
    {F : Type*} [Fintype F] {answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits) :
    Function.Injective (fieldSymbolEncode hcard) :=
  fieldSymbolEncodeWith_injective (Fintype.equivFin F) hcard

theorem fieldSymbolDecode_encode
    {F : Type*} [Fintype F] {answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits) (x : F) :
    fieldSymbolDecode (fieldSymbolEncode hcard x) = some x :=
  fieldSymbolDecodeWith_encode (Fintype.equivFin F) hcard x

theorem fieldSymbolDecode_total_of_card_eq
    {F : Type*} [Fintype F] {answerBits : ℕ}
    (hcard : Fintype.card F = 2 ^ answerBits)
    (z : Fin (2 ^ answerBits)) :
    ∃ x : F, fieldSymbolDecode z = some x :=
  fieldSymbolDecodeWith_total_of_card_eq (Fintype.equivFin F) hcard z

theorem fieldSymbolEncode_decode_of_some
    {F : Type*} [Fintype F] {answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    {z : Fin (2 ^ answerBits)} {x : F}
    (hdecode : fieldSymbolDecode z = some x) :
    fieldSymbolEncode hcard x = z :=
  fieldSymbolEncodeWith_decode_of_some (Fintype.equivFin F) hcard hdecode

theorem fieldSymbolEncode_zero
    {F : Type*} [Fintype F] [OfNat F 0] {answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits) :
    fieldSymbolDecode (F := F) (fieldSymbolEncode hcard (0 : F)) = some (0 : F) :=
  fieldSymbolEncodeWith_zero (Fintype.equivFin F) hcard

end

end
end PCP.BGHSV04
