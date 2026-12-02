import PCP.BGHSV04.Bundle.Paper.Proof
import PCP.BGHSV04.Claim85.AGHPBinary

/-!
# Cardinality and padding of the bundled alphabet

The bundled verifier stores all Equation (5) field coordinates at a point in one symbol of
`paperBundleAlphabet F l m`, where `l` is the number of layers. Over the binary extension field
`GaloisField 2 f` this alphabet has exactly `2 ^ (5 * f * l)` elements when `m = 1`; this file
proves that count and the uniform bound `2 ^ (25 * f * B)` for the layer parameter `5 * hX` with
`hX ≤ B`.

It also embeds the alphabet for `l` layers into the alphabet for `L ≥ l` layers (padding with
a default value) and back (restriction), so that a verifier working with a fixed maximal symbol
size can read the bundle of a circuit with fewer layers.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- Over `GaloisField 2 f` with `m = 1`, the bundled alphabet for `l` layers has exactly
`2 ^ (5 * f * l)` symbols. -/
theorem paperBundleAlphabet_galoisField_card_eq
    {f l : ℕ} (hf : f ≠ 0) :
    Fintype.card (paperBundleAlphabet (GaloisField 2 f) l 1) = 2 ^ (5 * f * l) := by
  rw [paperBundleAlphabet_card, proofOracleSlot_card, galoisField_binary_card hf]
  simp only [Nat.mul_one]
  rw [show l + (l + l) * 2 = 5 * l by omega]
  rw [← pow_mul]
  congr 1
  ring

/-- If `hX ≤ B`, the bundled alphabet over `GaloisField 2 f` with layer parameter `5 * hX` has
at most `2 ^ (25 * f * B)` symbols. -/
theorem paperBundleAlphabet_galoisField_card_le_of_layer_le
    {f B hX : ℕ} (hf : f ≠ 0) (hXle : hX ≤ B) :
    Fintype.card (paperBundleAlphabet (GaloisField 2 f) (5 * hX) 1) ≤
      2 ^ (25 * f * B) := by
  rw [paperBundleAlphabet_galoisField_card_eq hf]
  apply Nat.pow_le_pow_right (by norm_num : 0 < 2)
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
    (Nat.mul_le_mul_left (25 * f) hXle)

theorem paperBundleAlphabet_galoisField_card_eq_max
    {f B : ℕ} (hf : f ≠ 0) :
    Fintype.card (paperBundleAlphabet (GaloisField 2 f) (5 * B) 1) =
      2 ^ (25 * f * B) := by
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
    (paperBundleAlphabet_galoisField_card_eq (f := f) (l := 5 * B) hf)

/-- The embedding of the slots for `l` layers into the slots for `L ≥ l` layers, keeping the
layer index and the remaining coordinates. -/
def paperBundleSlotEmbed {l L m : ℕ} (h : l ≤ L) :
    proofOracleSlot l m → proofOracleSlot L m
  | Sum.inl i => Sum.inl (Fin.castLE h i)
  | Sum.inr (i, j, b) => Sum.inr (Fin.castLE h i, j, b)

theorem paperBundleSlotEmbed_injective {l L m : ℕ} (h : l ≤ L) :
    Function.Injective (paperBundleSlotEmbed (m := m) h) := by
  intro s t hst
  cases s with
  | inl i =>
      cases t with
      | inl j =>
          change Sum.inl (Fin.castLE h i) = Sum.inl (Fin.castLE h j) at hst
          injection hst with hcast
          have hij : i = j := Fin.castLE_injective h hcast
          cases hij
          rfl
      | inr t =>
          cases hst
  | inr s =>
      rcases s with ⟨i, j, b⟩
      cases t with
      | inl k =>
          cases hst
      | inr t =>
          rcases t with ⟨k, l, c⟩
          change Sum.inr (Fin.castLE h i, j, b) = Sum.inr (Fin.castLE h k, l, c) at hst
          injection hst with htuple
          injection htuple with hcast hrest
          injection hrest with hj hb
          have hik : i = k := Fin.castLE_injective h hcast
          cases hik
          cases hj
          cases hb
          rfl

/-- Pad an `l`-layer bundle to an `L`-layer bundle: slots in the image of `paperBundleSlotEmbed`
carry the original value, all other slots carry `default`. -/
def paperBundlePad {F : Type*} [Inhabited F] {l L m : ℕ} (h : l ≤ L)
    (bundle : paperBundleAlphabet F l m) : paperBundleAlphabet F L m :=
  fun s =>
    if hs : ∃ t, paperBundleSlotEmbed (m := m) h t = s then
      bundle (Classical.choose hs)
    else
      default

theorem paperBundlePad_slotEmbed
    {F : Type*} [Inhabited F] {l L m : ℕ} (h : l ≤ L)
    (bundle : paperBundleAlphabet F l m) (s : proofOracleSlot l m) :
    paperBundlePad h bundle (paperBundleSlotEmbed (m := m) h s) = bundle s := by
  have hs : ∃ t, paperBundleSlotEmbed (m := m) h t =
      paperBundleSlotEmbed (m := m) h s := ⟨s, rfl⟩
  simp only [paperBundlePad, dite_eq_left hs]
  congr 1
  apply paperBundleSlotEmbed_injective (m := m) h
  exact Classical.choose_spec hs

/-- Restrict an `L`-layer bundle to the slots of the first `l` layers. -/
def paperBundleRestrict {F : Type*} {l L m : ℕ}
    (h : l ≤ L) (bundle : paperBundleAlphabet F L m) :
    paperBundleAlphabet F l m :=
  fun s => bundle (paperBundleSlotEmbed (m := m) h s)

theorem paperBundleRestrict_pad
    {F : Type*} [Inhabited F] {l L m : ℕ} (h : l ≤ L)
    (bundle : paperBundleAlphabet F l m) :
    paperBundleRestrict h (paperBundlePad h bundle) = bundle := by
  funext s
  exact paperBundlePad_slotEmbed h bundle s

/-- Map a symbol of the `L`-layer binary alphabet to the `l`-layer alphabet. A symbol that decodes
to an `L`-layer bundle is sent to the encoding of its restriction to the first `l` layers; a
symbol that does not decode is sent to the encoding of a fixed default bundle. An accepted local
view decodes at every proof position it inspects, so only the first case matters there. -/
noncomputable def paperBundleActiveSymbol
    {F : Type*} [Fintype F] [Inhabited F]
    {l L m answerBits : ℕ}
    (hslot : l ≤ L)
    (hactive : Fintype.card (paperBundleAlphabet F l m) ≤ 2 ^ answerBits)
    (z : Fin (2 ^ answerBits)) : Fin (2 ^ answerBits) :=
  by
    classical
    exact if hz : ∃ bundle : paperBundleAlphabet F L m,
        paperBundleDecode z = some bundle then
      paperBundleEncode hactive (paperBundleRestrict hslot (Classical.choose hz))
    else
      paperBundleEncode hactive default

theorem paperBundleActiveSymbol_decode_of_decode
    {F : Type*} [Fintype F] [Inhabited F]
    {l L m answerBits : ℕ}
    (hslot : l ≤ L)
    (hactive : Fintype.card (paperBundleAlphabet F l m) ≤ 2 ^ answerBits)
    {z : Fin (2 ^ answerBits)} {bundle : paperBundleAlphabet F L m}
    (hdecode : paperBundleDecode z = some bundle) :
    paperBundleDecode (A := paperBundleAlphabet F l m)
        (paperBundleActiveSymbol hslot hactive z) =
      some (paperBundleRestrict hslot bundle) := by
  classical
  unfold paperBundleActiveSymbol
  split
  · rename_i hz
    have hchosen : Classical.choose hz = bundle := by
      apply Option.some.inj
      exact (Classical.choose_spec hz).symm.trans hdecode
    rw [hchosen, paperBundleDecode_encode]
  · rename_i hz
    exact False.elim (hz ⟨bundle, hdecode⟩)

theorem paperBundleActiveSymbol_value_of_decode
    {F : Type*} [Fintype F] [Inhabited F]
    {l L m answerBits : ℕ}
    (hslot : l ≤ L)
    (hactive : Fintype.card (paperBundleAlphabet F l m) ≤ 2 ^ answerBits)
    {z : Fin (2 ^ answerBits)} {bundle : paperBundleAlphabet F L m}
    (hdecode : paperBundleDecode z = some bundle) (s : proofOracleSlot l m) :
    (paperBundleDecode (A := paperBundleAlphabet F l m)
      (paperBundleActiveSymbol hslot hactive z)).map (fun x => x s) =
      some (bundle (paperBundleSlotEmbed (m := m) hslot s)) := by
  rw [paperBundleActiveSymbol_decode_of_decode hslot hactive hdecode]
  rfl

/-- The binary bundled proof for an `l`-layer circuit written in the `L`-layer alphabet: at the
position of a point `x`, the encoding of the padded Equation (5) bundle at `x`. -/
def paperBundledPaddedBinaryProof
    {F : Type*} [Fintype F] [Inhabited F] {l L m answerBits : ℕ} [NeZero m]
    (h : ℕ) (hh : 0 < h) (hslot : l ≤ L)
    (hcard : Fintype.card (paperBundleAlphabet F L m) ≤ 2 ^ answerBits)
    (layerAssignment : Fin l → (Fin m → F) → F)
    (layerConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F) :
    Fin (paperBundledProofLength F m) → Fin (2 ^ answerBits) :=
  fun p =>
    paperBundleEncode hcard
      (paperBundlePad hslot
        (paperBundledFieldOracle layerAssignment layerConstraint h hh
          ((Fintype.equivFin (Fin m → F)).symm p)))

/-- Read the `l`-layer slot `s` at position `p` of a proof written in the `L`-layer alphabet:
decode the symbol as an `L`-layer bundle and read the embedded slot, or `none` if the symbol
does not decode. -/
def paperBundledPaddedFieldReadback
    {F : Type*} [Fintype F] {l L m answerBits : ℕ}
    (hslot : l ≤ L)
    (proof : Fin (paperBundledProofLength F m) → Fin (2 ^ answerBits))
    (p : Fin (paperBundledProofLength F m)) (s : proofOracleSlot l m) : Option F :=
  (paperBundleDecode (A := paperBundleAlphabet F L m) (proof p)).map
    (fun bundle => bundle (paperBundleSlotEmbed hslot s))

theorem paperBundledPaddedFieldReadback_at
    {F : Type*} [Fintype F] [Inhabited F] {l L m answerBits : ℕ} [NeZero m]
    (h : ℕ) (hh : 0 < h) (hslot : l ≤ L)
    (hcard : Fintype.card (paperBundleAlphabet F L m) ≤ 2 ^ answerBits)
    (layerAssignment : Fin l → (Fin m → F) → F)
    (layerConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (x : Fin m → F) (s : proofOracleSlot l m) :
    paperBundledPaddedFieldReadback hslot
        (paperBundledPaddedBinaryProof h hh hslot hcard layerAssignment layerConstraint)
        (Fintype.equivFin (Fin m → F) x) s =
      some (paperBundledFieldOracle layerAssignment layerConstraint h hh x s) := by
  simp [paperBundledPaddedFieldReadback, paperBundledPaddedBinaryProof,
    paperBundlePad_slotEmbed, paperBundleDecode_encode]

/-- When the alphabet has exactly `2 ^ answerBits` elements, every binary symbol decodes. -/
theorem paperBundleDecode_total_of_card_eq
    {A : Type*} [Fintype A] {answerBits : ℕ}
    (hcard : Fintype.card A = 2 ^ answerBits)
    (z : Fin (2 ^ answerBits)) :
    ∃ a : A, paperBundleDecode z = some a := by
  have hz : z.val < Fintype.card A := by
    rw [hcard]
    exact z.isLt
  let a : A := (Fintype.equivFin A).symm ⟨z.val, hz⟩
  refine ⟨a, ?_⟩
  simp [paperBundleDecode, hz, a]

end

end
end PCP.BGHSV04
